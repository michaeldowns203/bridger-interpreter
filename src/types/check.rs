//! The type checker — YOUR file.  \[student\]  (Milestone M5, growing after)
//!
//! [`check_expr`](Checker::check_expr) is to the typing rules what `eval_expr`
//! is to the evaluation rules: one arm per rule, over the same `Expr`. It is
//! **bidirectional**. With an `expected` type the arm *checks* `e` against it
//! (the mode a lambda needs, where the parameter types come from the expected
//! function type); with `None` it *infers* the type from `e` alone. Either way
//! it returns `e`'s type and records it with [`Checker::record`].
//!
//! Every arm is a milestone-tagged hole. The checker arrives at M5 with the
//! expression language of M1–M4; each later milestone's forms get their typing
//! rules when the milestone lands. To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m5!' src
//! ```
//!
//! Where a rule needs two types to agree, call [`Checker::unify`] rather than
//! comparing with `==`: an unannotated `let`, a lambda parameter, an empty
//! list, or `deref` of a not-yet-known reference gets a
//! [`TyKind::Meta`](TyKind::Meta), and the same `unify` call that
//! compares two known types solves it.
//!
//! A few choices the checker makes cannot be recovered at run time, so it hands
//! them to the evaluator through `Checker::record_conversion`, keyed by an
//! expression's span: the `from` a `?` converts through when the error types
//! differ, and the impl chosen when a method call's receiver leaves it
//! ambiguous (both M8). Record at the same span the evaluator looks up, or the
//! choice is silently lost.

use super::{contains_meta, Checker, Ctx, TyError, MAX_NESTING};
use crate::ast::{
    Arm, BinOp, Decl, Expr, Generics, Lit, Name, Pattern, QArg, Query, Rel, Rule, Span, Stmt, Term,
    Ty, TyKind, UnOp,
};
use crate::relations::check::{as_generator, constructor_decl, is_native, literal_type};
use exhaustive::{Con, Pat, Signature};
use std::collections::{HashMap, HashSet};

impl Checker {
    /// The type of `e` in context `ctx`, checked against `expected` when one
    /// is given. Records the result at `e`'s span.
    pub fn check_expr(
        &mut self,
        e: &Expr,
        ctx: &Ctx,
        expected: Option<&Ty>,
    ) -> Result<Ty, TyError> {
        if self.depth >= MAX_NESTING {
            return Err(TyError::TooDeep {
                limit: MAX_NESTING,
                span: e.span(),
            });
        }
        self.depth += 1;
        let result = self.check_expr_inner(e, ctx, expected);
        self.depth -= 1;
        result
    }

    /// Check the expression’s inferred type against the type required by its context, then resolve and record it.
    fn finish_expr(&mut self, ty: Ty, expected: Option<&Ty>, span: Span) -> Result<Ty, TyError> {
        // A leaving expression has no ordinary result to constrain. Its parts
        // have already been checked, including the value actually returned.
        let ty = if self.is_diverging(span) {
            self.fresh_meta()
        } else {
            ty
        };
        if let Some(exp) = expected {
            self.unify(&ty, exp, span)?;
        }
        let ty = self.resolve(&ty);
        self.record(span, ty.clone());
        Ok(ty)
    }

    fn check_expr_inner(
        &mut self,
        e: &Expr,
        ctx: &Ctx,
        expected: Option<&Ty>,
    ) -> Result<Ty, TyError> {
        match e {
            // ---- M5: the checker over M1–M4's expressions ----
            Expr::Lit(lit, span) => {
                let ty = literal_type(lit);
                self.finish_expr(ty, expected, *span)
            }
            Expr::Var(name, span) => {
                let ty = if let Some(ty) = ctx.lookup(name) {
                    ty
                } else if let Some(Decl::Fn(generics, params, ret, _)) = self.decl(name) {
                    let generics = generics.clone();
                    let sig = Ty::func(
                        params.iter().map(|param| param.ty.clone()).collect(),
                        ret.clone(),
                    );
                    let sub = self.instantiate_generics(&generics, *span);
                    sig.substitute(&sub)
                } else if let Some(ty) = self.global_type(name) {
                    ty?
                } else if let Some(ty) = self.native_fn_type(name, *span) {
                    ty
                } else if let Some(Decl::Relation(_)) = self.decl(name) {
                    return Err(TyError::RelationNotAValue {
                        name: name.clone(),
                        span: *span,
                    });
                } else {
                    return Err(TyError::UnboundVariable {
                        name: name.clone(),
                        span: *span,
                    });
                };
                self.finish_expr(ty, expected, *span)
            }
            Expr::Unary(op, e, span) => {
                let ty = match op {
                    UnOp::Neg => {
                        self.check_expr(e, ctx, Some(&Ty::int()))?;
                        Ty::int()
                    }
                    UnOp::Not => {
                        self.check_expr(e, ctx, Some(&Ty::bool()))?;
                        Ty::bool()
                    }
                    UnOp::Ref => {
                        let t = self.check_expr(e, ctx, None)?;
                        Ty::reference(t)
                    }
                    UnOp::Deref => {
                        let t = self.fresh_meta();
                        self.check_expr(e, ctx, Some(&Ty::reference(t.clone())))?;
                        t
                    }
                };
                self.finish_expr(ty, expected, *span)
            }
            Expr::Binary(op, e1, e2, span) => {
                let ty = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        self.check_expr(e1, ctx, Some(&Ty::int()))?;
                        self.check_expr(e2, ctx, Some(&Ty::int()))?;
                        Ty::int()
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        self.check_expr(e1, ctx, Some(&Ty::int()))?;
                        self.check_expr(e2, ctx, Some(&Ty::int()))?;
                        Ty::bool()
                    }
                    BinOp::And | BinOp::Or => {
                        self.check_expr(e1, ctx, Some(&Ty::bool()))?;
                        self.check_expr(e2, ctx, Some(&Ty::bool()))?;
                        Ty::bool()
                    }
                    BinOp::Eq | BinOp::Ne => {
                        let t = self.check_expr(e1, ctx, None)?;
                        self.check_expr(e2, ctx, Some(&t))?;
                        let t = self.resolve(&t);
                        if contains_meta(&t) {
                            self.require_bound("Eq".to_string(), t, *span);
                        } else if !self.admits_eq(&t, &mut HashSet::new()) {
                            return Err(TyError::NoEquality {
                                is_param: self.is_type_param(&t),
                                ty: t,
                                span: *span,
                            });
                        }
                        Ty::bool()
                    }
                    BinOp::Concat => {
                        let t = self.check_expr(e1, ctx, None)?;
                        let t = self.resolve(&t);
                        if !matches!(t.kind, TyKind::Str | TyKind::List(_) | TyKind::Meta(_)) {
                            return Err(TyError::Mismatch {
                                expected: Ty::str(),
                                found: t,
                                span: e1.span(),
                            });
                        }
                        self.check_expr(e2, ctx, Some(&t))?;
                        let ty = self.resolve(&t);
                        match &ty.kind {
                            TyKind::Str | TyKind::List(_) => ty,
                            TyKind::Meta(_) => return Err(TyError::Ambiguous { span: *span }),
                            _ => {
                                return Err(TyError::Mismatch {
                                    expected: Ty::str(),
                                    found: ty,
                                    span: e2.span(),
                                });
                            }
                        }
                    }
                    BinOp::Cons => {
                        let t = self.check_expr(e1, ctx, None)?;
                        let list_ty = Ty::list(t);
                        self.check_expr(e2, ctx, Some(&list_ty))?;
                        list_ty
                    }
                };
                self.finish_expr(ty, expected, *span)
            }
            Expr::Tuple(es, span) => {
                let exp = expected.map(|ty| self.resolve(ty));
                let expected_ts = match exp.as_ref().map(|ty| &ty.kind) {
                    Some(TyKind::Tuple(ts)) if ts.len() == es.len() => Some(ts),
                    _ => None,
                };
                let mut ts = Vec::with_capacity(es.len());
                for (i, e) in es.iter().enumerate() {
                    let expected_t = expected_ts.map(|ts| &ts[i]);
                    ts.push(self.check_expr(e, ctx, expected_t)?);
                }
                let ty = Ty::tuple(ts);
                self.finish_expr(ty, expected, *span)
            }
            Expr::List(es, span) => {
                let exp = expected.map(|ty| self.resolve(ty));
                let t = match exp.as_ref().map(|ty| &ty.kind) {
                    Some(TyKind::List(t)) => (**t).clone(),
                    _ => self.fresh_meta(),
                };
                for e in es {
                    self.check_expr(e, ctx, Some(&t))?;
                }
                let ty = Ty::list(t);
                self.finish_expr(ty, expected, *span)
            }
            Expr::Proj(e, index, span) => {
                let t = self.check_expr(e, ctx, None)?;
                let t = self.resolve(&t);
                let ty = match &t.kind {
                    TyKind::Tuple(ts) => {
                        ts.get(*index as usize)
                            .cloned()
                            .ok_or(TyError::NoSuchComponent {
                                index: *index,
                                arity: ts.len(),
                                span: *span,
                            })?
                    }
                    TyKind::Meta(_) => self.undetermined(*span)?,
                    _ => {
                        return Err(TyError::NotATuple {
                            index: *index,
                            found: t,
                            span: *span,
                        });
                    }
                };
                self.finish_expr(ty, expected, *span)
            }
            Expr::Block(stmts, tail, span) => {
                let mut cx = ctx.clone();
                let mut leaves = false;
                for stmt in stmts {
                    let (e, at) = match stmt {
                        Stmt::Let(name, annotation, init, at) => {
                            let ty = if let Some(annotation) = annotation {
                                let ty = self.annotation(annotation, &cx, *at)?;
                                self.check_expr(init, &cx, Some(&ty))?;
                                ty
                            } else {
                                self.check_expr(init, &cx, None)?
                            };
                            cx = cx.extend(name.clone(), ty);
                            (init, *at)
                        }
                        Stmt::Expr(e) => {
                            self.check_expr(e, &cx, None)?;
                            (e, e.span())
                        }
                    };
                    if !leaves && self.is_diverging(e.span()) {
                        leaves = true;
                        self.dead_after(at, *span);
                    }
                }
                let ty = match tail {
                    Some(e) => self.check_expr(e, &cx, expected)?,
                    None => Ty::unit(),
                };
                if tail.as_ref().is_some_and(|e| self.is_diverging(e.span())) {
                    self.record_diverging(*span);
                }
                self.finish_expr(ty, expected, *span)
            }
            Expr::If(cond, then, els, span) => {
                self.check_expr(cond, ctx, Some(&Ty::bool()))?;
                if self.is_diverging(cond.span()) {
                    self.dead_after(cond.span(), *span);
                }
                let t = if let Some(e) = els {
                    let t = self.check_expr(then, ctx, expected)?;
                    self.check_expr(e, ctx, Some(&t))?;
                    if self.is_diverging(then.span()) && self.is_diverging(e.span()) {
                        self.record_diverging(*span);
                    }
                    t
                } else {
                    let t = self.check_expr(then, ctx, None)?;
                    self.unify(&t, &Ty::unit(), then.span()).map_err(|_| {
                        TyError::IfWithoutElse {
                            found: self.resolve(&t),
                            span: then.span(),
                        }
                    })?;
                    Ty::unit()
                };
                self.finish_expr(t, expected, *span)
            }
            Expr::While(cond, body, span) => {
                self.check_expr(cond, ctx, Some(&Ty::bool()))?;
                if self.is_diverging(cond.span()) {
                    self.dead_after(cond.span(), *span);
                }
                self.check_expr(body, ctx, Some(&Ty::unit()))?;
                self.finish_expr(Ty::unit(), expected, *span)
            }
            Expr::For(name, iter, body, span) => {
                let t = self.fresh_meta();
                self.check_expr(iter, ctx, Some(&Ty::list(t.clone())))?;
                if self.is_diverging(iter.span()) {
                    self.dead_after(iter.span(), *span);
                }
                let cx = ctx.extend(name.clone(), t);
                self.check_expr(body, &cx, Some(&Ty::unit()))?;
                self.finish_expr(Ty::unit(), expected, *span)
            }
            Expr::Assign(e1, e2, span) => {
                let t = self.fresh_meta();
                self.check_expr(e1, ctx, Some(&Ty::reference(t.clone())))?;
                self.check_expr(e2, ctx, Some(&t))?;
                self.finish_expr(Ty::unit(), expected, *span)
            }
            Expr::Return(e, span) => {
                let ret = ctx
                    .ret()
                    .ok_or(TyError::ReturnOutsideFunction { span: *span })?;
                self.check_expr(e, ctx, Some(&ret))?;
                self.record_diverging(*span);
                self.finish_expr(ret, expected, *span)
            }
            Expr::Lambda(params, body, span) => {
                let exp = expected.map(|ty| self.resolve(ty));
                let expected_fn = match exp.as_ref().map(|ty| &ty.kind) {
                    Some(TyKind::Fn(param_tys, ret)) if param_tys.len() == params.len() => {
                        Some((param_tys, ret))
                    }
                    _ => None,
                };
                let ret_ty = expected_fn
                    .map(|(_, ret)| ret.as_ref().clone())
                    .unwrap_or_else(|| self.fresh_meta());
                let mut cx = ctx.enter(Some(ret_ty.clone()), ctx.self_ty());
                let mut param_tys = Vec::with_capacity(params.len());
                for (i, param) in params.iter().enumerate() {
                    let ty = if let Some(annotation) = &param.ty {
                        self.annotation(annotation, ctx, param.span)?
                    } else if let Some((expected_ps, _)) = expected_fn {
                        expected_ps[i].clone()
                    } else {
                        self.fresh_meta()
                    };
                    cx = cx.extend(param.name.clone(), ty.clone());
                    param_tys.push(ty);
                }
                let body_result = self.check_expr(body, &cx, Some(&ret_ty));
                if let Err(TyError::Mismatch {
                    expected,
                    found,
                    span,
                }) = &body_result
                {
                    if matches!(ret_ty.kind, TyKind::Meta(id) if self.try_pinned(id))
                        && self.resolve(expected) == self.resolve(&ret_ty)
                    {
                        return Err(TyError::TryInLambda {
                            found: found.clone(),
                            span: *span,
                        });
                    }
                }
                body_result?;
                let ty = Ty::func(
                    param_tys.iter().map(|ty| self.resolve(ty)).collect(),
                    self.resolve(&ret_ty),
                );
                self.finish_expr(ty, expected, *span)
            }
            Expr::Call(f, args, span) => {
                if let Expr::Var(name, _) = &**f {
                    if ctx.lookup(name).is_none()
                        && matches!(self.decl(name), Some(Decl::Relation(_)))
                    {
                        let q = Query {
                            name: name.clone(),
                            args: args.iter().cloned().map(QArg::Expr).collect(),
                        };
                        self.check_query(&q, ctx, *span, false)?;
                        return self.finish_expr(Ty::bool(), expected, *span);
                    }
                }
                let (f_ty, bounds) = self.check_callee(f, ctx)?;
                let ty = match &f_ty.kind {
                    TyKind::Fn(param_tys, ret) => {
                        if param_tys.len() != args.len() {
                            return Err(TyError::ArityMismatch {
                                callee: match &**f {
                                    Expr::Var(name, _) => name.clone(),
                                    _ => "this function".to_string(),
                                },
                                expected: param_tys.len(),
                                found: args.len(),
                                span: *span,
                            });
                        }
                        for (arg, param_ty) in args.iter().zip(param_tys.iter()) {
                            self.check_expr(arg, ctx, Some(param_ty))?;
                        }
                        self.finish_call(bounds, param_tys, args, *span);
                        (**ret).clone()
                    }
                    TyKind::Meta(_) => {
                        let mut param_tys = Vec::with_capacity(args.len());
                        for arg in args {
                            param_tys.push(self.check_expr(arg, ctx, None)?);
                        }
                        let ret = self.fresh_meta();
                        let fn_ty = Ty::func(param_tys.clone(), ret.clone());
                        self.unify(&f_ty, &fn_ty, *span)?;
                        self.finish_call(bounds, &param_tys, args, *span);
                        ret
                    }
                    _ => {
                        return Err(TyError::NotAFunction {
                            found: f_ty,
                            span: f.span(),
                        });
                    }
                };
                self.finish_expr(ty, expected, *span)
            }

            // ---- M6: relations ----
            Expr::Relation(rel, span) => {
                let ty = match rel {
                    Rel::Add(q) => {
                        self.check_query(q, ctx, *span, true)?;
                        Ty::unit()
                    }
                    Rel::Clear(name) => {
                        self.relation_column_tys(name, ctx, *span)?;
                        Ty::unit()
                    }
                    Rel::Solutions(q) => {
                        let holes = self.check_query(q, ctx, *span, false)?;
                        let mut tys: Vec<Ty> = holes.into_iter().map(|(_, t)| t).collect();
                        Ty::list(match tys.len() {
                            0 => Ty::unit(),
                            1 => tys.pop().unwrap(),
                            _ => Ty::tuple(tys),
                        })
                    }
                    Rel::Query(q) => {
                        self.check_query(q, ctx, *span, false)?;
                        Ty::bool()
                    }
                };
                self.finish_expr(ty, expected, *span)
            }
            Expr::ForQuery(q, body, span) => {
                let holes = self.check_query(q, ctx, *span, false)?;
                let body_ctx = extend_all(ctx, holes);
                self.check_expr(body, &body_ctx, Some(&Ty::unit()))?;
                self.finish_expr(Ty::unit(), expected, *span)
            }

            // ---- M7: algebraic data types ----
            Expr::Ctor(name, args, span) => {
                let (ty, fields) = self.constructor_types(name, args.len(), *span)?;
                if let Some(exp) = expected.map(|t| self.resolve(t)) {
                    if matches!((&ty.kind, &exp.kind), (TyKind::Named(a, _), TyKind::Named(b, _)) if a == b)
                    {
                        self.unify(&ty, &exp, *span)?;
                    }
                }
                for (arg, field) in args.iter().zip(&fields) {
                    self.check_expr(arg, ctx, Some(field))?;
                }
                self.finish_expr(ty, expected, *span)
            }
            Expr::Match(scrutinee, arms, span) => {
                let scrut_ty = self.check_expr(scrutinee, ctx, None)?;
                if self.is_diverging(scrutinee.span()) {
                    self.dead_after(scrutinee.span(), *span);
                }
                let result = expected.cloned().unwrap_or_else(|| self.fresh_meta());
                for arm in arms {
                    let mut bindings = Vec::new();
                    self.check_pattern(&arm.pat, &scrut_ty, &mut bindings)?;
                    let arm_ctx = extend_all(ctx, bindings);
                    if let Some(guard) = &arm.guard {
                        self.check_expr(guard, &arm_ctx, Some(&Ty::bool()))?;
                    }
                    self.check_expr(&arm.body, &arm_ctx, Some(&result))?;
                }
                if !self.is_exhaustive(arms, &scrut_ty) {
                    return Err(TyError::NonExhaustiveMatch { span: *span });
                }
                if !arms.is_empty() && arms.iter().all(|arm| self.is_diverging(arm.body.span())) {
                    self.record_diverging(*span);
                }
                self.finish_expr(result, expected, *span)
            }
            Expr::Try(operand, span) => {
                let operand_ty = self.check_expr(operand, ctx, None)?;
                if self.is_diverging(operand.span()) {
                    self.dead_after(operand.span(), *span);
                    return self.finish_expr(operand_ty, expected, *span);
                }
                let operand_ty = self.resolve(&operand_ty);
                let (name, args) = match &operand_ty.kind {
                    TyKind::Named(name, args)
                        if (name == "Option" && args.len() == 1)
                            || (name == "Result" && args.len() == 2) =>
                    {
                        (name, args)
                    }
                    TyKind::Meta(_) => {
                        let ty = self.undetermined(*span)?;
                        return self.finish_expr(ty, expected, *span);
                    }
                    _ => {
                        return Err(TyError::TryOnNonCarrier {
                            found: operand_ty,
                            span: *span,
                        })
                    }
                };
                let ret = ctx
                    .ret()
                    .ok_or(TyError::ReturnOutsideFunction { span: *span })?;
                let resolved_ret = self.resolve(&ret);
                let ret_args: Vec<_> = args.iter().map(|_| self.fresh_meta()).collect();
                let carrier = Ty::named(name.clone(), ret_args.clone());
                if self.unify(&carrier, &ret, *span).is_err() {
                    return Err(if ctx.in_lambda() {
                        TyError::TryInLambda {
                            found: resolved_ret,
                            span: *span,
                        }
                    } else {
                        TyError::TryInNonCarrierFunction {
                            ret: resolved_ret,
                            span: *span,
                        }
                    });
                }
                if let TyKind::Meta(id) = resolved_ret.kind {
                    self.note_try_pinned(id);
                }
                if name == "Result" {
                    // A failed structural unification may have solved some metas.
                    // Conversion lookup must see the original pair of error types.
                    let saved = self.metas.clone();
                    if self.unify(&args[1], &ret_args[1], *span).is_err() {
                        self.metas = saved;
                        let have = self.resolve(&args[1]);
                        let want = self.resolve(&ret_args[1]);
                        if let Some(from) = self.find_from(&have, &want, *span) {
                            self.record_conversion(*span, from);
                        } else {
                            return Err(TyError::Mismatch {
                                expected: want,
                                found: have,
                                span: *span,
                            });
                        }
                    }
                }
                self.finish_expr(args[0].clone(), expected, *span)
            }

            // ---- M8: objects ----
            Expr::Struct(name, fields, span) => {
                let (generics, declared) = self.struct_decl(name).ok_or_else(|| {
                    if self.decl(name).is_some() {
                        TyError::NotAStruct {
                            name: name.clone(),
                            span: *span,
                        }
                    } else {
                        TyError::UnknownType {
                            name: name.clone(),
                            span: *span,
                        }
                    }
                })?;
                let seen = unique_field_names(fields, Expr::span)?;
                if let Some(field) = declared.iter().find(|f| !seen.contains(&f.name)) {
                    return Err(TyError::MissingField {
                        field: field.name.clone(),
                        span: *span,
                    });
                }
                let (ty, sub) = self.instantiate_struct(name, &generics, expected, *span)?;
                let mut leaves = false;
                for (field, value) in fields {
                    let declaration =
                        declared.iter().find(|f| &f.name == field).ok_or_else(|| {
                            TyError::NoSuchField {
                                field: field.clone(),
                                span: value.span(),
                            }
                        })?;
                    self.check_expr(value, ctx, Some(&declaration.ty.substitute(&sub)))?;
                    if !leaves && self.is_diverging(value.span()) {
                        leaves = true;
                        self.dead_after(value.span(), *span);
                    }
                }
                self.finish_expr(ty, expected, *span)
            }
            Expr::Field(recv, field, span) => {
                let ty = self.check_expr(recv, ctx, None)?;
                if self.is_diverging(recv.span()) {
                    self.dead_after(recv.span(), *span);
                    return self.finish_expr(ty, expected, *span);
                }
                let ty = self.resolve(&ty);
                let result = match &ty.kind {
                    TyKind::Meta(_) => self.undetermined(*span)?,
                    TyKind::Named(name, args) if self.struct_decl(name).is_some() => {
                        let (generics, declared) = self.struct_decl(name).unwrap();
                        let declaration =
                            declared.iter().find(|f| &f.name == field).ok_or_else(|| {
                                TyError::NoSuchField {
                                    field: field.clone(),
                                    span: *span,
                                }
                            })?;
                        let sub = generics
                            .params
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(args.iter().cloned())
                            .collect();
                        declaration.ty.substitute(&sub)
                    }
                    _ => {
                        return Err(TyError::FieldOfNonStruct {
                            field: field.clone(),
                            found: ty,
                            span: *span,
                        })
                    }
                };
                self.finish_expr(result, expected, *span)
            }
            Expr::Method(recv, method, args, span) => {
                let associated_ty = if let Expr::Ctor(name, es, _) = &**recv {
                    if es.is_empty() {
                        if self.type_params.contains(name) {
                            return Err(TyError::TypeParamCall {
                                name: name.clone(),
                                span: *span,
                            });
                        }
                        self.type_receiver(name)
                    } else {
                        None
                    }
                } else {
                    None
                };
                let associated = associated_ty.is_some();
                let recv_ty = match associated_ty {
                    Some(ty) => ty,
                    None => self.check_expr(recv, ctx, None)?,
                };
                if self.is_diverging(recv.span()) {
                    self.dead_after(recv.span(), *span);
                    for arg in args {
                        self.check_expr(arg, ctx, None)?;
                    }
                    return self.finish_expr(recv_ty, expected, *span);
                }
                let recv_ty = self.resolve(&recv_ty);
                if matches!(recv_ty.kind, TyKind::Meta(_)) {
                    let ty = self.undetermined(*span)?;
                    return self.finish_expr(ty, expected, *span);
                }
                let found = self.find_method(&recv_ty, method, args, ctx, *span)?;
                let Some(found) = found else {
                    if !associated {
                        if let TyKind::Named(name, _) = &recv_ty.kind {
                            if self
                                .struct_decl(name)
                                .is_some_and(|(_, fs)| fs.iter().any(|f| &f.name == method))
                            {
                                return Err(TyError::FieldNotMethod {
                                    field: method.clone(),
                                    ty: name.clone(),
                                    span: *span,
                                });
                            }
                        }
                    }
                    return Err(TyError::NoSuchMethod {
                        method: method.clone(),
                        span: *span,
                    });
                };
                if associated && found.has_self {
                    return Err(TyError::NoReceiver {
                        method: method.clone(),
                        span: *span,
                    });
                }
                if !associated && !found.has_self {
                    return Err(TyError::NotAMethod {
                        method: method.clone(),
                        ty: found.ty,
                        is_param: found.is_param,
                        span: *span,
                    });
                }
                let (params, ret) = self.method_sig(&found, &recv_ty, method, *span)?;
                if params.len() != args.len() {
                    return Err(TyError::ArityMismatch {
                        callee: method.clone(),
                        expected: params.len(),
                        found: args.len(),
                        span: *span,
                    });
                }
                let mut leaves = false;
                for (arg, param) in args.iter().zip(&params) {
                    self.check_expr(arg, ctx, Some(param))?;
                    if !leaves && self.is_diverging(arg.span()) {
                        leaves = true;
                        self.dead_after(arg.span(), *span);
                    }
                }
                self.finish_expr(ret, expected, *span)
            }
        }
    }

    /// Make `a` and `b` the same type, or fail with a `Mismatch` at `span`.
    /// While every type is known this is a structural comparison; once
    /// inference variables exist it also *solves* them (`Checker::solve`),
    /// with an occurs check so no type contains itself.
    pub fn unify(&mut self, a: &Ty, b: &Ty, span: Span) -> Result<(), TyError> {
        fn occurs(id: u32, ty: &Ty) -> bool {
            match &ty.kind {
                TyKind::Meta(other) => id == *other,
                TyKind::List(inner) | TyKind::Ref(inner) => occurs(id, inner),
                TyKind::Tuple(parts) | TyKind::Named(_, parts) => {
                    parts.iter().any(|part| occurs(id, part))
                }
                TyKind::Fn(params, ret) => {
                    params.iter().any(|param| occurs(id, param)) || occurs(id, ret)
                }
                _ => false,
            }
        }

        let a = self.resolve(a);
        let b = self.resolve(b);

        if a == b {
            return Ok(());
        }

        let meta_solution = match (&a.kind, &b.kind) {
            (TyKind::Meta(id), _) => Some((*id, &b)),
            (_, TyKind::Meta(id)) => Some((*id, &a)),
            _ => None,
        };
        if let Some((id, ty)) = meta_solution {
            if occurs(id, ty) {
                return Err(TyError::InfiniteType { span });
            }
            self.solve(id, ty.clone());
            return Ok(());
        }

        match (&a.kind, &b.kind) {
            (TyKind::List(found), TyKind::List(expected))
            | (TyKind::Ref(found), TyKind::Ref(expected)) => {
                return self.unify(found, expected, span);
            }
            (TyKind::Tuple(found), TyKind::Tuple(expected)) if found.len() == expected.len() => {
                for (f, e) in found.iter().zip(expected.iter()) {
                    self.unify(f, e, span)?;
                }
                return Ok(());
            }
            (TyKind::Fn(found_params, found_ret), TyKind::Fn(expected_params, expected_ret))
                if found_params.len() == expected_params.len() =>
            {
                for (found, expected) in found_params.iter().zip(expected_params.iter()) {
                    self.unify(found, expected, span)?;
                }
                return self.unify(found_ret, expected_ret, span);
            }
            (
                TyKind::Named(found_name, found_args),
                TyKind::Named(expected_name, expected_args),
            ) if found_name == expected_name && found_args.len() == expected_args.len() => {
                for (found, expected) in found_args.iter().zip(expected_args.iter()) {
                    self.unify(found, expected, span)?;
                }
                return Ok(());
            }
            _ => {}
        }

        Err(TyError::Mismatch {
            expected: b,
            found: a,
            span,
        })
    }

    /// Type-check one rule (Appendix D, "Relations"): bind each generator's
    /// logic variables at their relation's column types, check the head's
    /// terms against the head relation's columns, and check every filter
    /// against `Bool`. A distinct judgment from `check_expr`, which it calls
    /// for the filters; the driver runs it over each rule once relations
    /// arrive.
    pub fn check_rule(&mut self, rule: &Rule) -> Result<(), TyError> {
        let root = Ctx::new(None, None);

        let mut vars: Vec<(Name, Ty)> = Vec::new();
        let mut filters = Vec::new();
        for conjunct in &rule.body {
            let Some((name, args)) = as_generator(&self.program, conjunct) else {
                filters.push(conjunct);
                continue;
            };
            let span = conjunct.span();
            let column_tys = self.relation_column_tys(name, &root, span)?;
            let col_tys_len = column_tys.len();
            let args_len = args.len();
            if col_tys_len != args_len {
                return Err(TyError::RelationArity {
                    name: name.clone(),
                    expected: col_tys_len,
                    found: args_len,
                    span,
                });
            }
            for (arg, column_ty) in args.iter().zip(&column_tys) {
                match arg {
                    Expr::Var(x, at) => match vars.iter().find(|(v, _)| v == x) {
                        Some((_, ty)) => {
                            self.unify(ty, column_ty, *at)?;
                            self.record(*at, column_ty.clone());
                        }
                        None => {
                            vars.push((x.clone(), column_ty.clone()));
                            self.record(*at, column_ty.clone());
                        }
                    },
                    other => {
                        self.check_expr(other, &root, Some(column_ty))?;
                    }
                }
            }
        }
        let body_ctx = extend_all(&root, vars);

        let head = &rule.head;
        let column_tys = self.relation_column_tys(&head.name, &root, head.span)?;
        let col_tys_len = column_tys.len();
        let terms_len = head.terms.len();
        if col_tys_len != terms_len {
            return Err(TyError::RelationArity {
                name: head.name.clone(),
                expected: col_tys_len,
                found: terms_len,
                span: head.span,
            });
        }
        for (term, column_ty) in head.terms.iter().zip(&column_tys) {
            let ty = match term {
                Term::Var(x) => match body_ctx.lookup(x) {
                    Some(ty) => ty,
                    None => self.check_expr(&Expr::Var(x.clone(), head.span), &body_ctx, None)?,
                },
                Term::Lit(lit) => {
                    self.check_expr(&Expr::Lit(lit.clone(), head.span), &body_ctx, None)?
                }
            };
            self.unify(&ty, column_ty, head.span)?;
        }

        for filter in filters {
            self.check_expr(filter, &body_ctx, Some(&Ty::bool()))?;
        }
        Ok(())
    }

    /// Checks `q` against its relation: the argument count (`RelationArity`),
    /// then each bound argument at its column type. A named hole takes its
    /// column type, which must agree across repeats; with `is_add`, a hole is
    /// `HoleInAdd`. Returns the named holes and their types in order of first
    /// appearance.
    fn check_query(
        &mut self,
        q: &Query,
        ctx: &Ctx,
        span: Span,
        is_add: bool,
    ) -> Result<Vec<(Name, Ty)>, TyError> {
        let column_tys = self.relation_column_tys(&q.name, ctx, span)?;
        let col_tys_len = column_tys.len();
        let args_len = q.args.len();
        if col_tys_len != args_len {
            return Err(TyError::RelationArity {
                name: q.name.clone(),
                expected: col_tys_len,
                found: args_len,
                span,
            });
        }
        let mut holes: Vec<(Name, Ty)> = Vec::new();
        for (arg, column_ty) in q.args.iter().zip(&column_tys) {
            match arg {
                QArg::Expr(e) => {
                    self.check_expr(e, ctx, Some(column_ty))?;
                }
                QArg::Hole(_) if is_add => return Err(TyError::HoleInAdd { span }),
                QArg::Hole(Some(x)) => match holes.iter().find(|(h, _)| h == x) {
                    Some((_, ty)) => {
                        self.unify(ty, column_ty, span)?;
                    }
                    None => holes.push((x.clone(), column_ty.clone())),
                },
                QArg::Hole(None) => {}
            }
        }
        Ok(holes)
    }

    /// The column types of relation `name`. `NotARelation` if a local, another
    /// declaration, or a native has that name; `UndeclaredRelation` if nothing
    /// does.
    fn relation_column_tys(&self, name: &str, ctx: &Ctx, span: Span) -> Result<Vec<Ty>, TyError> {
        let not_a_relation = || TyError::NotARelation {
            name: name.to_string(),
            span,
        };
        if ctx.lookup(name).is_some() {
            return Err(not_a_relation());
        }
        match self.decl(name) {
            Some(Decl::Relation(columns)) => Ok(columns.clone()),
            Some(_) => Err(not_a_relation()),
            None if is_native(name) => Err(not_a_relation()),
            None => Err(TyError::UndeclaredRelation {
                name: name.to_string(),
                span,
            }),
        }
    }

    /// Fresh type arguments and bound obligations for one use of a declaration.
    fn instantiate_generics(&mut self, generics: &Generics, span: Span) -> HashMap<Name, Ty> {
        let sub: HashMap<_, _> = generics
            .params
            .iter()
            .map(|param| (param.name.clone(), self.fresh_meta()))
            .collect();
        for param in &generics.params {
            if let Some(bound) = &param.bound {
                let mut bound = bound.clone();
                bound.args = bound.args.iter().map(|arg| arg.substitute(&sub)).collect();
                self.require_trait(bound, sub[&param.name].clone(), span);
            }
        }
        sub
    }

    /// Resolve a constructor and instantiate its result and field types.
    fn constructor_types(
        &mut self,
        name: &str,
        arity: usize,
        span: Span,
    ) -> Result<(Ty, Vec<Ty>), TyError> {
        if matches!(name, "Int" | "Bool" | "String")
            || matches!(
                self.decl(name),
                Some(Decl::Type(..) | Decl::Struct(..) | Decl::Trait(..))
            )
        {
            return Err(TyError::NotAConstructor {
                name: name.to_string(),
                span,
            });
        }
        let declaration =
            constructor_decl(self.program(), name).map(|(head, generics, variant)| {
                (head.clone(), generics.clone(), variant.fields.clone())
            });
        let (head, generics, fields) = declaration.ok_or_else(|| TyError::UnknownConstructor {
            name: name.to_string(),
            span,
        })?;
        if fields.len() != arity {
            return Err(TyError::ArityMismatch {
                callee: name.to_string(),
                expected: fields.len(),
                found: arity,
                span,
            });
        }
        let (ty, sub) = self.instantiate_type(&head, &generics, span);
        Ok((
            ty,
            fields.iter().map(|field| field.substitute(&sub)).collect(),
        ))
    }

    fn instantiate_type(
        &mut self,
        name: &str,
        generics: &Generics,
        span: Span,
    ) -> (Ty, HashMap<Name, Ty>) {
        let sub = self.instantiate_generics(generics, span);
        let args = generics
            .params
            .iter()
            .map(|param| sub[&param.name].clone())
            .collect();
        (Ty::named(name.to_string(), args), sub)
    }

    /// Check a pattern against the matched type and collect its distinct bindings.
    fn check_pattern(
        &mut self,
        pattern: &Pattern,
        ty: &Ty,
        bindings: &mut Vec<(Name, Ty)>,
    ) -> Result<(), TyError> {
        let span = pattern.span();
        match pattern {
            Pattern::Wild(_) => {}
            Pattern::Var(name, _) => bind_pattern(name, ty, span, bindings)?,
            Pattern::Lit(lit, _) => {
                let found = literal_type(lit);
                self.unify(&found, ty, span)?;
            }
            Pattern::Ctor(name, parts, _) => {
                let (found, fields) = self.constructor_types(name, parts.len(), span)?;
                self.unify(&found, ty, span)?;
                self.check_pattern_parts(parts, &fields, bindings)?;
            }
            Pattern::Tuple(parts, _) => {
                let fields: Vec<_> = parts.iter().map(|_| self.fresh_meta()).collect();
                self.unify(&Ty::tuple(fields.clone()), ty, span)?;
                self.check_pattern_parts(parts, &fields, bindings)?;
            }
            Pattern::List(parts, rest, _) => {
                let element = self.fresh_meta();
                let list = Ty::list(element.clone());
                self.unify(&list, ty, span)?;
                for part in parts {
                    self.check_pattern(part, &element, bindings)?;
                }
                if let Some(name) = rest {
                    bind_pattern(name, &list, span, bindings)?;
                }
            }
            Pattern::Cons(head, tail, _) => {
                let element = self.fresh_meta();
                let list = Ty::list(element.clone());
                self.unify(&list, ty, span)?;
                self.check_pattern(head, &element, bindings)?;
                self.check_pattern(tail, &list, bindings)?;
            }
            Pattern::Struct(name, parts, _) => {
                if matches!(name.as_str(), "Int" | "Bool" | "String") {
                    return Err(TyError::NotAStruct {
                        name: name.clone(),
                        span,
                    });
                }
                let (generics, fields) = match self.decl(name) {
                    Some(Decl::Struct(generics, fields)) => (generics.clone(), fields.clone()),
                    Some(_) => {
                        return Err(TyError::NotAStruct {
                            name: name.clone(),
                            span,
                        })
                    }
                    None => {
                        return Err(TyError::UnknownType {
                            name: name.clone(),
                            span,
                        })
                    }
                };
                unique_field_names(parts, Pattern::span)?;
                let (found, sub) = self.instantiate_type(name, &generics, span);
                self.unify(&found, ty, span)?;
                for (name, part) in parts {
                    let field =
                        fields
                            .iter()
                            .find(|field| field.name == *name)
                            .ok_or_else(|| TyError::NoSuchField {
                                field: name.clone(),
                                span: part.span(),
                            })?;
                    self.check_pattern(part, &field.ty.substitute(&sub), bindings)?;
                }
            }
            Pattern::Or(left, right, _) => {
                let start = bindings.len();
                let mut left_bindings = bindings.clone();
                let mut right_bindings = bindings.clone();
                self.check_pattern(left, ty, &mut left_bindings)?;
                self.check_pattern(right, ty, &mut right_bindings)?;
                let left_new = &left_bindings[start..];
                let right_new = &right_bindings[start..];
                for (name, left_ty) in left_new {
                    let error = || TyError::OrPatternBindings {
                        name: name.clone(),
                        span,
                    };
                    let (_, right_ty) = right_new
                        .iter()
                        .find(|(other, _)| other == name)
                        .ok_or_else(error)?;
                    self.unify(left_ty, right_ty, span).map_err(|_| error())?;
                }
                for (name, _) in right_new {
                    if !left_new.iter().any(|(other, _)| other == name) {
                        return Err(TyError::OrPatternBindings {
                            name: name.clone(),
                            span,
                        });
                    }
                }
                *bindings = left_bindings;
            }
        }
        Ok(())
    }

    fn check_pattern_parts(
        &mut self,
        parts: &[Pattern],
        fields: &[Ty],
        bindings: &mut Vec<(Name, Ty)>,
    ) -> Result<(), TyError> {
        for (part, field) in parts.iter().zip(fields) {
            self.check_pattern(part, field, bindings)?;
        }
        Ok(())
    }

    /// Exhaustiveness (T-Match's last premise): whether the unguarded arms
    /// cover every value of `scrut_ty`. A guarded arm contributes no row,
    /// since its guard may fail. Builds one `Pat` per unguarded arm with
    /// `normalize` and asks `exhaustive::covers`, passing `signature`.
    fn is_exhaustive(&self, arms: &[Arm], scrut_ty: &Ty) -> bool {
        let rows: Vec<_> = arms
            .iter()
            .filter(|arm| arm.guard.is_none())
            .map(|arm| self.normalize(&arm.pat))
            .collect();
        exhaustive::covers(&rows, &self.resolve(scrut_ty), &|ty| self.signature(ty))
    }

    /// A pattern as the usefulness test sees it. A variable is `Pat::Wild`.
    /// A literal is a constructor with no arguments. A tuple pattern is
    /// `Con::Tuple(width)` over its parts. A list is built from `Con::Nil`
    /// and `Con::Cons(head, tail)`: `[p, q]` is `Cons(p, Cons(q, Nil))`, and
    /// `[p, ...rest]` is `Cons(p, Wild)`. A struct pattern is
    /// `Con::Struct(name)` over every declared field in declaration order,
    /// an unmentioned field as `Pat::Wild`.
    fn normalize(&self, p: &Pattern) -> Pat {
        match p {
            Pattern::Wild(_) | Pattern::Var(..) => Pat::Wild,
            Pattern::Lit(lit, _) => Pat::Con(
                match lit {
                    Lit::Int(n) => Con::Int(*n),
                    Lit::Bool(b) => Con::Bool(*b),
                    Lit::Str(s) => Con::Str(s.clone()),
                    Lit::Unit => Con::Unit,
                },
                vec![],
            ),
            Pattern::Ctor(name, parts, _) => Pat::Con(
                Con::Ctor(name.clone()),
                parts.iter().map(|p| self.normalize(p)).collect(),
            ),
            Pattern::Tuple(parts, _) => Pat::Con(
                Con::Tuple(parts.len()),
                parts.iter().map(|p| self.normalize(p)).collect(),
            ),
            Pattern::List(parts, rest, _) => {
                let tail = if rest.is_some() {
                    Pat::Wild
                } else {
                    Pat::Con(Con::Nil, vec![])
                };
                parts.iter().rev().fold(tail, |tail, head| {
                    Pat::Con(Con::Cons, vec![self.normalize(head), tail])
                })
            }
            Pattern::Cons(head, tail, _) => {
                Pat::Con(Con::Cons, vec![self.normalize(head), self.normalize(tail)])
            }
            Pattern::Struct(name, parts, _) => {
                let Some(Decl::Struct(_, fields)) = self.decl(name) else {
                    unreachable!("pattern already checked")
                };
                let parts = fields
                    .iter()
                    .map(|field| {
                        parts
                            .iter()
                            .find(|(name, _)| *name == field.name)
                            .map_or(Pat::Wild, |(_, p)| self.normalize(p))
                    })
                    .collect();
                Pat::Con(Con::Struct(name.clone()), parts)
            }
            Pattern::Or(left, right, _) => Pat::Or(
                Box::new(self.normalize(left)),
                Box::new(self.normalize(right)),
            ),
        }
    }

    /// The constructors of `ty`, each with its argument types, or `None`
    /// for a type only a wildcard covers: `Int`, `String`, a function, a
    /// reference, a type parameter, an unsolved variable. Resolve `ty`
    /// first. A generic type's constructors take its type arguments: the
    /// signature of `Option<Bool>` is `Some` with `[Bool]`, then `None`.
    fn signature(&self, ty: &Ty) -> Option<Signature> {
        let ty = self.resolve(ty);
        Some(match &ty.kind {
            TyKind::Bool => vec![(Con::Bool(false), vec![]), (Con::Bool(true), vec![])],
            TyKind::Unit => vec![(Con::Unit, vec![])],
            TyKind::Tuple(parts) => vec![(Con::Tuple(parts.len()), parts.to_vec())],
            TyKind::List(element) => vec![
                (Con::Nil, vec![]),
                (Con::Cons, vec![element.as_ref().clone(), ty.clone()]),
            ],
            TyKind::Named(name, args) => match self.decl(name) {
                Some(Decl::Type(generics, variants)) => {
                    let sub = type_substitution(generics, args);
                    variants
                        .iter()
                        .map(|variant| {
                            (
                                Con::Ctor(variant.name.clone()),
                                variant
                                    .fields
                                    .iter()
                                    .map(|field| field.substitute(&sub))
                                    .collect(),
                            )
                        })
                        .collect()
                }
                Some(Decl::Struct(generics, fields)) => {
                    let sub = type_substitution(generics, args);
                    vec![(
                        Con::Struct(name.clone()),
                        fields
                            .iter()
                            .map(|field| field.ty.substitute(&sub))
                            .collect(),
                    )]
                }
                _ => return None,
            },
            _ => return None,
        })
    }
}

fn unique_field_names<T>(
    fields: &[(Name, T)],
    span_of: impl Fn(&T) -> Span,
) -> Result<HashSet<&Name>, TyError> {
    let mut seen = HashSet::new();
    for (name, part) in fields {
        if !seen.insert(name) {
            return Err(TyError::DuplicateField {
                field: name.clone(),
                span: span_of(part),
            });
        }
    }
    Ok(seen)
}

/// Pair a declaration's parameters with the arguments of a particular type.
fn type_substitution(generics: &Generics, args: &[Ty]) -> HashMap<Name, Ty> {
    generics
        .params
        .iter()
        .zip(args)
        .map(|(param, arg)| (param.name.clone(), arg.clone()))
        .collect()
}

fn bind_pattern(
    name: &Name,
    ty: &Ty,
    span: Span,
    bindings: &mut Vec<(Name, Ty)>,
) -> Result<(), TyError> {
    if bindings.iter().any(|(bound, _)| bound == name) {
        return Err(TyError::NonLinearPattern {
            name: name.clone(),
            span,
        });
    }
    bindings.push((name.clone(), ty.clone()));
    Ok(())
}

/// `ctx` extended with each `(name, type)` in `bindings`, in order.
fn extend_all(ctx: &Ctx, bindings: Vec<(Name, Ty)>) -> Ctx {
    bindings
        .into_iter()
        .fold(ctx.clone(), |intermediate_ctx, (name, ty)| {
            intermediate_ctx.extend(name, ty)
        })
}

/// Provided helpers (Milestone M5): plumbing that no typing rule describes.
/// Paste this module at the end of the file, unchanged.
mod helpers {
    use crate::ast::{Decl, Expr, Name, Span, Ty, TyKind};
    use crate::types::{Checker, Ctx, TyError};
    use std::ops::Range;

    type Res<T> = Result<T, TyError>;
    type Bounds = Range<usize>;

    impl Checker {
        /// A type annotation written inside a body (`let x: T`, `|x: T|`): `Self`
        /// resolved to the enclosing `impl`'s type, and every name it uses checked
        /// to be a declared type or a type parameter in scope (`Self` outside an
        /// `impl` names no type).
        pub fn annotation(&self, ty: &Ty, ctx: &Ctx, span: Span) -> Res<Ty> {
            let ty = match ctx.self_ty() {
                Some(self_ty) => ty.with_self(&self_ty),
                None => ty.clone(),
            };
            self.validate_type(&ty, span)?;
            Ok(ty)
        }

        /// The type of a native prelude function (Appendix C, "Functions").
        /// `print` / `println` / `to_string` carry a `Print` bound and `contains`
        /// an `Eq` bound; until M8 `len` carries `Len` and `min` / `max` /
        /// `minimum` / `maximum` carry `Ord`, which the built-in types satisfy.
        /// `None` for a name that is not a native primitive.
        pub fn native_fn_type(&mut self, name: &str, span: Span) -> Option<Ty> {
            let opt = |t: Ty| Ty::named("Option".to_string(), vec![t]);
            let sig = match name {
                "print" | "println" => {
                    let t = self.fresh_meta();
                    self.require_bound("Print".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::unit())
                }
                "to_string" => {
                    let t = self.fresh_meta();
                    self.require_bound("Print".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::str())
                }
                "abs" => Ty::func(vec![Ty::int()], Ty::int()),
                "even" | "odd" => Ty::func(vec![Ty::int()], Ty::bool()),
                "range" => Ty::func(vec![Ty::int(), Ty::int()], Ty::list(Ty::int())),
                #[cfg(not(feature = "m8"))]
                "len" => {
                    let t = self.fresh_meta();
                    self.require_bound("Len".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::int())
                }
                #[cfg(not(feature = "m8"))]
                "min" | "max" => {
                    let t = self.fresh_meta();
                    self.require_bound("Ord".to_string(), t.clone(), span);
                    Ty::func(vec![t.clone(), t.clone()], t)
                }
                #[cfg(not(feature = "m8"))]
                "minimum" | "maximum" => {
                    let t = self.fresh_meta();
                    self.require_bound("Ord".to_string(), t.clone(), span);
                    Ty::func(vec![Ty::list(t.clone())], opt(t))
                }
                "contains" => {
                    let t = self.fresh_meta();
                    self.require_bound("Eq".to_string(), t.clone(), span);
                    Ty::func(vec![Ty::list(t.clone()), t], Ty::bool())
                }
                "head" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![Ty::list(t.clone())], opt(t))
                }
                "tail" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![Ty::list(t.clone())], opt(Ty::list(t)))
                }
                "unwrap_or" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![opt(t.clone()), t.clone()], t)
                }
                "map" => {
                    let (a, b) = (self.fresh_meta(), self.fresh_meta());
                    Ty::func(
                        vec![Ty::list(a.clone()), Ty::func(vec![a], b.clone())],
                        Ty::list(b),
                    )
                }
                "filter" => {
                    let a = self.fresh_meta();
                    let keep = Ty::func(vec![a.clone()], Ty::bool());
                    Ty::func(vec![Ty::list(a.clone()), keep], Ty::list(a))
                }
                "fold" => {
                    let (a, b) = (self.fresh_meta(), self.fresh_meta());
                    Ty::func(
                        vec![
                            Ty::list(a.clone()),
                            b.clone(),
                            Ty::func(vec![b.clone(), a], b.clone()),
                        ],
                        b,
                    )
                }
                "is_some" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![opt(t)], Ty::bool())
                }
                "read_int" => Ty::func(vec![], Ty::int()),
                "read_bool" => Ty::func(vec![], Ty::bool()),
                "read_line" => Ty::func(vec![], Ty::str()),
                "read_int_opt" => Ty::func(vec![], opt(Ty::int())),
                "read_bool_opt" => Ty::func(vec![], opt(Ty::bool())),
                "read_line_opt" => Ty::func(vec![], opt(Ty::str())),
                _ => return None,
            };
            Some(sig)
        }

        /// The type of the top-level global `x`: its annotation, or the type
        /// the driver recorded for its initializer. `None` if `x` is not a
        /// global.
        pub fn global_type(&mut self, x: &Name) -> Option<Res<Ty>> {
            let (annot, init) = match self.decl(x) {
                Some(Decl::Global(annot, init)) => (annot.clone(), init.clone()),
                _ => return None,
            };
            Some(match (annot, self.global_types.get(x)) {
                (Some(ty), _) => Ok(ty),
                (None, Some(ty)) => Ok(ty.clone()),
                (None, None) => self.check_expr(&init, &Ctx::new(None, None), None),
            })
        }

        /// Synthesize the type of a call's callee, resolved, and note what the
        /// call's bookkeeping needs: a named callee is exempt from the
        /// determination rule, and the bounds the callee's type carries come
        /// back as a range to pass to `finish_call`.
        pub fn check_callee(&mut self, f: &Expr, ctx: &Ctx) -> Res<(Ty, Bounds)> {
            let start = self.obligations.len();
            let ty = self.check_expr(f, ctx, None)?;
            if matches!(f, Expr::Var(..)) {
                self.note_callee(f.span());
            }
            Ok((self.resolve(&ty), start..self.obligations.len()))
        }

        /// Call after checking a call's arguments against the parameter types
        /// `param_tys`: a bound the callee placed on a type parameter is
        /// reported at the argument whose parameter mentions it, or at the
        /// whole call if none does.
        pub fn finish_call(
            &mut self,
            bounds: Bounds,
            param_tys: &[Ty],
            args: &[Expr],
            call_span: Span,
        ) {
            for i in bounds {
                let want = &self.obligations[i].1;
                let blamed = param_tys.iter().position(|p| contains_ty(p, want));
                self.obligations[i].2 = match blamed {
                    Some(j) => args[j].span(),
                    None => call_span,
                };
            }
        }

        /// An operand whose type is still unknown where its rule needs it: in
        /// code that never runs nothing is required of it; elsewhere its type
        /// is undetermined.
        pub fn undetermined(&mut self, span: Span) -> Res<Ty> {
            if self.in_dead_code(span) {
                Ok(self.fresh_meta())
            } else {
                Err(TyError::Ambiguous { span })
            }
        }
    }

    /// Whether `needle` occurs in `hay` (structurally, spans aside).
    fn contains_ty(hay: &Ty, needle: &Ty) -> bool {
        if hay == needle {
            return true;
        }
        let any = |ts: &[Ty]| ts.iter().any(|t| contains_ty(t, needle));
        match &hay.kind {
            TyKind::Tuple(ts) | TyKind::Named(_, ts) => any(ts),
            TyKind::List(t) | TyKind::Ref(t) => contains_ty(t, needle),
            TyKind::Fn(ps, r) => any(ps) || contains_ty(r, needle),
            _ => false,
        }
    }
}

/// Provided helpers (Milestone M7): the usefulness test behind
/// exhaustiveness checking. Paste this module at the end of the file,
/// unchanged. Until `is_exhaustive` calls `covers`, nothing reaches this
/// module, so `dead_code` is allowed here.
#[allow(dead_code)]
pub mod exhaustive {
    use crate::ast::{Name, Ty};
    use std::collections::HashSet;

    /// A pattern as the usefulness test sees it: a wildcard, a constructor
    /// applied to sub-patterns, or two alternatives. A variable is a
    /// wildcard here, since it matches anything.
    #[derive(Clone, Debug)]
    pub enum Pat {
        Wild,
        Con(Con, Vec<Pat>),
        Or(Box<Pat>, Box<Pat>),
    }

    /// The constructor at the head of a pattern. Literals are constructors
    /// with no arguments; a tuple of width n is one constructor of arity n;
    /// a list is `Nil` or `Cons(head, tail)`; a struct is one constructor
    /// whose arguments are its fields in declaration order.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub enum Con {
        Int(i64),
        Bool(bool),
        Str(String),
        Unit,
        Tuple(usize),
        Nil,
        Cons,
        Ctor(Name),
        Struct(Name),
    }

    /// A type's constructors, each with its argument types.
    pub type Signature = Vec<(Con, Vec<Ty>)>;

    /// The function `covers` asks for a type's signature: `None` for a type
    /// that only a wildcard covers (`Int`, `String`, a function, ...).
    pub type SignatureOf<'a> = dyn Fn(&Ty) -> Option<Signature> + 'a;

    /// One row of the pattern matrix: a pattern per column.
    type Row = Vec<Pat>;

    /// Whether the rows cover every value of `ty`: no value of that type
    /// escapes all of them.
    pub fn covers(rows: &[Pat], ty: &Ty, signature: &SignatureOf<'_>) -> bool {
        let matrix: Vec<Row> = rows.iter().map(|p| vec![p.clone()]).collect();
        !useful(&matrix, &[Pat::Wild], std::slice::from_ref(ty), signature)
    }

    /// Whether some value (of `tys`, one type per column) matches `q` and
    /// no row of `rows`.
    fn useful(rows: &[Row], q: &[Pat], tys: &[Ty], sig: &SignatureOf<'_>) -> bool {
        let Some((head, q_rest)) = q.split_first() else {
            return rows.is_empty();
        };
        let (ty, tys_rest) = (&tys[0], &tys[1..]);
        // Continue with `pats` in place of the first column.
        let go = |rows2: &[Row], pats: Vec<Pat>, arg_tys: Vec<Ty>| {
            let mut q2 = pats;
            q2.extend_from_slice(q_rest);
            let mut tys2 = arg_tys;
            tys2.extend_from_slice(tys_rest);
            useful(rows2, &q2, &tys2, sig)
        };
        match head {
            Pat::Or(a, b) => {
                go(rows, vec![(**a).clone()], vec![ty.clone()])
                    || go(rows, vec![(**b).clone()], vec![ty.clone()])
            }
            Pat::Con(c, args) => {
                let arg_tys = arg_types(sig(ty), c, args.len());
                go(&specialize(rows, c, args.len()), args.clone(), arg_tys)
            }
            Pat::Wild => {
                let heads = head_constructors(rows);
                let complete = sig(ty).filter(|cons| is_complete(cons, &heads));
                match complete {
                    Some(cons) => cons.into_iter().any(|(c, arg_tys)| {
                        let rows2 = specialize(rows, &c, arg_tys.len());
                        go(&rows2, vec![Pat::Wild; arg_tys.len()], arg_tys)
                    }),
                    None => useful(&default_rows(rows), q_rest, tys_rest, sig),
                }
            }
        }
    }

    /// Constructor `c`'s argument types, or `n` placeholders when the type
    /// has no signature (a literal of `Int` or `String`).
    fn arg_types(sig: Option<Signature>, c: &Con, n: usize) -> Vec<Ty> {
        let found = sig.and_then(|s| s.into_iter().find(|(k, _)| k == c));
        match found {
            Some((_, tys)) => tys,
            None => vec![Ty::meta(u32::MAX); n],
        }
    }

    /// Whether every constructor of a (non-empty) signature heads some row.
    fn is_complete(sig: &Signature, heads: &HashSet<Con>) -> bool {
        !sig.is_empty() && sig.iter().all(|(c, _)| heads.contains(c))
    }

    /// Every constructor at the head of some row, alternatives flattened.
    fn head_constructors(rows: &[Row]) -> HashSet<Con> {
        fn heads(p: &Pat, out: &mut HashSet<Con>) {
            match p {
                Pat::Wild => {}
                Pat::Con(c, _) => {
                    out.insert(c.clone());
                }
                Pat::Or(a, b) => {
                    heads(a, out);
                    heads(b, out);
                }
            }
        }
        let mut out = HashSet::new();
        for p in rows.iter().filter_map(|row| row.first()) {
            heads(p, &mut out);
        }
        out
    }

    /// The rows specialized to constructor `c` of arity `n`: a row headed
    /// by `c` gives its arguments then its other columns, a row headed by a
    /// wildcard gives `n` wildcards then its other columns, and a row headed
    /// by another constructor is dropped.
    fn specialize(rows: &[Row], c: &Con, n: usize) -> Vec<Row> {
        let mut out = Vec::new();
        for row in rows {
            let Some((head, rest)) = row.split_first() else {
                continue;
            };
            match head {
                Pat::Con(k, args) if k == c => {
                    out.push([args.as_slice(), rest].concat());
                }
                Pat::Con(..) => {}
                Pat::Wild => {
                    let wilds = vec![Pat::Wild; n];
                    out.push([wilds.as_slice(), rest].concat());
                }
                Pat::Or(a, b) => {
                    for alt in [a, b] {
                        let r = [std::slice::from_ref(&**alt), rest].concat();
                        out.extend(specialize(&[r], c, n));
                    }
                }
            }
        }
        out
    }

    /// The rows headed by a wildcard, without that column.
    fn default_rows(rows: &[Row]) -> Vec<Row> {
        let mut out = Vec::new();
        for row in rows {
            let Some((head, rest)) = row.split_first() else {
                continue;
            };
            match head {
                Pat::Wild => out.push(rest.to_vec()),
                Pat::Con(..) => {}
                Pat::Or(a, b) => {
                    for alt in [a, b] {
                        let r = [std::slice::from_ref(&**alt), rest].concat();
                        out.extend(default_rows(&[r]));
                    }
                }
            }
        }
        out
    }
}

/// Provided helpers (Milestone M8): finding the method a call names, and
/// the instantiation a struct literal needs. Paste this module at the end
/// of the file, unchanged.
mod objects {
    use crate::ast::{Decl, Expr, Field, Generics, Method, Name, Sig, Span};
    use crate::ast::{TraitRef, Ty, TyKind};
    use crate::types::{builtin_conforms, head_key, Checker, Ctx, TyError};
    use std::collections::HashMap;

    type Res<T> = Result<T, TyError>;
    type Subst = HashMap<Name, Ty>;
    /// The `from` a `?` converts through, if one applies.
    type Conversion = Option<Method>;

    /// A method a call can run, as [`Checker::find_method`] found it.
    pub struct Found {
        /// whether the method takes `self`
        pub has_self: bool,
        /// the receiver as a `NotAMethod` error names it
        pub ty: String,
        /// whether it was found through a type parameter's bound
        pub is_param: bool,
        how: How,
    }

    enum How {
        /// a method of an `impl`: its generics, the type it extends, and it
        Impl(Box<(Generics, Ty, Method)>),
        /// a trait's signature: a built-in conformance, or a bound
        Sig(Sig),
    }

    impl Checker {
        /// The generics and fields of the struct `name`, if it is one.
        pub fn struct_decl(&self, name: &str) -> Option<(Generics, Vec<Field>)> {
            match self.decl(name) {
                Some(Decl::Struct(g, fields)) => Some((g.clone(), fields.clone())),
                _ => None,
            }
        }

        /// The type a bare name stands for as the receiver of an associated
        /// call: a struct or `type` with fresh variables for its parameters,
        /// or `Int`, `Bool`, `String`. `None` for any other name.
        pub fn type_receiver(&mut self, name: &str) -> Option<Ty> {
            match name {
                "Int" => return Some(Ty::int()),
                "Bool" => return Some(Ty::bool()),
                "String" => return Some(Ty::str()),
                _ => {}
            }
            let generics = match self.decl(name) {
                Some(Decl::Struct(g, _)) | Some(Decl::Type(g, _)) => g.clone(),
                _ => return None,
            };
            let map = self.fresh_for(&generics);
            Some(Ty::named(name.to_string(), args_of(&generics, &map)))
        }

        /// A struct literal's type, with fresh variables for the struct's
        /// parameters, its declared bounds required, and an expected type of
        /// the same head unified in. Also returns the instantiation, to apply
        /// to each field's declared type with `Ty::substitute`.
        pub fn instantiate_struct(
            &mut self,
            name: &str,
            generics: &Generics,
            expected: Option<&Ty>,
            span: Span,
        ) -> Res<(Ty, Subst)> {
            let map = self.fresh_for(generics);
            self.require_bounds(generics, &map, span);
            let ty = Ty::named(name.to_string(), args_of(generics, &map));
            if let Some(want) = expected.map(|t| self.resolve(t)) {
                if same_head(&ty, &want) {
                    self.unify(&ty, &want, span)?;
                }
            }
            Ok((ty, map))
        }

        /// The method `m` that a call on a receiver of type `recv` can run:
        /// an `impl`'s method for the receiver's head, a built-in
        /// conformance's, or the trait method a bounded type parameter
        /// promises. Where several instances of a generic trait provide `m`,
        /// the arguments choose, and the choice is recorded for the
        /// evaluator. `None` when nothing provides `m`.
        pub fn find_method(
            &mut self,
            recv: &Ty,
            m: &str,
            args: &[Expr],
            ctx: &Ctx,
            span: Span,
        ) -> Res<Option<Found>> {
            let mut cands = self.impl_methods(recv, m);
            if cands.len() > 1 {
                cands = self.choose_instance(cands, recv, m, args, ctx, span)?;
            }
            if let Some((generics, impl_ty, method)) = cands.into_iter().next() {
                let ty = head_key(recv).unwrap_or_else(|| "T".to_string());
                return Ok(Some(Found {
                    has_self: method.has_self,
                    ty,
                    is_param: false,
                    how: How::Impl(Box::new((generics, impl_ty, method))),
                }));
            }
            if let Some(sig) = self.builtin_sig(recv, m) {
                return Ok(Some(self.found_sig(sig, recv)));
            }
            if let Some(sig) = self.bound_sig(recv, m) {
                return Ok(Some(self.found_sig(sig, recv)));
            }
            Ok(None)
        }

        /// The parameter types and the result type of a found method, with
        /// `Self` read as `recv` and an `impl`'s parameters solved from
        /// `recv`. An `impl` at another instance than `recv`'s is
        /// `NoSuchMethod`; an `impl`'s own bounds are required at the call.
        pub fn method_sig(
            &mut self,
            found: &Found,
            recv: &Ty,
            m: &str,
            span: Span,
        ) -> Res<(Vec<Ty>, Ty)> {
            let (map, params, ret): (Subst, Vec<Ty>, Ty) = match &found.how {
                How::Sig(sig) => {
                    let ps = sig.params.iter().map(|p| p.ty.clone()).collect();
                    (Subst::new(), ps, sig.ret.clone())
                }
                How::Impl(b) => {
                    let (generics, impl_ty, method) = &**b;
                    let map = self.fresh_for(generics);
                    let impl_ty = impl_ty.substitute(&map).with_self(recv);
                    let saved = self.metas.clone();
                    if self.unify(&impl_ty, recv, span).is_err() {
                        self.metas = saved;
                        return Err(TyError::NoSuchMethod {
                            method: m.to_string(),
                            span,
                        });
                    }
                    self.require_bounds(generics, &map, span);
                    let ps = method.params.iter().map(|p| p.ty.clone()).collect();
                    (map, ps, method.ret.clone())
                }
            };
            let inst = |t: &Ty| t.substitute(&map).with_self(recv);
            Ok((params.iter().map(inst).collect(), inst(&ret)))
        }

        /// The `from` of the `impl From<src> for tgt` that converts a `?`'s
        /// error type `src` into the function's `tgt`, with the impl's own
        /// bounds required. Always `None` before M8, where the two error
        /// types must agree.
        pub fn find_from(&mut self, src: &Ty, tgt: &Ty, span: Span) -> Conversion {
            if !cfg!(feature = "m8") {
                return None;
            }
            let impls = self.program().impls.clone();
            for imp in &impls {
                let Some(tr) = &imp.trait_ else { continue };
                if tr.name != "From" || tr.args.len() != 1 {
                    continue;
                }
                let saved = self.metas.clone();
                let map = self.fresh_for(&imp.generics);
                let covers = self.unify(&imp.ty.substitute(&map), tgt, span).is_ok()
                    && self.unify(&tr.args[0].substitute(&map), src, span).is_ok();
                if !covers {
                    self.metas = saved;
                    continue;
                }
                self.require_bounds(&imp.generics, &map, span);
                return imp.methods.iter().find(|m| m.name == "from").cloned();
            }
            None
        }

        /// Every `impl` method named `m` for the receiver's head.
        fn impl_methods(&self, recv: &Ty, m: &str) -> Vec<(Generics, Ty, Method)> {
            let Some(key) = head_key(recv) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for imp in &self.program().impls {
                if head_key(&imp.ty).as_deref() != Some(key.as_str()) {
                    continue;
                }
                if let Some(meth) = imp.methods.iter().find(|x| x.name == m) {
                    out.push((imp.generics.clone(), imp.ty.clone(), meth.clone()));
                }
            }
            out
        }

        /// Of several instances' methods, the one the arguments fit, recorded
        /// at the call; none fitting keeps the first, for its argument check
        /// to report. A lambda fits any function type of its arity.
        fn choose_instance(
            &mut self,
            candidates: Vec<(Generics, Ty, Method)>,
            recv: &Ty,
            m: &str,
            args: &[Expr],
            ctx: &Ctx,
            span: Span,
        ) -> Res<Vec<(Generics, Ty, Method)>> {
            let mut atys: Vec<Result<Ty, usize>> = Vec::with_capacity(args.len());
            for a in args {
                atys.push(match a {
                    Expr::Lambda(ps, _, _) => Err(ps.len()),
                    _ => Ok(self.check_expr(a, ctx, None)?),
                });
            }
            let mut fits = Vec::new();
            for c in &candidates {
                let saved = self.metas.clone();
                let ok = self.fits(c, recv, &atys, span);
                self.metas = saved;
                if ok {
                    fits.push(c.clone());
                }
            }
            match fits.len() {
                0 => Ok(candidates.into_iter().take(1).collect()),
                1 => {
                    self.record_conversion(span, fits[0].2.clone());
                    Ok(fits)
                }
                _ => Err(TyError::AmbiguousMethod {
                    method: m.to_string(),
                    span,
                }),
            }
        }

        /// Whether a candidate's signature fits the receiver and arguments.
        fn fits(
            &mut self,
            c: &(Generics, Ty, Method),
            recv: &Ty,
            atys: &[Result<Ty, usize>],
            span: Span,
        ) -> bool {
            let map = self.fresh_for(&c.0);
            let inst = |t: &Ty| t.substitute(&map).with_self(recv);
            if self.unify(&inst(&c.1), recv, span).is_err() {
                return false;
            }
            if c.2.params.len() != atys.len() {
                return false;
            }
            for (p, t) in c.2.params.iter().zip(atys) {
                let pty = self.resolve(&inst(&p.ty));
                let ok = match t {
                    Ok(t) => self.unify(&pty, t, span).is_ok(),
                    Err(arity) => match &pty.kind {
                        TyKind::Fn(ps, _) => ps.len() == *arity,
                        TyKind::Meta(_) => true,
                        _ => false,
                    },
                };
                if !ok {
                    return false;
                }
            }
            true
        }

        /// The signature of `m` in a trait the receiver's built-in type
        /// conforms to (`1.cmp(2)`).
        fn builtin_sig(&self, recv: &Ty, m: &str) -> Option<Sig> {
            let key = head_key(recv)?;
            for (name, decl) in &self.program().decls {
                let Decl::Trait(_, sigs) = decl else { continue };
                if !builtin_conforms(name, Some(&key)) {
                    continue;
                }
                if let Some(sig) = sigs.iter().find(|s| s.name == m) {
                    return Some(sig.clone());
                }
            }
            None
        }

        /// The signature of `m` in the bound of a type parameter `recv`,
        /// with the trait's own parameters read as the bound's arguments.
        fn bound_sig(&self, recv: &Ty, m: &str) -> Option<Sig> {
            let TyKind::Named(tvar, _) = &recv.kind else {
                return None;
            };
            let bound: TraitRef = self.bound_of(tvar)?.clone();
            let Some(Decl::Trait(tg, sigs)) = self.decl(&bound.name) else {
                return None;
            };
            let sig = sigs.iter().find(|s| s.name == m)?;
            let names = tg.params.iter().map(|p| p.name.clone());
            let map: Subst = names.zip(bound.args.iter().cloned()).collect();
            let mut sig = sig.clone();
            for p in &mut sig.params {
                p.ty = p.ty.substitute(&map);
            }
            sig.ret = sig.ret.substitute(&map);
            Some(sig)
        }

        fn found_sig(&self, sig: Sig, recv: &Ty) -> Found {
            Found {
                has_self: sig.has_self,
                ty: recv.to_string(),
                is_param: self.is_type_param(recv),
                how: How::Sig(sig),
            }
        }

        /// A fresh variable for each of a declaration's type parameters.
        fn fresh_for(&mut self, generics: &Generics) -> Subst {
            let names = generics.params.iter().map(|p| p.name.clone());
            names.map(|n| (n, self.fresh_meta())).collect()
        }

        /// The bounds a declaration's parameters carry, required of `map`.
        fn require_bounds(&mut self, generics: &Generics, map: &Subst, span: Span) {
            for tp in &generics.params {
                if let Some(bound) = &tp.bound {
                    let tr = TraitRef {
                        name: bound.name.clone(),
                        args: bound.args.iter().map(|a| a.substitute(map)).collect(),
                        span: bound.span,
                    };
                    self.require_trait(tr, map[&tp.name].clone(), span);
                }
            }
        }
    }

    /// Whether two types are applications of one named type.
    fn same_head(a: &Ty, b: &Ty) -> bool {
        match (&a.kind, &b.kind) {
            (TyKind::Named(x, _), TyKind::Named(y, _)) => x == y,
            _ => false,
        }
    }

    /// The type arguments of an instantiation, in declaration order.
    fn args_of(generics: &Generics, map: &Subst) -> Vec<Ty> {
        generics
            .params
            .iter()
            .map(|p| map[&p.name].clone())
            .collect()
    }
}
