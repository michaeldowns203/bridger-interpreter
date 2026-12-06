//! The evaluator — YOUR file.  \[student\]
//!
//! [`eval_expr`](Interpreter::eval_expr) turns one [`Expr`] into a [`Value`], or
//! leaves evaluation early through [`Control`] (a stuck `Raise`, or a `Return`).
//! It is the heart of the interpreter and the one method you grow across the
//! milestones. Every `Expr` variant already has an arm; a variant you have not
//! reached yet is a milestone-tagged hole. To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m3!' src
//! ```
//!
//! To fill one in, replace its `todo_mN!(..)` with the rule's implementation,
//! destructuring the arm's `..` into the fields you need — for example
//! `Expr::Lit(lit, span) => …`. A block is just `Expr::Block`, so statement and
//! block evaluation live inside this one method; factor out a helper if you
//! like — the grader only ever calls `eval_expr`.
//!
//! Two contracts these arms must keep. A Bridger call — a function or method
//! body, and the `from` a `?` runs — is entered through
//! `Interpreter::enter_call` and left through `Interpreter::leave_call`,
//! balanced, so runaway recursion becomes a clean `RuntimeError::StackOverflow`
//! rather than aborting the process; this is the run-time call depth, separate
//! from the static nesting bound the checker enforces. And the `?` and
//! method-dispatch arms (M7, M8) read the type checker's choices from
//! `self.conversions`, keyed by an expression's span: look one up at the same
//! span the checker recorded it at (`Checker::record_conversion`), or a `?`
//! quietly passes its payload through unconverted.

use super::{type_of, Closure, Interpreter, RuntimeError};
use super::{Control, Env, Loc, Value};
use crate::ast::{
    BinOp, Decl, Expr, Method, Name, Pattern, QArg, Query, Rel, Span, Stmt, Ty, UnOp,
};
use crate::interp::prelude::{builtin_method, BuiltinId};
use crate::interp::value::{uncomparable, List};
use crate::relations::check::constructor_decl;
use crate::relations::engine::{lit_value, named_holes};
use crate::relations::Subst;
use std::collections::HashMap;
use std::rc::Rc;

/// One solution's value from its named holes: `()` for none, the value for
/// one, a tuple in hole order for more.
fn solution_value(holes: &[Name], solution: &Subst) -> Value {
    let mut values: Vec<Value> = holes
        .iter()
        .map(|h| solution.get(h).cloned().expect("hole bound"))
        .collect();
    match values.len() {
        0 => Value::Unit,
        1 => values.pop().unwrap(),
        _ => Value::Tuple(Rc::from(values)),
    }
}

impl Interpreter {
    /// Evaluate `e` in environment `env`.
    pub fn eval_expr(&mut self, e: &Expr, env: &Env) -> Result<Value, Control> {
        match e {
            // ---- M1: expressions ----
            Expr::Lit(lit, _) => Ok(lit_value(lit)),
            Expr::Unary(un_op, expr, span) => match un_op {
                UnOp::Neg => Ok(Value::Int(
                    expect_int(self.eval_expr(expr, env)?, *span)?.wrapping_neg(),
                )),
                UnOp::Not => Ok(Value::Bool(!expect_bool(
                    self.eval_expr(expr, env)?,
                    *span,
                )?)),
                UnOp::Ref => {
                    let value = self.eval_expr(expr, env)?;
                    Ok(Value::Ref(self.store.alloc(value)))
                }
                UnOp::Deref => {
                    let loc = expect_ref(self.eval_expr(expr, env)?, *span)?;
                    Ok(self.store.read(loc))
                }
            },
            Expr::Binary(bin_op, expr1, expr2, span) => {
                let left = self.eval_expr(expr1, env)?;
                match bin_op {
                    // Keep the right expression unevaluated until it is needed.
                    BinOp::And => {
                        let left = expect_bool(left, *span)?;
                        Ok(Value::Bool(
                            left && expect_bool(self.eval_expr(expr2, env)?, *span)?,
                        ))
                    }
                    BinOp::Or => {
                        let left = expect_bool(left, *span)?;
                        Ok(Value::Bool(
                            left || expect_bool(self.eval_expr(expr2, env)?, *span)?,
                        ))
                    }
                    _ => {
                        let right = self.eval_expr(expr2, env)?;
                        eval_binary(*bin_op, left, right, *span)
                    }
                }
            }
            Expr::Tuple(elements, _) => {
                Ok(Value::Tuple(Rc::from(self.eval_elements(elements, env)?)))
            }
            Expr::List(elements, _) => {
                Ok(Value::List(List::from(self.eval_elements(elements, env)?)))
            }
            Expr::Proj(expr, index, span) => {
                let value = self.eval_expr(expr, env)?;
                let field = match &value {
                    Value::Tuple(values) => values.get(*index as usize).cloned(),
                    _ => None,
                };
                field.ok_or_else(|| {
                    Control::Raise(RuntimeError::NoSuchField {
                        field: index.to_string(),
                        span: *span,
                    })
                })
            }

            // ---- M2: binding ----
            Expr::Var(name, span) => env.lookup(name).ok_or_else(|| {
                Control::Raise(RuntimeError::UnboundVariable {
                    name: name.clone(),
                    span: *span,
                })
            }),
            Expr::Block(stmts, tail, _) => {
                let mut local_env = env.clone();

                for stmt in stmts {
                    match stmt {
                        Stmt::Let(name, _, expr, _) => {
                            local_env =
                                local_env.extend(name.clone(), self.eval_expr(expr, &local_env)?);
                        }
                        Stmt::Expr(expr) => {
                            self.eval_expr(expr, &local_env)?;
                        }
                    };
                }

                match tail {
                    Some(tail) => self.eval_expr(tail, &local_env),
                    None => Ok(Value::Unit),
                }
            }

            // ---- M3: state & control ----
            Expr::If(cond, then_br, else_br, span) => {
                let cond_value = expect_bool(self.eval_expr(cond, env)?, *span)?;
                if cond_value {
                    self.eval_expr(then_br, env)
                } else {
                    match else_br {
                        Some(else_br) => self.eval_expr(else_br, env),
                        None => Ok(Value::Unit),
                    }
                }
            }
            Expr::While(cond, body, span) => loop {
                let cond_value = expect_bool(self.eval_expr(cond, env)?, *span)?;
                if !cond_value {
                    break Ok(Value::Unit);
                }
                self.eval_expr(body, env)?;
            },
            Expr::For(name, itr, body, span) => {
                let itr_value = expect_list(self.eval_expr(itr, env)?, *span)?;
                for item in &itr_value {
                    let local_env = env.extend(name.clone(), item.clone());
                    self.eval_expr(body, &local_env)?;
                }
                Ok(Value::Unit)
            }
            Expr::Assign(target, expr, span) => {
                let loc = expect_ref(self.eval_expr(target, env)?, *span)?;
                let value = self.eval_expr(expr, env)?;
                self.store.write(loc, value);
                Ok(Value::Unit)
            }
            Expr::Return(expr, _) => Err(Control::Return(self.eval_expr(expr, env)?)),

            // ---- M4: functions ----
            Expr::Lambda(params, body, _) => Ok(Value::Closure(Rc::from(Closure::Bridger {
                params: params.iter().map(|param| param.name.clone()).collect(),
                body: body.as_ref().clone(),
                env: env.clone(),
            }))),
            Expr::Call(operator, args, span) => match self.eval_expr(operator, env)? {
                Value::Closure(closure) => {
                    let arg_values = self.eval_elements(args, env)?;
                    match closure.as_ref() {
                        Closure::Native(builtin_id) => self
                            .eval_prelude(*builtin_id, arg_values, *span)
                            .map_err(Control::Raise),
                        Closure::Bridger {
                            params,
                            body,
                            env: captured_env,
                        } => {
                            if arg_values.len() != params.len() {
                                return Err(Control::Raise(RuntimeError::ArityMismatch {
                                    expected: params.len(),
                                    found: arg_values.len(),
                                    span: *span,
                                }));
                            }

                            let mut local_env = captured_env.clone();
                            for (param, arg_value) in params.iter().zip(arg_values) {
                                local_env = local_env.extend(param.clone(), arg_value);
                            }

                            self.eval_body(body, &local_env, *span)
                        }
                    }
                }
                Value::Relation(name) => {
                    let q = Query {
                        name,
                        args: args.iter().cloned().map(QArg::Expr).collect(),
                    };
                    Ok(Value::Bool(!self.solutions(&q, *span, env)?.is_empty()))
                }
                bad => Err(Control::Raise(RuntimeError::NotAFunction {
                    found: type_of(&bad),
                    span: *span,
                })),
            },

            // ---- M6: relations (queries go through `self.solutions`, engine.rs) ----
            Expr::Relation(rel, span) => match rel {
                Rel::Add(q) => {
                    if self.materializing {
                        return Err(RuntimeError::QueryInFilter { span: *span }.into());
                    }
                    let arity = self.relation_arity(&q.name, *span, env)?;
                    let mut tuple = Vec::with_capacity(q.args.len());
                    for arg in &q.args {
                        match arg {
                            QArg::Expr(e) => tuple.push(self.eval_expr(e, env)?),
                            QArg::Hole(_) => {
                                return Err(RuntimeError::HoleInAdd { span: *span }.into())
                            }
                        }
                    }
                    let tuple_len = tuple.len();
                    if tuple_len != arity {
                        return Err(RuntimeError::ArityMismatch {
                            expected: arity,
                            found: tuple_len,
                            span: *span,
                        }
                        .into());
                    }
                    self.db.add(&q.name, tuple);
                    Ok(Value::Unit)
                }
                Rel::Clear(name) => {
                    if self.materializing {
                        return Err(RuntimeError::QueryInFilter { span: *span }.into());
                    }
                    self.relation_arity(name, *span, env)?;
                    self.db.clear(name);
                    Ok(Value::Unit)
                }
                Rel::Solutions(q) => {
                    let holes = named_holes(q);
                    let solutions = self.solutions(q, *span, env)?;
                    Ok(Value::List(
                        solutions
                            .iter()
                            .map(|s| solution_value(&holes, s))
                            .collect(),
                    ))
                }
                Rel::Query(q) => Ok(Value::Bool(!self.solutions(q, *span, env)?.is_empty())),
            },
            Expr::ForQuery(q, body, span) => {
                let holes = named_holes(q);
                for solution in self.solutions(q, *span, env)? {
                    let local_env = holes.iter().fold(env.clone(), |e, h| {
                        e.extend(h.clone(), solution.get(h).cloned().expect("hole bound"))
                    });
                    self.eval_expr(body, &local_env)?;
                }
                Ok(Value::Unit)
            }

            // ---- M7: algebraic data types ----
            Expr::Ctor(name, args, span) => {
                let decl = self.program.decls.get(name);
                let is_type = matches!(name.as_str(), "Int" | "Bool" | "String")
                    || matches!(decl, Some(Decl::Type(..) | Decl::Struct(..)));
                if is_type && args.is_empty() {
                    return Ok(Value::Type(name.clone()));
                }
                if is_type || decl.is_some() {
                    return Err(RuntimeError::NotAFunction {
                        found: type_of(&Value::Type(name.clone())),
                        span: *span,
                    }
                    .into());
                }
                let arity = constructor_decl(&self.program, name)
                    .map(|(_, _, variant)| variant.fields.len());
                let arity = arity.ok_or_else(|| RuntimeError::UnboundVariable {
                    name: name.clone(),
                    span: *span,
                })?;
                let values = self.eval_elements(args, env)?;
                if values.len() != arity {
                    return Err(RuntimeError::ArityMismatch {
                        expected: arity,
                        found: values.len(),
                        span: *span,
                    }
                    .into());
                }
                Ok(Value::Ctor(name.clone(), Rc::from(values)))
            }
            Expr::Match(scrutinee, arms, span) => {
                let value = self.eval_expr(scrutinee, env)?;
                for arm in arms {
                    let Some(local_env) = match_pattern(&arm.pat, &value, env) else {
                        continue;
                    };
                    if let Some(guard) = &arm.guard {
                        if !expect_bool(self.eval_expr(guard, &local_env)?, guard.span())? {
                            continue;
                        }
                    }
                    return self.eval_expr(&arm.body, &local_env);
                }
                Err(RuntimeError::NonExhaustiveMatch { span: *span }.into())
            }
            Expr::Try(expr, span) => {
                let value = self.eval_expr(expr, env)?;
                if let Value::Ctor(name, args) = &value {
                    match (name.as_str(), args.as_ref()) {
                        ("Ok" | "Some", [inner]) => return Ok(inner.clone()),
                        ("Err", [payload]) => {
                            if let Some(method) = self.conversions.get(span).cloned() {
                                let converted = self.eval_method(
                                    &method,
                                    None,
                                    vec![payload.clone()],
                                    env,
                                    *span,
                                )?;
                                return Err(Control::Return(Value::Ctor(
                                    name.clone(),
                                    Rc::from([converted]),
                                )));
                            }
                            return Err(Control::Return(value));
                        }
                        ("None", []) => return Err(Control::Return(value)),
                        _ => {}
                    }
                }
                Err(RuntimeError::NonExhaustiveMatch { span: *span }.into())
            }

            // ---- M8: objects ----
            Expr::Struct(name, fields, span) => {
                let mut values = Vec::with_capacity(fields.len());
                for (field, expr) in fields {
                    values.push((field.clone(), self.eval_expr(expr, env)?));
                }
                let mut by_name = HashMap::new();
                for (field, value) in values {
                    if by_name.insert(field.clone(), value).is_some() {
                        return Err(RuntimeError::DuplicateField { field, span: *span }.into());
                    }
                }
                let Some(Decl::Struct(_, declared)) = self.program.decls.get(name) else {
                    return Err(RuntimeError::NotAStruct {
                        name: name.clone(),
                        span: *span,
                    }
                    .into());
                };
                let mut ordered = Vec::with_capacity(declared.len());
                for field in declared {
                    let value =
                        by_name
                            .remove(&field.name)
                            .ok_or_else(|| RuntimeError::MissingField {
                                field: field.name.clone(),
                                span: *span,
                            })?;
                    ordered.push((field.name.clone(), value));
                }
                if let Some((field, _)) = fields.iter().find(|(f, _)| by_name.contains_key(f)) {
                    return Err(RuntimeError::NoSuchField {
                        field: field.clone(),
                        span: *span,
                    }
                    .into());
                }
                Ok(Value::Struct(name.clone(), Rc::from(ordered)))
            }
            Expr::Field(recv, field, span) => {
                if let Value::Struct(_, fields) = self.eval_expr(recv, env)? {
                    if let Some((_, value)) = fields.iter().find(|(f, _)| f == field) {
                        return Ok(value.clone());
                    }
                }
                Err(RuntimeError::NoSuchField {
                    field: field.clone(),
                    span: *span,
                }
                .into())
            }
            Expr::Method(recv, name, args, span) => {
                let receiver = self.eval_expr(recv, env)?;
                let mut values = self.eval_elements(args, env)?;
                let head = self.head_key(&receiver);
                let method = self.conversions.get(span).cloned().or_else(|| {
                    head.as_ref()
                        .and_then(|h| self.methods.get(&(h.clone(), name.clone())).cloned())
                });
                if let Some(method) = method {
                    let recv_is_type = matches!(receiver, Value::Type(_));
                    if recv_is_type && method.has_self {
                        return Err(RuntimeError::NoReceiver {
                            method: name.clone(),
                            span: *span,
                        }
                        .into());
                    }
                    if !recv_is_type && !method.has_self {
                        return Err(RuntimeError::NotAMethod {
                            method: name.clone(),
                            ty: head.unwrap_or_default(),
                            span: *span,
                        }
                        .into());
                    }
                    let receiver = method.has_self.then_some(receiver);
                    self.eval_method(&method, receiver, values, env, *span)
                } else if let Some(native) = builtin_receiver_method(&receiver, name) {
                    if matches!(receiver, Value::Type(_)) {
                        return Err(RuntimeError::NoReceiver {
                            method: name.clone(),
                            span: *span,
                        }
                        .into());
                    }
                    values.insert(0, receiver);
                    // The primitive counts its receiver; a method diagnostic
                    // counts only the arguments written by the caller.
                    self.eval_prelude(native, values, *span).map_err(|error| {
                        match error {
                            RuntimeError::ArityMismatch {
                                expected,
                                found,
                                span,
                            } => RuntimeError::ArityMismatch {
                                expected: expected - 1,
                                found: found - 1,
                                span,
                            },
                            other => other,
                        }
                        .into()
                    })
                } else {
                    Err(RuntimeError::NoSuchMethod {
                        method: name.clone(),
                        span: *span,
                    }
                    .into())
                }
            }
        }
    }

    /// Evaluate collection elements left to right, preserving child errors.
    fn eval_elements(&mut self, elements: &[Expr], env: &Env) -> Result<Vec<Value>, Control> {
        let mut values = Vec::with_capacity(elements.len());
        for element in elements {
            values.push(self.eval_expr(element, env)?);
        }
        Ok(values)
    }

    /// A shared call boundary for closures, methods, and `From` conversions.
    fn eval_body(&mut self, body: &Expr, env: &Env, span: Span) -> Result<Value, Control> {
        self.enter_call(span)?;
        let outcome = self.eval_expr(body, env);
        self.leave_call();
        match outcome {
            Ok(value) | Err(Control::Return(value)) => Ok(value),
            Err(error) => Err(error),
        }
    }

    /// Methods and conversions see globals and their bindings, never caller locals.
    fn eval_method(
        &mut self,
        method: &Method,
        receiver: Option<Value>,
        args: Vec<Value>,
        env: &Env,
        span: Span,
    ) -> Result<Value, Control> {
        if args.len() != method.params.len() {
            return Err(RuntimeError::ArityMismatch {
                expected: method.params.len(),
                found: args.len(),
                span,
            }
            .into());
        }
        let mut local = env.root();
        if let Some(receiver) = receiver {
            local = local.extend("self".into(), receiver);
        }
        for (param, arg) in method.params.iter().zip(args) {
            local = local.extend(param.name.clone(), arg);
        }
        self.eval_body(&method.body, &local, span)
    }
}

/// Looks up a built-in method by name. For a type name such as `String`,
/// uses a sample value only for lookup so the caller can report `NoReceiver`
/// if the method requires an instance.
fn builtin_receiver_method(receiver: &Value, name: &str) -> Option<BuiltinId> {
    match receiver {
        Value::Type(ty) => match ty.as_str() {
            "Int" => builtin_method(&Value::Int(0), name),
            "Bool" => builtin_method(&Value::Bool(false), name),
            "String" => builtin_method(&Value::Str(Rc::from("")), name),
            _ => None,
        },
        instance => builtin_method(instance, name),
    }
}

/// Extend `env` with a matching pattern's bindings; `None` means try the next arm.
fn match_pattern(pattern: &Pattern, value: &Value, env: &Env) -> Option<Env> {
    match (pattern, value) {
        (Pattern::Wild(_), _) => Some(env.clone()),
        (Pattern::Var(name, _), _) => Some(env.extend(name.clone(), value.clone())),
        (Pattern::Lit(lit, _), _) if lit_value(lit) == *value => Some(env.clone()),
        (Pattern::Ctor(name, patterns, _), Value::Ctor(tag, values)) if name == tag => {
            match_parts(patterns, values, env)
        }
        (Pattern::Tuple(patterns, _), Value::Tuple(values)) => match_parts(patterns, values, env),
        (Pattern::List(patterns, rest, _), Value::List(list)) => {
            let mut tail = list;
            let mut local_env = env.clone();
            for pattern in patterns {
                let (head, remaining) = tail.uncons()?;
                local_env = match_pattern(pattern, head, &local_env)?;
                tail = remaining;
            }
            match rest {
                Some(name) => Some(local_env.extend(name.clone(), Value::List(tail.clone()))),
                None => tail.is_empty().then_some(local_env),
            }
        }
        (Pattern::Cons(head, tail, _), Value::List(list)) => {
            let (first, rest) = list.uncons()?;
            let local_env = match_pattern(head, first, env)?;
            match_pattern(tail, &Value::List(rest.clone()), &local_env)
        }
        (Pattern::Struct(name, patterns, _), Value::Struct(tag, fields)) if name == tag => patterns
            .iter()
            .try_fold(env.clone(), |local_env, (name, pattern)| {
                let (_, value) = fields.iter().find(|(field, _)| field == name)?;
                match_pattern(pattern, value, &local_env)
            }),
        (Pattern::Or(left, right, _), _) => {
            match_pattern(left, value, env).or_else(|| match_pattern(right, value, env))
        }
        _ => None,
    }
}

fn match_parts(patterns: &[Pattern], values: &[Value], env: &Env) -> Option<Env> {
    if patterns.len() != values.len() {
        return None;
    }
    patterns
        .iter()
        .zip(values)
        .try_fold(env.clone(), |local_env, (pattern, value)| {
            match_pattern(pattern, value, &local_env)
        })
}

fn type_error(expected: Ty, found: &Value, span: Span) -> Control {
    Control::Raise(RuntimeError::TypeError {
        expected,
        found: type_of(found),
        span,
    })
}

fn expect_int(value: Value, span: Span) -> Result<i64, Control> {
    match value {
        Value::Int(number) => Ok(number),
        bad => Err(type_error(Ty::int(), &bad, span)),
    }
}

fn expect_bool(value: Value, span: Span) -> Result<bool, Control> {
    match value {
        Value::Bool(boolean) => Ok(boolean),
        bad => Err(type_error(Ty::bool(), &bad, span)),
    }
}

fn expect_list(value: Value, span: Span) -> Result<List, Control> {
    match value {
        Value::List(list) => Ok(list),
        bad => Err(type_error(Ty::list(Ty::unit()), &bad, span)),
    }
}

fn expect_ref(value: Value, span: Span) -> Result<Loc, Control> {
    match value {
        Value::Ref(loc) => Ok(loc),
        bad => Err(type_error(Ty::reference(Ty::unit()), &bad, span)),
    }
}

fn expect_comparable(value: &Value, span: Span) -> Result<(), Control> {
    match uncomparable(value) {
        Some(found) => Err(Control::Raise(RuntimeError::NotComparable { found, span })),
        None => Ok(()),
    }
}

/// Apply an eager operator after both operands have evaluated successfully.
fn eval_binary(op: BinOp, left: Value, right: Value, span: Span) -> Result<Value, Control> {
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => {
            let left = expect_int(left, span)?;
            let right = expect_int(right, span)?;
            if matches!(op, BinOp::Div | BinOp::Mod) && right == 0 {
                return Err(Control::Raise(RuntimeError::DivByZero { span }));
            }
            Ok(match op {
                BinOp::Add => Value::Int(left.wrapping_add(right)),
                BinOp::Sub => Value::Int(left.wrapping_sub(right)),
                BinOp::Mul => Value::Int(left.wrapping_mul(right)),
                BinOp::Div => Value::Int(left.wrapping_div(right)),
                BinOp::Mod => Value::Int(left.wrapping_rem(right)),
                BinOp::Lt => Value::Bool(left < right),
                BinOp::Le => Value::Bool(left <= right),
                BinOp::Gt => Value::Bool(left > right),
                BinOp::Ge => Value::Bool(left >= right),
                _ => unreachable!("integer operators are matched above"),
            })
        }
        BinOp::Eq | BinOp::Ne => {
            expect_comparable(&left, span)?;
            expect_comparable(&right, span)?;
            Ok(match op {
                BinOp::Eq => Value::Bool(left == right),
                BinOp::Ne => Value::Bool(left != right),
                _ => unreachable!("equality operators are matched above"),
            })
        }
        BinOp::Concat => match (left, right) {
            (Value::Str(left), Value::Str(right)) => {
                Ok(Value::Str(Rc::from(format!("{left}{right}"))))
            }
            (Value::List(left), Value::List(right)) => Ok(Value::List(left.concat(&right))),
            (Value::Str(_), bad) => Err(type_error(Ty::str(), &bad, span)),
            (Value::List(_), bad) => Err(type_error(Ty::list(Ty::unit()), &bad, span)),
            (bad, _) => Err(type_error(Ty::str(), &bad, span)),
        },
        BinOp::Cons => {
            let tail = expect_list(right, span)?;
            Ok(Value::List(List::cons(left, tail)))
        }
        BinOp::And | BinOp::Or => unreachable!("short-circuit operators are handled in eval_expr"),
    }
}

mod head {
    use crate::ast::Decl;
    use crate::interp::value::Value;
    use crate::interp::Interpreter;

    impl Interpreter {
        /// The key of `v`'s head in `self.methods`: a struct's name, the
        /// name a `Value::Type` carries, the type that declares a
        /// constructor, or a built-in head ("Int", "Bool", "String", "()",
        /// "[]"). A tuple, reference, closure, or relation has no head.
        pub fn head_key(&self, v: &Value) -> Option<String> {
            let key = match v {
                Value::Struct(n, _) | Value::Type(n) => n.clone(),
                Value::Ctor(c, _) => self.declaring_type(c)?,
                Value::Int(_) => "Int".to_string(),
                Value::Bool(_) => "Bool".to_string(),
                Value::Str(_) => "String".to_string(),
                Value::Unit => "()".to_string(),
                Value::List(_) => "[]".to_string(),
                _ => return None,
            };
            Some(key)
        }

        /// The name of the `type` declaration with a constructor `c`.
        fn declaring_type(&self, c: &str) -> Option<String> {
            let declares = |d: &Decl| match d {
                Decl::Type(_, vs) => vs.iter().any(|x| x.name == c),
                _ => false,
            };
            let (name, _) = self.program.decls.iter().find(|(_, d)| declares(d))?;
            Some(name.clone())
        }
    }
}
