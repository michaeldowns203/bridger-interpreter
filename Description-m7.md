# Milestone 7 Description
## Concept Questions
> `calc.brg` (above) prints `Err("divide by zero")` for `Div(Num(1), Add(Num(0), Num(0)))`. Trace that call through your code: which arm of the
> `match` runs at each level, what your matcher binds, and what your `Try` arm does when `result(r)?` sees an `Ok`. Then explain how a failing `?`
> leaves the enclosing function: what your evaluator raises, and which part of your earlier code turns it into the function's result.

My `Match` arm in [`eval.rs`](src/interp/eval.rs) evaluates the value being matched once, then tries the arms in order.
The outer call matches `Div(l, r)`, binding `l` to `Num(1)` and `r` to `Add(Num(0), Num(0))`. Evaluating
`result(r)` matches `Add(l, r)`, with both names bound to `Num(0)` in that call's environment. Each recursive call
matches `Num(n)`, binds `n = 0`, and returns `Ok(0)`. In `Ok(result(l)? + result(r)?)`, each `?` runs my `Try`
arm, which calls `eval_expr` on its operand, matches the resulting `Ok` constructor's single argument, and returns
that argument with `Ok(inner.clone())` in Rust. The addition therefore receives `0` and `0`; the outer Bridger
`Ok(...)` constructor wraps their sum as `Ok(0)`. Back in the `Div` arm, `result(r)?` unwraps that to `0`, so
`d == 0` selects `Err("divide by zero")`. The outer `Div` call never evaluates `result(l)`, so `Num(1)` is not visited.

That particular error is returned normally by the `if` branch. If a `?` instead receives an `Err` or `None`, my
`Try` arm raises `Control::Return` containing the unchanged constructor value. Rust's `?` propagates that control
out through `eval_expr` until the earlier `Call` arm catches it and turns it into the function's ordinary result.

> `gap.brg` (above) is rejected before it runs, although `main` never builds a `Div`. Show what your `normalize` produces for each arm of `size`,
> what your `signature` returns for `Calc`, and how `covers` concludes that a value escapes every row. Why must `signature` return `None` for `Int`,
> and what would go wrong if it returned the literals that appear in the arms?

In [`types/check.rs`](src/types/check.rs), my `normalize` turns `Num(_)` into
`Pat::Con(Con::Ctor("Num"), [Pat::Wild])` and `Add(l, r)` into
`Pat::Con(Con::Ctor("Add"), [Pat::Wild, Pat::Wild])`, using square brackets here for the vectors.

My `signature` resolves the scrutinee's type, looks up the `Calc` declaration, and collects each variant's name
and field types. This gives `Num` with `[Int]`, `Add` with `[Calc, Calc]`, and `Div` with `[Calc, Calc]`.
It substitutes actual type arguments for generic parameters when needed; `Calc` has none, so its field types
stay unchanged. This list comes from the declaration, not from the match arms or the values built by `main`.

My `is_exhaustive` passes the normalized unguarded patterns, the resolved type `Calc`, and the closure
`|ty| self.signature(ty)` to the provided `covers`. The closure lets the algorithm request a type's possible
constructors as it checks coverage. `covers` puts each pattern in a row and calls `useful` with an additional
wildcard, asking whether it could match anything the existing rows miss. `useful` compares the rows' outer
constructors, `Num` and `Add`, with the complete signature and finds that `Div` is missing. It then calls
`default_rows` to keep any wildcard rows that could still cover that missing constructor. There are none:
the wildcards inside `Num` and `Add` only match their arguments. With no rows or columns left, `useful` returns
`true`, so `covers` returns `false` and the checker rejects the match. `Div(Num(1), Num(2))` is one value it misses.

For `Int`, `signature` returns `None`, requiring a wildcard or variable to finish coverage. Returning just the
literals in the arms would incorrectly treat those as all possible integers and accept a match that misses others.

> `match (Some(1), true) { (None, _) => 0, (_, false) => 1 }` is not exhaustive, but neither column alone has a missing constructor. Name a value
> that escapes both arms, and explain how the usefulness test finds the gap by looking at the two columns together. Then explain why your
> `is_exhaustive` leaves out a guarded arm, using `match Err("no") { Ok(n) if n > 0 => n, Ok(_) | Err(_) => 0 }`.

`(Some(1), true)` escapes both arms: its first component is not `None`, and its second is not `false`.
Looking at each column separately hides this gap because each contains a wildcard. Those wildcards belong to
different arms, though; matching the first component of one arm and the second component of another is not enough.

The provided `useful` first specializes the tuple constructor, turning the patterns into two-column rows:
`[None, Wild]` and `[Wild, false]`. In the first column, the only explicit constructor is `None`, while
`signature(Option<Int>)` also includes `Some`. To check what could cover a `Some`, `default_rows` keeps only the
row starting with `Wild` and removes that column. The remaining row is `[false]`: the second component must
still satisfy the same arm. Comparing it with `signature(Bool)` reveals the missing `true`. Another
`default_rows` call leaves no rows, so `useful` returns `true` and `covers` returns `false`. This preserves the
connection between components instead of treating the columns as independent matches.

My `is_exhaustive` includes only arms whose `guard` is `None`. In the second example, `Ok(n) if n > 0` cannot
cover every `Ok`, because the guard rejects zero and negative values. The coverage check leaves this arm out
entirely; it neither counts the pattern as unconditional nor analyzes which values satisfy the guard. A more
advanced checker could recognize that guards such as `n > 0` and `n <= 0` together cover all integers, but guards
can also call arbitrary pure functions, so proving coverage this way is not generally decidable. Bridger uses
the conservative rule of requiring the unguarded arms to cover everything. Here, `Ok(_) | Err(_)` does that by
itself. Guarded arms still participate at runtime; `Err("no")` fails the first pattern and reaches the second
arm, producing `0`.

> `match (1, 2) { (a, a) => a, _ => 0 }` is `NonLinearPattern` and `match Some(1) { Some(a) | None => 0 }` is `OrPatternBindings`.
> Point at where your `check_pattern` catches each one. Why does Bridger reject a repeated variable instead of reading it as an equality test, and
> why must both sides of an `|` bind the same names at the same types?

The variable branch of my `check_pattern` calls `bind_pattern`, which searches the bindings already collected
for this pattern. The second `a` in `(a, a)` finds the first and reports `NonLinearPattern` at the second occurrence.
The `Or` branch checks each side with a separate copy of the existing bindings, then compares the newly bound names
and unifies their types. `Some(a)` adds `a`, while `None` adds nothing, so it reports `OrPatternBindings` at the whole
or-pattern.

A pattern variable introduces a binding; it does not implicitly compare against an earlier binding. An equality
condition can be written explicitly as `(a, b) if a == b`. Both sides of `|` must provide the same names and types
because the same guard and body run whichever side matches.

> A rule filter that reaches a recursive function is `Recursive`, yet a guard may reach one: `match 1 { k if false and up(k) => 0, _ => 1 }`
> is accepted, where `up` calls itself. Explain why the two places are treated differently, and how your `check_guards` reuses your M6 purity
> judgment while allowing recursion. How does your code build the witness `[ping, println]` for a guard that calls `ping`, which prints?

A rule filter must finish so the engine can complete each fixpoint round; Bridger conservatively rejects recursion
even when a particular recursive call would terminate. A guard must be pure, but it need not terminate. In this
example, `false and up(k)` never calls `up` because `and` short-circuits.

My `check_guards` in [`relations/check.rs`](src/relations/check.rs) reuses `Purity`, `reached`, `check_higher_order`,
and `effect`, but omits the `recursive` check used by `check_pure`. Its scopes include pattern variables as locals.
For `ping`, `find_impure` first discovers that its body reaches `println`. When the guard is checked, `effect`
uses `through` to inspect the called body, finds its witness `[println]`, and prepends `ping`, producing
`[ping, println]` in `ImpureGuard`.

## How you implemented it

> Walk through your matcher from start to finish: one sentence per kind of pattern, saying how it decides whether the value fits and what it binds.
> Say how your `::` and `...rest` arms keep the tail shared, and how your `|` arm tries its sides. Naming the provided tools you used (`Value::Ctor`,
> `List::uncons`, `Pattern::binders`, `type_of`, `Control`) is encouraged.

The evaluator first evaluates the scrutinee once, then calls `match_pattern` on each arm's pattern in order until
one matches and its guard, if present, passes. My `match_pattern` returns an extended `Env` on success or `None`
when the value does not fit:

- A wildcard accepts any value and adds no binding.
- A variable accepts any value and extends the environment with its name and value.
- A literal compares the value with `lit_value(lit)` and binds nothing.
- A constructor requires the same `Value::Ctor` tag and argument count, then `match_parts` recursively matches the arguments and collects their bindings.
- A tuple requires the same width, then uses `match_parts` on its components.
- A list matches its prefix through `List::uncons`, then either requires an empty tail or binds `...rest` to a cheap clone of the existing shared tail.
- A cons pattern requires a nonempty list, matches its head, and matches its tail using a clone of the shared tail rather than rebuilding the list.
- A struct requires the same struct name and each requested field, recursively matching those fields while ignoring omitted ones.
- An or-pattern tries the left side first and, only if it fails, tries the right side with the original environment.

The evaluator gives each arm the environment at the `match`, so failed patterns and false guards cannot leak
bindings into later arms. It checks a guard with `expect_bool`, which uses `type_of` for an error, and reports
`NonExhaustiveMatch` only after every arm has failed.

> Describe your checker's `Match` and `Try` arms: how you check each arm on its own copy of the context, when you call `is_exhaustive`, and how
> `?` decides between `TryInNonCarrierFunction`, `TryInLambda`, and a `Mismatch` of error types.

My checker's `Match` arm first infers the scrutinee's type and chooses one result type: the expected type, or a fresh
inference variable. For each arm, `check_pattern` collects bindings and `extend_all` adds them to a copy of the
original context. The guard is checked against `Bool` and the body against the shared result type. Only after all
arms check does `is_exhaustive` run, so a body mismatch takes precedence over a coverage gap. A diverging scrutinee
marks the rest unreachable, and a nonempty match whose bodies all diverge is recorded as diverging too.

My `Try` arm first checks the operand. If it diverges, the checker marks the rest unreachable and gives the `?`
a fresh type. Otherwise, it resolves the operand's type and requires `Option<T>` or `Result<T, E>`; another type
gives `TryOnNonCarrier`, and an unresolved type gives `Ambiguous` unless it is in dead code.

Next, it gets the enclosing function's return type, reporting `ReturnOutsideFunction` if there is none. It
builds the same outer type (`Option` or `Result`) with fresh, unknown type arguments and unifies that with the
return type. For example, a `Result<Int, String>` operand makes it check the return type against `Result<A, B>`,
where `A` and `B` are new inference variables. This allows a return type of `Result<Bool, String>` without
requiring `Bool` to equal the operand's success type, `Int`. If the return type cannot fit that outer type,
the checker reports `TryInNonCarrierFunction`, or `TryInLambda` inside a lambda.

If this step fixes a previously unknown return type, `note_try_pinned` records it. For `Result`, the checker
then unifies the operand's error type with the enclosing return type's error type. A failure gives `Mismatch`,
with the enclosing error type as expected and the operand's error type as found; M7 does not convert errors.
Finally, `finish_expr` gives the `?` expression the operand's success type `T` and checks it against any expected
type. Later, if checking a lambda body produces a `Mismatch` whose expected type equals its pinned return type,
the `Lambda` arm reports `TryInLambda` instead; other errors keep their original form.

> Point out anything that was tricky, a bug you fixed, or a design choice you made. If you used an assistant, say what you had it do and how you
> checked its work.

Generic handling was the trickiest part, especially following one type parameter through several representations.
For `Some(3)`, `instantiate_generics` maps `T` to a fresh inference variable, and `instantiate_type` uses that same
variable in `Option<T>`'s instantiated result type. Substituting it into `Some`'s field type connects the argument
to the result: checking `3` solves the variable as `Int`, so `resolve` can read the result as `Option<Int>`.
Cloning a `Meta` keeps its ID; it does not create another unknown. I also had to distinguish this fresh
instantiation from `signature`'s substitution: when checking coverage of `Option<Bool>`, the type argument is
already known, so `signature` substitutes `Bool` into `Some`'s field type rather than creating a new variable.

The `Try` arm adds another distinction. An operand of type `Result<Int, String>` can appear in a function returning
`Result<Bool, String>`: the success types may differ, but the error types must agree. That is why the arm first
creates fresh arguments for the enclosing carrier and then separately unifies the error types. In a lambda, I
needed to understand how `?` can constrain an initially unknown return type, why `ret_ty` still stores a `Meta`,
and why `resolve(expected) == resolve(ret_ty)` identifies the expected return type without eliminating the
mismatch with the value actually found. Shared helpers keep constructor expressions and patterns consistent
about fresh type arguments, substitutions, and bounds.

I asked Codex to implement the evaluator, type checker, and guard checks, explain the code, and review it against
the specification for bugs and duplicated logic. I then worked through each M7 change in detail, asking follow-up
questions until I could trace how the pieces connected. This included constructor lookup, every pattern form,
environment handling, `try_fold`, early returns, generic substitution, inference-variable resolution, coverage,
and guard purity. I checked the explanations against the code and requested further walkthroughs where a step
was unclear, including why `[]` skips `uncons` and how a mismatch can expect the lambda's return type while finding
a different type. Verification also included the cumulative `cargo m7` suite, formatting, and Clippy; all passed. The frozen files and provided helpers were left unchanged.
