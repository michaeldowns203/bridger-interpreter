# Milestone 8 Description
## Concept Questions
> In `media.brg` (above), the one call `x.describe()` inside `catalogue` runs `Book`'s method during the first call and `Song`'s during the second.
> Trace how your evaluator's `Method` arm picks the body each time: what head key it computes, which table it looks in, and how it builds the body's
> scope. Then explain why `Book.new("Dune", 412)` is accepted while `Pos.sum()` is `NoReceiver`. Why does the body's scope start from
> `env.root()` and not from the caller's environment?

My `Method` arm in [`eval.rs`](src/interp/eval.rs) first evaluates the receiver `x` in the lambda's environment, where
`map` has passed it the current list element. It then evaluates the explicit arguments, which are empty for `describe()`.
In the first call to `catalogue`, each element is a `Value::Struct` named `Book`, so `head_key(&receiver)` gives `"Book"`.
The arm checks `self.conversions` at the call's span for a checker-recorded method choice. There is no entry for this
call through the `Describe` bound, so it looks up `("Book", "describe")` in `self.methods`. In the second call to
`catalogue`, the same expression receives a `Song`, and the lookup key becomes `("Song", "describe")`.
Both methods take `self`, so my arm passes the evaluated receiver to `eval_method`. It checks the zero-argument count,
starts with `env.root()`, and binds `self` to the current book or song. Then `eval_body` runs the selected body in that
scope, so `self.pages` reads the current book's page count and `self.secs` reads the current song's duration.

`Book.new("Dune", 412)` has a `Value::Type("Book")` receiver and selects a method without `self`, so the associated call is
accepted and its two arguments bind `title` and `pages`. `Pos.sum()` also has a type receiver, but `sum` requires a value for
`self`, so the pairing check reports `NoReceiver`. Starting from the root lets method bodies see globals while preventing
unrelated caller locals from becoming visible; using the caller's whole environment would introduce dynamic scope.

> When `media.brg`'s checker meets `x.describe()`, `x` has type `T`, which has no `impl`. Explain how your `Method` arm still finds `describe` and
> its result type, and what changes when `impl Describe for Song` becomes `impl Song`. Why is a call such as `T.describe()`, with the type
> parameter itself as the receiver, rejected as `TypeParamCall`?

My `Method` arm in [`types/check.rs`](src/types/check.rs) first checks the receiver `x`. The lambda declares `x: T`,
so the receiver's type resolves to `T`. My arm passes that type and the name `describe` to `find_method`. No concrete
impl or built-in method matches, so `bound_sig` looks up the bound on `T` from `catalogue<T: Describe>`. It opens the
`Describe` trait declaration and finds the signature `fn describe(self) -> String`. With that signature, `find_method`
returns `Ok(Some(found))`, so my arm skips the missing-method branch. Since `x` is a value receiver (`associated` is
false) and the signature takes `self` (`found.has_self` is true), neither receiver error applies. My arm then passes
`found` to `method_sig`, which gives it an empty list of explicit parameter types and the return type `String`.
The empty list matches the zero arguments in `x.describe()`, so `finish_expr` records `String` as the call's type.

Changing to `impl Song` leaves an inherent method that a concrete `Song` can call, but it
no longer supplies evidence for `Describe`, so passing songs to `catalogue<T: Describe>` fails the bound check.
The generic `catalogue` body still checks using its declared bound; it is the call with songs that reports `UnsatisfiedBound`.

For `T.describe()`, my arm recognizes the bare type parameter before looking for a method and reports `TypeParamCall`.
Generic type arguments are not passed to the evaluator as runtime receivers, so `T` cannot supply a concrete head for dispatch.
In contrast, `x.describe()` has an actual value whose head is available at runtime.

> The chapter's `Log` example implements `Record<String>` and `Record<Int>`, and `Log { lines: [] }.record("start").record(7)` prints
> `["start", "#7"]` when checked but `["start", 7]` when run unchecked. Both calls have the head `Log` and the name `record`. Explain what
> the checker records, where your evaluator's `Method` arm reads it, and why the unchecked run takes the other path. What does this say about
> whether dispatch by head alone determines the method?

My checker calls `find_method`, whose `choose_instance` tests the arguments against the competing signatures and calls
`record_conversion` with the chosen `Method` at each call's span. Despite its name, this conversion table also stores method
instance choices: the string argument selects `Record<String>`, and `7` selects `Record<Int>`. My evaluator reads
`self.conversions.get(span)` before consulting `self.methods`, so the integer instance adds `"#"` and delegates to the string
instance, producing `["start", "#7"]`.
The provided `Interpreter::check` installs the table returned by `Checker::check_and_elaborate`; checking types alone without
installing that table would not change runtime dispatch. The call inside the integer instance also has its own recorded
choice of the string instance.

Unchecked execution has no recorded choices, so both calls use the first body stored under `("Log", "record")`, the string
instance. Runtime parameter binding does not enforce its annotation, so the second call appends the integer unchanged.
The head and method name identify the available operation, but do not distinguish several instances of a generic trait;
checked execution needs the argument-based choice as well.

> In the chapter's `?` example, `add("a", "z")` prints `Err(Missing("z"))`. Trace what your checker's `Try` arm does with `lookup(k)?`, whose
> error type is `NotFound` inside a function returning `Result<Int, AppError>`, and what your evaluator's `Try` arm does with the `Err`. Why does
> the same program run unchecked print `Err(NotFound { key: "z" })`, and why must nothing be recorded when the two error types already
> agree?

My checker's `Try` arm first resolves the type of the operand `lookup(k)` to `Result<Int, NotFound>`. The match on
`TyKind::Named(name, args)` accepts `"Result"` with two type arguments, so `args[0]` is `Int` and `args[1]` is
`NotFound`. Next, `ctx.ret()` gives my arm the declared return type of `add`, which is `Result<Int, AppError>`.
I build `carrier` by reusing the operand's name `"Result"` with two fresh type variables from `ret_args`. Unifying
this `Result<α, β>` with the return type checks that `add` also returns a `Result` and binds `α` to `Int` and
`β` to `AppError`. If `add` returned `Option<Int>`, the outer names would differ and the check would fail here.

By the time my arm reaches `if name == "Result"`, both outer types have been checked. Now it compares the two error
arguments: `args[1]` is the `NotFound` that `lookup` can produce, and `ret_args[1]` resolves to the `AppError` that
`add` can return. When those types fail to unify, I restore the saved inference-variable solutions and call
`find_from`. It finds `impl From<NotFound> for AppError`, and `record_conversion` saves its `from` method at the
`?` span. If no conversion fits, the arm reports `Mismatch` with expected `AppError` and found `NotFound`. The type
of `lookup(k)?` comes from the operand's `args[0]`, so it is `Int`. The two success types happen to be `Int` in
this example, but the checker never requires them to match each other.

At runtime, the first lookup in `add("a", "z")` produces `Ok(40)`, so my evaluator's `Try` arm unwraps `40` and evaluation
continues. The second lookup produces `Err(NotFound { key: "z" })`. The pattern `("Err", [payload])` picks out the
`NotFound` value, and `self.conversions.get(span)` retrieves the method the checker recorded for this particular `?`.
I call `eval_method` with `None` for the receiver and the payload as its only argument. Starting from `env.root()`,
it binds `e` to `NotFound { key: "z" }`, so the conversion body `Missing(e.key)` produces `Missing("z")`.

The Rust `?` on `eval_method(...)?` lets evaluation continue with that converted payload when the method succeeds.
My `Try` arm wraps it in a new Bridger `Err` and sends it out as `Control::Return`. This skips the rest of the addition,
and `add`'s `eval_body` catches the return and gives its caller `Err(Missing("z"))`. In an unchecked run the table is
empty, so the arm sends the original `Err(NotFound { key: "z" })` out as `Control::Return`. When the error types already
unify, the checker deliberately leaves the entry empty too, preserving the original payload and avoiding any effects
that running a conversion might have.

> A rule filter that calls `same(b).describe()`, where `same` returns its `Book` argument and `b` is a generator variable, is rejected as impure when
> `Song`'s `describe` prints, although `Book`'s has no effect. Writing `b.describe()` is accepted. Explain both results through the callee keys your
> purity walk gets from `calls::method_callee`, and say how your code builds the witness. Why is the purity judgment coarser than the checker,
> which knows that `same(b)` has type `Book`?

Before my checker visits the filter, `Purity::new` uses `calls::method_keys` and `calls::method_bodies` to build the call
graph. The entries `Book.describe` and `Song.describe` each contain that head's implementation. The entry `.describe`
contains both bodies because its empty head means the receiver type is unknown. My `find_impure` marks a key impure
if any body under it reaches an effect. The direct call to `println` in the song method therefore marks both
`Song.describe` and `.describe` impure. The effect-free `Book.describe` stays out of the impure set.

For both filters, `calls::method_callee` gets the binding `b: Book` from the generator's declared column type.
What changes is the expression it passes to `receiver_head`. In `b.describe()` the receiver is `Expr::Var(b)`, so
the helper looks up `b` and gets the head `Book`. My walk follows `Book.describe` alone. Since that key is absent
from the impure set, `through` returns no witness and the filter is accepted.

In `same(b).describe()` the receiver is the whole call `same(b)`. My `effect` walk checks that call first and finds
no effect because `same` just returns its argument. When the walk asks which `describe` body to follow,
`receiver_head` has no case for `Expr::Call`, so it returns `None`. The type checker can use the signature of
`same` to infer that its result is a `Book`. The purity walk checks what calling `same` can do, but it does not
infer the return type. In `method_callee`, `head.as_deref().unwrap_or("")` supplies the empty head, giving the key
`.describe`. My `through` finds that key in the impure set and searches its bodies. The song body's direct call to
`println` gives the witness `[println]`. Prepending the key the filter followed gives `[.describe, println]`,
which `check_pure` reports in `RuleError::Impure`.

The question assumes an effect-free `Book.describe`. The chapter's original `media.brg` formats the page count with
`to_string(self.pages)`, which Bridger classifies as an effect. Using that exact body in the filter gives
`[Book.describe, to_string]` even for `b.describe()`. Returning just `self.title` gives the pure book method in the question.

## How you implemented it

> Walk through your evaluator's `Struct`, `Field`, and `Method` arms: the order in which each evaluates its parts and makes its checks, and how
> `Struct` arrives at declaration order. Naming the provided tools you used (`Value::Struct`, `Value::Type`, `head_key`, `builtin_method`,
> `enter_call` / `leave_call`) is encouraged.

My `Struct` arm evaluates every field expression in source order before validating the literal. It then puts the values in a
map, rejecting duplicate names, checks that the name declares a struct, and removes each declared field from the map in
declaration order. A missing field fails during that traversal; afterward, the first supplied field still in the map is an
unknown field. The ordered pairs become `Value::Struct`, so side effects follow the literal's order while stored fields
follow the declaration. The validation errors, in that order, are `DuplicateField`, `NotAStruct`, `MissingField`, and
`NoSuchField`, all at the whole literal. If evaluating a field instead raises an error or returns early, Rust's `?` propagates
it immediately, before later fields or validation. 

My `Field` arm evaluates its receiver once and returns the named field, or reports `NoSuchField` at the access if the receiver 
is not a struct or lacks that field.

My `Method` arm evaluates the receiver first, then all arguments left to right, before checking the method or its arity.
It computes `head_key`, but gives a recorded choice priority over a lookup in `self.methods`. For a found method, a
`Value::Type` receiver with `has_self` gives `NoReceiver`, and a value receiver without `has_self` gives `NotAMethod`.
Then `eval_method` checks the explicit argument count (`ArityMismatch`), builds the root-based scope, and binds `self` when
needed followed by the parameters. If neither table supplies a method, my arm calls `builtin_receiver_method` to look
for a built-in operation. For example, in `"b".cmp("a")`, the provided `builtin_method` recognizes `cmp` on a string
receiver and returns the ID for `Native::Cmp`. At that point `values` contains only the explicit argument, `"a"`.
My arm uses `values.insert(0, receiver)` so `eval_prelude` receives `["b", "a"]` and compares the receiver to the argument,
yielding `Greater`. If the lookup finds no built-in operation, the call reports `NoSuchMethod`.
These dispatch and arity errors blame the whole call. 

My shared `eval_body` calls `enter_call`, evaluates the body, then calls `leave_call` before propagating an error or catching 
`Control::Return`. If `enter_call` itself rejects the call, no frame was entered and there is nothing to leave.
The `builtin_receiver_method` wrapper also uses representative built-in values to recognize a self-taking method called on
a type name and report `NoReceiver`; those values are only used for lookup. Native arity errors are adjusted to exclude the
implicit receiver, so they count the arguments written at the method call.

> Describe your checker's `Struct`, `Field`, and `Method` arms: how you use `instantiate_struct` and `Ty::substitute` to check a generic
> struct's fields, how the `Method` arm decides what its receiver is, and how it tells `FieldNotMethod` from `NoSuchMethod`.

My `Struct` arm uses `struct_decl`: an absent name gives `UnknownType`, while a name with another declaration gives
`NotAStruct`. I use `unique_field_names` with `Expr::span` to reject a duplicate at its second initializer.
I use the returned names to find the first missing declared field before calling `instantiate_struct`.
That helper creates fresh variables for the generic parameters, registers bounds, and unifies a matching expected struct
type. I apply its substitution with `Ty::substitute` to each declared field type and check the field's expression against
that type. For `Box<T> { item: T }`, the substitution maps `T` to one fresh variable shared by the `Box` result and its
`item` field; checking `Box { item: 3 }` fixes that variable to `Int`. Duplicate and unknown fields blame their value
expressions; missing fields blame the literal. 

My `Field` arm infers and resolves the receiver, then substitutes its actual type arguments into the requested field's declaration.
Thus reading `item` from `Box<Int>` substitutes the already-known `Int`, rather than allocating a new unknown. A missing
field produces `NoSuchField` at the access. An unresolved receiver uses `undetermined`, which reports `Ambiguous` unless
the expression is in dead code; a known non-struct produces `FieldOfNonStruct`.

My `Method` arm recognizes a bare type name as `Expr::Ctor` with no arguments and calls `type_receiver`, rejecting type
parameters first with `TypeParamCall`. A type returned by that helper makes the call associated; otherwise, the arm infers
and resolves the receiver expression, using `undetermined` if its type remains unknown. It calls `find_method`, which
searches impls, built-in conformances, then bounds; if nothing is found, a value receiver whose struct
has a field of that name produces `FieldNotMethod`, while other missing operations produce `NoSuchMethod`. For a found
method, it checks the `self` pairing, then gets parameter and return types from `method_sig`. That helper substitutes
`Self` with the receiver type, solves an impl's generic parameters against the receiver, and registers its bounds. The arm
checks argument count and checks each argument against its parameter type. Finally, `finish_expr` unifies the result with
the expected type when present, resolves it, and records it at the expression's span, as the other arms do.

When the receiver itself returns early, the field or method arm marks the enclosing expression as diverging and skips
dispatch; the method arm still checks the unreachable arguments for concrete type errors. `finish_expr` gives a diverging
expression a fresh result type instead of requiring the ordinary field, struct, or method result to match its context.
It still unifies that fresh type with the expected type. The first diverging field initializer or method argument marks
the enclosing expression as diverging. The `leaves` guard records the remaining source range once, and the loop still
checks later initializers or arguments for concrete type errors.

> Describe how you extended your purity walk and `check_guards`: which new forms only descend, how a method key joins your impurity fixpoint and
> recursion check, and where `is_prelude_fn` comes in.

Struct literals and field accesses only require the existing `subexprs` traversal: their field values or receiver must be
pure. I check a method call's receiver and arguments first, then follow the key from `calls::method_callee`. For `?` I
check the operand first, then follow the bodies of the program's `impl From` conversions. `Purity::new`
uses `method_keys`, `method_bodies`, and `method_params` to add both concrete and conservative method keys to the same body
and call maps used for functions. Parameters and `self` are locals, and function-typed parameters participate in the
higher-order check. `find_impure` repeatedly marks keys whose bodies reach effects; `refs` and `follow_calls` supply the
reachability used by the recursion check.
The method keys are `Head.m` when declarations settle the receiver and `.m` when they do not. I keep a separate graph
entry for `?` because an inherent method can also be named `from`. An explicit call through an unknown receiver can reach
that inherent method. A `?` can reach only trait conversions, and its witness uses the name `.from`. When there are no
`impl From` declarations, only the operand contributes to the purity of `?`. `recursive(key)` starts from that key's
direct callees, follows their calls, and rejects a filter if the key can reach itself. `Body::new` combines parameter names
with `bound_names(body)` so local bindings cannot be mistaken for top-level functions.

`calls::is_prelude_fn` marks the Bridger-written prelude functions as trusted for recursion and higher-order checks, but
the methods they reach still undergo those checks; trusted functions are not skipped by the impurity walk. My `check_guards`
reuses the graph's function and concrete-method body
scopes, skipping `.m` entries that would repeat the same bodies, and also visits globals and rules. Guards use the same
higher-order and effect checks as filters, while continuing to allow recursion.
Its visitor checks every match guard, including those nested inside methods. A higher-order violation remains `HigherOrder`,
while an effect produces `ImpureGuard` with the witness; it omits the filter's `recursive` check.

> Point out anything that was tricky, a bug you fixed, or a design choice you made. If you used an assistant, say what you had it do and how you
> checked its work.

I chose to use a temporary map when evaluating a struct literal. After evaluating the initializers in source order,
I remove each value from the map by name as I walk the declaration. That gives me the fields in declaration order
and leaves any extra fields in the map for the final check.

I split method calls into two steps. `eval_method` takes the selected method and its already evaluated arguments.
It checks the argument count, starts from `env.root()`, binds `self` if it receives a receiver, and pairs each
parameter with its argument. It then passes the method body and that scope to `eval_body`. Closures use the same
helper after setting up their own scope. The tricky
part in `eval_body` was saving the outcome before calling `leave_call()`. That way an early return or runtime error
still releases the call frame. I can then turn a Bridger return into the value of the call or propagate the error.

I used `unique_field_names` to share the duplicate check between struct literals and struct patterns. Both walk the
fields in source order, but one has expressions and the other has patterns. Passing `Expr::span` or `Pattern::span`
lets the helper report the second occurrence at the right location. It returns the names it saw, so the literal
checker can also use that set to find a missing field.

I asked Codex to help implement M8 and review it against the specification. I then worked through the evaluator,
type checker, and purity checks in source order, asking follow-up questions where I couldn't trace a step myself.
Verification included all 403 tests in `cargo m8`, formatting, and Clippy, plus checked and unchecked runs of the chapter's examples.
