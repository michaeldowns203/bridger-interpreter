# Paradigm challenge rationale

I prioritized maintainability. For each problem, I chose a representation that makes it easy to trace an answer by hand and identify the code I would edit if a rule changed.

## [Prerequisites](prerequisites.brg)

**Solution.** I used recursion with imperative state to walk the course graph. I use each course’s position in the names array as its ID. The list operation `prior :: requirements[course]` adds one direct prerequisite to that course’s list. For example, `pl` requires `data_structures` both directly and through `algorithms`. In `prerequisite_count`, a `for` loop checks each prerequisite. On the first visit, it marks the course in the shared `seen` array and adds one plus the recursive count to its local `ref total`. Bridger arrays are shared across calls, so the second path sees the mark and contributes zero. Each query starts with a fresh `seen` array.

**Alternative.** A relational solution needs two rules. If A directly requires B, then B is a prerequisite of A. If B is a prerequisite of A and B directly requires C, then C is also a prerequisite of A. Bridger deduplicates the resulting pairs. Counting the pairs whose first course matches the query then gives the answer.

**Comparison.** I chose the walk because I can follow one query and see exactly where each course is counted. Each new query repeats that work, though. Computing the relation once would be useful if many queries reused the same catalogue.

## [Simplify](simplify.brg)

**Solution.** I used functional tree processing. The `Expr` algebraic data type represents literals, a variable, addition, and multiplication. In `read_expr`, I match on `read_int_opt()`: `Some(n)` gives me a literal, and `None` leaves the word for `read_line()`. For an operator, two recursive calls read its left and right subtrees in order. The helpers use `match` on the two simplified operands and return an `Expr`. For `(x * 1) + 0`, `multiply_terms` returns `X`, then `add_terms` sees `X + 0` and also returns `X`. A new addition rule belongs in one helper.

**Alternative.** An imperative solution could read the tokens into an array and scan them backward with a stack. An operand goes on the stack. An operator pops the left and right operands, simplifies them, and pushes the result.

**Comparison.** I chose recursion because I can trace the prefix input from left to right. Each call consumes exactly one complete operand. With a stack I would also have to keep the scan direction and the operand order consistent. I would use the explicit stack if I needed control over storage for deeply nested expressions.

## [Scheduler](scheduler.brg)

**Solution.** I used imperative simulation. A `while` loop runs one round at a time, and a `for` loop visits job IDs in order. The mutable array `remaining` stores each job’s work. If a job needs more than one quantum, I subtract the quantum from its entry and move to the next job. When a job finishes, I set its entry to zero, print its ID, and decrement `ref unfinished`. If jobs 0, 1, and 2 start a round and job 1 finishes, the next scan skips its zero entry and runs 0 then 2. That is exactly the order in which those jobs rejoined the queue.

**Alternative.** A functional solution could pass a list of `(job ID, work left)` pairs to a recursive function. Each call takes the first pair, gives it one turn, and appends an updated pair only if the job survives.

**Comparison.** I chose the scan because all jobs arrive together and survivors keep their relative order. Updating a job’s remaining work is enough to give it the right place next round. The scan still visits finished slots. If jobs could arrive during a round, I would choose the queue because appending a new job would put it directly behind the jobs already waiting.

## [Ledger](ledger.brg)

**Solution.** I used imperative updates because each transfer depends on the balances left by earlier transfers. The account IDs run from 0 to `n - 1`, so I can use each ID directly as an index into the balance array. A `for` loop processes transfers in order, and a single `if` guards both array writes. With balances 50 and 20, transferring 30 from account 0 to account 1 leaves 20 and 50. A subsequent request to send 60 from account 1 fails the guard. That branch leaves both balances alone and sets `ref first_rejected` only if it still holds −1.

**Alternative.** A functional fold could carry a pair containing the balance list and the first rejection index. A successful transfer would return a list with two entries replaced. A rejection would reuse the list and update only the index if needed.

**Comparison.** Keeping old lists would make it easier to inspect past balances in an audit. Here I only need the final state, and the two adjacent array writes make it easy to verify that every debit has a matching credit.

## [Planner](planner.brg)

**Solution.** Planner shows why I prioritized maintainability in Prerequisites. I reused the recursive function and its imperative state. Each call loops over the course’s prerequisite list and accumulates a local total. All calls for one query share the same Boolean array, so a course contributes only on its first visit. Once I read the credit hours into an array indexed by course ID and passed it to the walk, the only change to the calculation was replacing `1` with `credits[prior]`. If two paths reach `data_structures`, the same visited check that counted it once now counts its four credits once. That let me meet the new requirement with a small edit to the code I already understood.

**Alternative.** A relational solution could derive distinct prerequisite pairs as above. For a query, I could collect the matching course IDs and use a functional `fold` to add their credits.

**Comparison.** I chose the walk because the new credit rule fits exactly where Prerequisites already counts a first visit. I can check that one expression against the new requirement and reuse the same shared-prerequisite example to check for double counting. If the output also had to list the courses behind the total, I would choose the relational version. Its distinct course IDs could supply both outputs.
