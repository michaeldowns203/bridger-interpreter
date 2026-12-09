# Paradigm challenge rationale

I prioritized maintainability. For each problem, I chose a representation that makes it easy to trace an answer by hand and identify the code I would edit if a rule changed.

## [Prerequisites](prerequisites.brg)

**Solution.** I used recursion with imperative state to walk the course graph. Each course name gets an array index, and `requirements[course]` holds a list of its direct prerequisites. For example, `pl` requires `data_structures` both directly and through `algorithms`. In `prerequisite_count`, a `for` loop checks each prerequisite. On the first visit, it marks the course in the shared `seen` array and adds one plus the recursive count to its local `ref total`. The second path sees the mark and contributes zero.

**Alternative and tradeoff.** A relational solution needs two rules. If A directly requires B, then B is a prerequisite of A. If B is a prerequisite of A and B directly requires C, then C is also a prerequisite of A. Bridger deduplicates the resulting pairs, so no visited array is needed. I chose the walk because I can follow one query and see exactly where each course is counted. Each new query repeats that work, though. Computing the relation once would be useful if many queries reused the same catalogue.

## [Simplify](simplify.brg)

**Solution.** I used functional tree processing. The `Expr` algebraic data type represents literals, a variable, addition, and multiplication. `read_expr` consumes the prefix input recursively. The helpers use `match` on the two simplified operands and return an `Expr`. For `(x * 1) + 0`, `multiply_terms` returns `X`, then `add_terms` sees `X + 0` and also returns `X`. A new addition rule belongs in one helper.

**Alternative and tradeoff.** An imperative solution could read the tokens into an array and scan them backward with a stack. An operand goes on the stack. An operator pops the left and right operands, simplifies them, and pushes the result. This gives direct control over storage for deep expressions. I chose recursion because the two recursive calls follow the two children in input order. There is no separate reversal or stack order to check.

## [Scheduler](scheduler.brg)

**Solution.** I used imperative simulation. A `while` loop runs one round at a time, and a `for` loop visits job IDs in order. The mutable array `remaining` stores each job’s work. When a job finishes, I set its entry to zero, print its ID, and decrement `ref unfinished`. If jobs 0, 1, and 2 start a round and job 1 finishes, the next scan skips its zero entry and runs 0 then 2. That is exactly the order in which those jobs rejoined the queue.

**Alternative and tradeoff.** A functional solution could pass a list of `(job ID, work left)` pairs to a recursive function. Each call takes the first pair, gives it one turn, and appends an updated pair only if the job survives. That queue skips finished jobs and can accept a new arrival at the back. My scan revisits finished slots, but all jobs arrive together in this problem. A single array means I only need to keep track of the work remaining for each task; I don't have to worry about maintaining a queue.

## [Ledger](ledger.brg)

**Solution.** I used imperative updates because the input already numbers the accounts. A `for` loop processes transfers in order, and a single `if` guards both array writes. With balances 50 and 20, transferring 30 from account 0 to account 1 leaves 20 and 50. A subsequent request to send 60 from account 1 fails the guard. That branch leaves both balances alone and sets `ref first_rejected` only if it still holds −1.

**Alternative and tradeoff.** A functional fold could carry a pair containing the balance list and the first rejection index. A successful transfer would return a list with two entries replaced. A rejection would reuse the list and update only the index if needed. Keeping old lists would make it easier to inspect past balances in an audit. Here I only need the final state, and the two adjacent array writes make it easy to verify that every debit has a matching credit.

## [Planner](planner.brg)

**Solution.** Planner shows why I prioritized maintainability in Prerequisites. The recursive walk already has one place where a course contributes to the total, immediately after the visited check. Once I read the credit hours into an array indexed by course ID and passed it to the walk, the only change to the calculation was replacing `1` with `credits[prior]`. If two paths reach `data_structures`, the same visited check that counted it once now counts its four credits once. That let me meet the new requirement with a small edit to the code I already understood.

**Alternative and tradeoff.** A relational solution could derive distinct prerequisite pairs as above. For a query, I could collect the matching course IDs and use a functional `fold` to add their credits. That collection could also supply course names for an itemized report. For the single total requested here, I preferred adding credits as I visit each course. It keeps the change from Prerequisites small and avoids collecting a second representation of the answer.
