# A guide to the proof

The [English paper](paper/Sleep-Is-All-You-Need.pdf) and the [parallel edition](paper/Sleep-Is-All-You-Need.zh-en.pdf) have the same page numbers. All names below are in the namespace `Sleep`.

[Sleep.lean](Sleep.lean) collects the competitive ratio, joint lower bounds and visit criteria in `sleep_is_all_you_need`. For the simultaneous upper bounds and a comparison with an actual minimizing start date, see `optimal_clock` in [Scope](Sleep/Scope.lean). The fixed-date and social results have their own statements.

| Page | Result | Module | Declarations |
| --- | --- | --- | --- |
| 1 | Opening ledger | [Society](Sleep/Society.lean) | `year` |
| 2–3 | Admissible paths and stopping | [Clock](Sleep/Clock.lean) | `positive`, `minimum`, `spec`, `first_ring`, `online`, `launch_good` |
| 3 | Theorem 1, Corollary 1 | [Clock](Sleep/Clock.lean) | `great_sleep`, `upper`, `one_launch`, `additive` |
| 3 | Clocks defined on admissible paths | [Scope](Sleep/Scope.lean) | `one_launch_on`, `optimal_clock` |
| 4 | Theorem 2, Corollary 2 | [Fixed](Sleep/Fixed.lean) | `uninterrupted`, `one_unit`, `best_date`, `square_band` |
| 4 | Table 1, including both optimal dates at 43 | [Fixed](Sleep/Fixed.lean), [Examples](Sleep/Examples.lean) | `calendar`, `table_one`, `table_one_dates` |
| 5 | Theorem 3 | [News](Sleep/News.lean) | `forward`, `terminal_online`, `convert_bound`, `legal_visits`, `growth`, `necessary`, `sufficient`, `newsletter` |
| 6 | Theorem 4 | [Budget](Sleep/Budget.lean) | `later`, `policy_legal`, `budget` |
| 5–6 | Finite plans and minimum visit count | [Scope](Sleep/Scope.lean) | `finite_plan`, `finite_newsletter`, `finite_budget`, `least_visits` |
| 7 | Table 2 and Figure 1 | [Examples](Sleep/Examples.lean) | `certify`, `forty_two`, `table_two`, `table_two_horizons` |
| 8 | Table 3, Corollary 3 and withdrawal of an offer | [Examples](Sleep/Examples.lean), [Clock](Sleep/Clock.lean) | `archive_bill`, `archive_calendar`, `succession`, `retention`, `loss_without_retention` |
| 9 | Theorem 5, Corollaries 4 and 5 | [Society](Sleep/Society.lean) | `first_to_rise`, `arrangements`, `vote`, `approves_iff`, `funding` |

## What the inequalities mean

* **Costs.** A path is a function from natural numbers to natural numbers. `Good n c` fixes the first quote at n and requires nonincreasing quotes. A start at time t costs t + c(t). The opening ledger is checked for natural-number costs. Its extension to real-valued units in the introduction is ordinary algebra.
* **The prophet.** For a target p/q with q positive, the upper bound compares q times the algorithm’s bill with p times the bill at every date. For a lower bound, one comparison date suffices. The theorem `optimal_clock` explicitly selects a minimizing date for both directions. The excess bound is written with addition to avoid truncated subtraction.
* **What the clock can know.** The lower bound uses a constant price or one fall to zero. It applies to deterministic clocks, including competitors required to be online only on admissible paths. It makes no prediction about when a particular model will appear.
* **A finite budget.** `LegalThrough n b` constrains only admissible histories and bookings before the last visit. `Legal` constrains every input at every index. To extend a finite plan, start at n, keep the lowest quote so far, and repeat the final appointment after b. This leaves every admissible path and its final bill unchanged. The theorem `finite_plan` proves both directions.
* **Minimum visits.** For n = 1 the minimum is zero. Otherwise `minVisits` computes 1 + ⌊log₂(n − 1)⌋. Theorem `least_visits` proves that a budget works exactly when it is at least this large.
* **Fixed dates and subscriptions.** `uninterrupted` gives the two inequalities representing the maximum in equation (3). In equation (8), `horizon` uses floor division and `leftH` subtracts one before division. The latter bounds all strictly smaller ratios. A horizon bounds a date and need not itself be an appointment.
* **The social problem.** A schedule records one named earliest starter and the other people’s offsets in label order. Ties can have multiple encodings. Optimal schedules have a unique first starter. `approves_iff` compares an individual’s bill across the optimal schedules. `funding` clears denominators by multiplying both sides by the population size.

## How to check the claims

Run `make all` at the repository root. [Audit.lean](Audit.lean) reads compiled declarations, checks their transitive axiom dependencies and verifies that the library imports every module under `Sleep/`. Its list includes the named theorems in the table and the umbrella theorem. Its checks also cover private and generated declarations. The optional `make fresh` replays the project and its imports from an empty environment using the same Lean kernel.

The [finite checks](scripts/check.py) enumerate every nonincreasing integral prefix through date n for 1 ≤ n ≤ 8. The decision maker may stop now or book any later appointment through n − 1. Each booking reveals the full intervening history. The solver minimizes over actions and maximizes over possible continuations, without using the proposed schedule. It compares the resulting 36 values with exact rational bounds and checks the actual policies on all 17,576 paths.

For each budget from 0 to n − 1, the test also compares equation (8) with the game for all 1 ≤ q ≤ n and q ≤ p ≤ nq. This gives 4,488 cases, including repeated representations of the same rational. The finite games provide a regression check. Lean proves the stated results for arbitrary positive n.

The [guarantee calculator](scripts/guarantee.py) uses (8) directly. It inspects each possible denominator through n and binary-searches the least feasible numerator, returning an exact `Fraction` for any positive n and budget b. The finite checks cross-check it against the independent games for n ≤ 8 and the n = 365 table in the READMEs.
