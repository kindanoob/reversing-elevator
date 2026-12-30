# The reversing elevator

[![DOI](https://zenodo.org/badge/github/1515819137.svg)](https://doi.org/10.5281/zenodo.25733020)

On every floor of a building one person is waiting. The person on floor 1 wants to go to the top floor, the person on floor 2 to the floor below it, and so on: from floor *i* to floor *n* + 1 − *i*. The elevator has *c* places and starts on floor 1. Nobody gets out before reaching their own floor. How many floors must the elevator travel?

This repository gives the exact answer for every number of floors and every capacity, with a proof.

**Theorem.** For *n* ≥ 2 write ⌊*n*/2⌋ = *Qc* + *r* with 1 ≤ *r* ≤ *c*. The smallest number of floors travelled is

    2(Q + 1)(n − 1 − Qc)                                 if Q = 0
    2(Q + 1)(n − 1 − Qc) + (Q − 1)c + min(c, 2r)         if Q ≥ 1

**Example.** With 14 floors and 5 places the answer is 36:

| Ride | People picked up on the way |
|---|---|
| floor 1 to 9 | from 1, 2, 3, 6, 7 |
| floor 9 to 4 | from 9, 8 |
| floor 4 to 14 | from 4, 5 |
| floor 14 to 1 | from 14, 13, 12, 11, 10 |

The elevator turns around twice with people inside. Simply bringing the five outermost people up, five down, and then the rest would take 37.

## Where the question comes from

Do Zerg entered the numbers for the capacities 1 to 4 into the OEIS in 2009: [A162761](https://oeis.org/A162761), [A162762](https://oeis.org/A162762), [A162763](https://oeis.org/A162763), [A162764](https://oeis.org/A162764). In 2019 M. F. Hasler proved the formula for capacity 1. For the capacities 2, 3 and 4 the same entries contain Hasler's proof that a(*n*) ≤ 2*n* − 2 + *c* + a(*n* − 2*c*) for *n* > 2*c* + 1 and the conjecture that equality holds: for all *n* ≥ 6 when *c* = 2, and for all *n* > 2*c* + 3 when *c* = 3 or 4.

- The conjecture is true for the capacities 2, 3 and 4.
- A162763 also conjectures its formula for other capacities. That is not true. For every capacity from 5 on, the recursion fails at *n* = 2*c* + 4. The example above is the smallest case with *n* > 2*c* + 3.

Others contributed to these entries before. Colin Barker conjectured the formula for capacity 1 (2012) and a generating function for capacity 2 (2014). Jon E. Schoenfield pointed out in 2013 that the numbers need the rule that nobody gets out early, and gave a schedule for the version without this rule. Its length is 2(*Q* + 1)(*n* − 1 − *Qc*), the first part of the formula above. Hasler's example for 8 floors and 3 places already turns around with people inside.

If every person may have any destination, finding the shortest trip is much harder: for capacities from 2 on the problem is NP-complete, even on a line (D. J. Guan, [*Routing a vehicle of capacity greater than one*](https://doi.org/10.1016/S0166-218X(97)00074-7), 1998, as cited by [M. Olsen](https://arxiv.org/abs/1610.09132)).

**[Read the proof: PROOF.md](PROOF.md)**

## What has been checked, and what has not

- **The theorem, the conjecture for capacities 2, 3 and 4, and its failure for every capacity from 5 on are proved in Lean 4**, a program that checks proofs. The Lean proof uses only Lean's three standard axioms and no other library. What a person still has to check is that the statement says what we mean. It is in `lean/Elevator.lean`, with all definitions in `lean/Elevator/Defs.lean`, which is short.
- `check.py` compares the formula with the numbers in the OEIS, follows the schedules floor by floor, and tries everything for up to 10 floors and 5 places. (People always leave as soon as they reach their floor. Leaving later never helps.) `programs/search.cpp` tried everything for up to 14 floors and 6 places, and for some cases with 15 and 16 floors. All results agree.
- **No mathematician has reviewed this work yet.**
- Searches on 28 December 2026 found no earlier proof. If you know one, please open an issue and I will correct this page.

## How AI was used

This work was developed under my direction with extensive assistance from Claude (Anthropic) and OpenAI Codex.

- **OpenAI Codex:** choosing the question, finding the formula for all capacities from computed values, and finding schedules that reach it.
- **Claude:** finding the proof that fewer floors are impossible, drafting the written proof, the Lean code, the Python and C++ programs, and drafting the texts.
- **Me:** I set the goal of finding open questions with exact answers, had Codex search for them, and had Claude check what Codex found and look for a proof.

A separate Claude session checked version 1.0.0 and found mistakes in the texts and in `check.py`, but none in the theorem or its proof. Claude corrected them in version 1.0.1.

I read the formal problem statement and the proof, ran `check.py` and looked through the code. I did not verify every step of the proof myself. I take full responsibility for this repository. The theorem is checked mechanically: `lake build` checks the Lean proof for every number of floors from 2 on and every capacity from 1 on, and `check.py` tests the formula and the schedules on small cases. These programs do not check the wording of the texts or whether the result is new.

## Check it yourself

With Python 3.8 or newer:

```
python check.py
python check.py 14 5
```

The first command takes a few seconds and ends with `ALL CHECKS PASSED`. The second prints a best schedule for 14 floors and 5 places.

With [Lean](https://lean-lang.org/), in the folder `lean`:

```
lake build
```

This takes less than a minute. At the end it lists the axioms used: `propext`, `Classical.choice` and `Quot.sound`.

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The proof in words |
| `check.py` | Tests, and printing of schedules |
| `lean/` | The proof in Lean 4 |
| `programs/search.cpp` | The faster search. To compile and run it: `g++ -O2 -o search programs/search.cpp`, then `./search 14 5` |
| `LICENSE` | Apache 2.0 |

Author: Evgenii Pavlov
