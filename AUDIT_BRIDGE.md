# Audit Bridge — Erdős Problem #580 (Lean 4 Partial Bounds)

## 1. End-to-End Verification Chain
All credited results are 100% kernel-verified Lean 4 theorems over Mathlib (`0 sorry`, `0 native_decide`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`). No Python or numerical certificate is load-bearing.

| Module | Headline Theorem | Extra Hypothesis on Tree $T$ ($k = \lfloor n/2 \rfloor$, $c$ = non-leaves) | Depends on `Erdos548` port? |
|---|---|---|---|
| `Erdos580/Certificate.lean` | `Erdos580.erdos_580_few_nonleaves` | $6c \le k + 8$ | No |
| `Erdos580/RootedPeeling.lean` | `Erdos580R.erdos_580_slope` | $25c \le 6k + 82$ | No |
| `Erdos580/AugmentedCore.lean` | `Erdos580B.erdos_580_three_eighths` | $m \ge 3$, $8c \le 3k + 19$ | Yes (proved in-file, Apache-2.0) |
| `Erdos580/AugmentedCore.lean` | `Erdos580A.erdos_580_two_leaves` | $\le 2$ leaves per core vertex, $13c \le 6k + 18$ | Yes (proved in-file, Apache-2.0) |

## 2. External Theorems Ledger
Zero unformalized external theorems used — every step is checked inside the Lean 4 kernel over Mathlib (the Erdős–Sós lemma in `AugmentedCore.lean` is proved in full inside the Lean file with Apache-2.0 attribution to `tadamcz/erdos548`, commit `4d1fc53`).
