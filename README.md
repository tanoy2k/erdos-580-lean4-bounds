# Erdős Problem #580 — Verified Lean 4 Partial Bounds (Loebl–Komlós–Sós)

Self-contained, kernel-verified Lean 4 (`v4.37.1` + Mathlib) formalization proving the exact Erdős Problem #580 (Loebl–Komlós–Sós conjecture) conclusion for all $n$ across multiple infinite tree families, with **0 `sorry`**, **0 `native_decide`**, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Honest Status
- **Status:** `PARTIAL` (the full unrestricted conjecture remains open for trees with large non-leaf count $c$).
- **What is proved in Lean 4 (for every $n$, where $c$ = number of non-leaf vertices of $T$ and $k = \lfloor n/2 \rfloor$):**
  1. `Erdos580.erdos_580_few_nonleaves` ([Certificate.lean](Erdos580/Certificate.lean)): holds whenever $6c \le k + 8$ (Mathlib only).
  2. `Erdos580R.erdos_580_slope` ([RootedPeeling.lean](Erdos580/RootedPeeling.lean)): holds whenever $25c \le 6k + 82$ (Mathlib only, independent of Erdős–Sós).
  3. `Erdos580B.erdos_580_three_eighths` ([AugmentedCore.lean](Erdos580/AugmentedCore.lean)): holds for all $m \ge 3$ whenever $8c \le 3k + 19$.
  4. `Erdos580A.erdos_580_two_leaves` ([AugmentedCore.lean](Erdos580/AugmentedCore.lean)): holds for all trees with $\le 2$ leaves per core vertex whenever $13c \le 6k + 18$.

## Attribution
- `Erdos580/AugmentedCore.lean` includes an in-file Lean 4.37.1 port of the Erdős–Sós tree-embedding bound (`Erdos548.tree_free_edge_bound`) adapted under Apache-2.0 from `https://github.com/tadamcz/erdos548` (commit `4d1fc53`, Copyright 2026 Tom Adamczewski / Epoch AI).
- `Erdos580/Certificate.lean` and `Erdos580/RootedPeeling.lean` are 100% independent of `Erdos548`.

## Reproducible Build
```bash
lake build
```
