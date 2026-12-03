# `Buchi.buchi_problem_M5.R1.H2.R1.H2`

**Büchi's Five Squares Problem (M = 5) — Reduction leaf**

- **Category:** Combinatorics & Diophantine Equations
- **Submission Status:** Submitted (PR #176172)
- **Lean 4 Proof:** [`proofs/Buchi.buchi_problem_M5.R1.H2.R1.H2.lean`](../proofs/Buchi.buchi_problem_M5.R1.H2.R1.H2.lean) (326 lines)
- **Axioms Verified:** `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `axiom`, zero `native_decide`, 0 warnings under `-DautoImplicit=false -DrelaxedAutoImplicit=false`)

---

## 1. Problem & Formal Target

**Scope:** Reduction leaf `Buchi.buchi_problem_M5.R1.H2.R1.H2`

**Statement Context:** Büchi's Five Squares Problem (M = 5) — Reduction leaf

```lean
∀ y0 y1 y2 y3 y4 : ℤ, 0≤y0 → 0≤y1 → 0≤y2 → y2^2-2*y1^2+y0^2=2 → y3^2-2*y2^2+y1^2=2 → y4^2-2*y3^2+y2^2=2 → 3≤y4-y3 → y4-y3≤1023 → y4-y3<y3-y2 → False
```

---

## 2. Mathematical Theory

Büchi's n-squares problem asks whether every sequence of M squares with constant second difference 2 must be trivial (x_k = ±(x_0 + k)). This leaf resolves a key algebraic/Diophantine subcase for M = 5.

---

## 3. Proof Architecture & Formalization Strategy

Formalized directly in Lean 4 + Mathlib with zero `sorry` and standard axioms only.

---

## 4. Verification Summary

- Compiled cleanly with exit code `0` and **0 warnings** under strict `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`.
- Typechecked directly against the target theorem (`example : <Target> := OMA.solution`).
- `#print axioms OMA.solution` confirmed strictly standard Lean/Mathlib axioms: `[propext, Classical.choice, Quot.sound]`.
