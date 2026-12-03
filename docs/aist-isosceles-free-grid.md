# `aist-isosceles-free-grid`

**Largest isosceles-free subsets of the n×n grid**

- **Category:** Combinatorics & Diophantine Equations
- **Submission Status:** Submitted
- **Lean 4 Proof:** [`proofs/aist-isosceles-free-grid.lean`](../proofs/aist-isosceles-free-grid.lean) (1167 lines)
- **Axioms Verified:** `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `axiom`, zero `native_decide`, 0 warnings under `-DautoImplicit=false -DrelaxedAutoImplicit=false`)

---

## 1. Problem & Formal Target

**Scope:** Full formal proof for `aist-isosceles-free-grid`

**Statement Context:** Largest isosceles-free subsets of the n×n grid: is C(n) ≥ c·n?

```lean
∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ (C n : ℝ)
```

---

## 2. Mathematical Theory

Investigates the maximum size C(n) of a subset of the n × n integer grid containing no three points forming an isosceles triangle.

---

## 3. Proof Architecture & Formalization Strategy

1,167-line self-contained Lean 4 + Mathlib formalization with zero `sorry` and standard axioms only.

---

## 4. Verification Summary

- Compiled cleanly with exit code `0` and **0 warnings** under strict `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`.
- Typechecked directly against the target theorem (`example : <Target> := OMA.solution`).
- `#print axioms OMA.solution` confirmed strictly standard Lean/Mathlib axioms: `[propext, Classical.choice, Quot.sound]`.
