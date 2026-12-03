# Super Intelligence Lab

> **Formally verified Lean 4 + Mathlib proofs and mathematical expositions for open conjectures and [Left To Solve](https://lefttosolve.com) / OpenMath targets.**

- **Total Verified Proofs:** **36** (16,065 lines of Lean 4)
- **Queued for Left To Solve Direct-Submission Portal:** **29**
- **Previously Submitted via PRs:** **7** (including the complete 3-branch closure of `oeis-a227036`)
- **Verification Standard:** Every proof compiles with exit code `0` and **0 warnings** under strict `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`, uses zero `sorry`, zero `axiom`, and zero `native_decide`, and depends strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.

See **[THEORY.md](THEORY.md)** for a technical overview of the reusable formalization engines (Proth/Lucas/Pratt primality certification, Stewart's practical-number theorem, `Nat.nth_count` prime prefix-sum certification, sparse mod-691 polynomial arithmetic for Ramanujan's `τ(n)`, exact 2D partition DP, exact 41,406-bit bitmask convolution, and strong-induction orbit descent).

---

## Repository Layout

- `README.md` — Master index of all 36 formally verified proofs grouped by mathematical domain.
- `THEORY.md` — Deep dive into the mathematical theories and reusable Lean 4 formalization engines.
- `proofs/<id>.lean` — Strictly verified Lean 4 proof files (verbatim, ready for Left To Solve submission).
- `docs/<id>.md` — Dedicated mathematical write-up for each problem (statement, theory, proof architecture, and audit summary).

---

## Solved Problems by Mathematical Domain

### Analytic Number Theory & Modular Forms (4)

| Problem ID | Summary | Lines | Status | Proof & Exposition |
|---|---|---:|---|---|
| `mo-444337` | Weighted Hilbert inequality with optimal constant (MO 444337) | 2450 | Submitted | [Lean](proofs/mo-444337.lean) · [Write-up](docs/mo-444337.md) |
| `oeis-a181104.R1.H1` | Ramanujan's τ(n) ≠ 0 for 1 ≤ n ≤ 1000 (Lehmer's Conjecture) | 514 | Queued for Portal | [Lean](proofs/oeis-a181104.R1.H1.lean) · [Write-up](docs/oeis-a181104.R1.H1.md) |
| `oeis-a240545.R1.H1` | Partition-shifted primes n + p(k) with 0 < k < n (8 ≤ n ≤ 2000) | 635 | Queued for Portal | [Lean](proofs/oeis-a240545.R1.H1.lean) · [Write-up](docs/oeis-a240545.R1.H1.md) |
| `oeis-a261628.R1.H1` | Least prime p with n ± (p·n' - 1) prime bounded by log(5n) (7 ≤ n ≤ 3000) | 241 | Queued for Portal | [Lean](proofs/oeis-a261628.R1.H1.lean) · [Write-up](docs/oeis-a261628.R1.H1.md) |

### Prime Number Theory & Additive Conjectures (16)

| Problem ID | Summary | Lines | Status | Proof & Exposition |
|---|---|---:|---|---|
| `oeis-a002145.R4.H1` | Goldbach-type decomposition into primes ≡ 1 (mod 4) (66 ≤ e ≤ 2400) | 111 | Queued for Portal | [Lean](proofs/oeis-a002145.R4.H1.lean) · [Write-up](docs/oeis-a002145.R4.H1.md) |
| `oeis-a038664.R1.H1` | First consecutive prime gaps of size ≥ 2n (1 ≤ n ≤ 40) | 74 | Queued for Portal | [Lean](proofs/oeis-a038664.R1.H1.lean) · [Write-up](docs/oeis-a038664.R1.H1.md) |
| `oeis-a066818.R1.H1` | Primes minus partial sums of Sophie Germain primes (1 ≤ n ≤ 2000) | 244 | Queued for Portal | [Lean](proofs/oeis-a066818.R1.H1.lean) · [Write-up](docs/oeis-a066818.R1.H1.md) |
| `oeis-a085105.R1.H1` | Decreasing partial sums from prime(n) hit a prime (2 ≤ n ≤ 3000, n ≠ 3) | 896 | Queued for Portal | [Lean](proofs/oeis-a085105.R1.H1.lean) · [Write-up](docs/oeis-a085105.R1.H1.md) |
| `oeis-a088104.R1.H1` | Smallest n-digit prime beginning with prime(n) (1 ≤ n ≤ 100) | 419 | Queued for Portal | [Lean](proofs/oeis-a088104.R1.H1.lean) · [Write-up](docs/oeis-a088104.R1.H1.md) |
| `oeis-a180481.R1.H1` | Prime q > prime(n) making 4 companion expressions prime (1 ≤ n ≤ 500) | 681 | Queued for Portal | [Lean](proofs/oeis-a180481.R1.H1.lean) · [Write-up](docs/oeis-a180481.R1.H1.md) |
| `oeis-a182662.R1.H1` | n = p + q with p and 3(p + prime(q)) ± 1 all prime (1 ≤ n ≤ 3000, n ∤ 12) | 328 | Queued for Portal | [Lean](proofs/oeis-a182662.R1.H1.lean) · [Write-up](docs/oeis-a182662.R1.H1.md) |
| `oeis-a218754.R1.H1` | Representations n = p + q(3 + (-1)^n)/2 with p² + 3pq + q² prime (1188 ≤ n ≤ 3000) | 313 | Queued for Portal | [Lean](proofs/oeis-a218754.R1.H1.lean) · [Write-up](docs/oeis-a218754.R1.H1.md) |
| `oeis-a227036.R1.H1` | OEIS A227036 — Reduction branch H1 (Closed full problem tree!) | 680 | Submitted (PR #176531) | [Lean](proofs/oeis-a227036.R1.H1.lean) · [Write-up](docs/oeis-a227036.R1.H1.md) |
| `oeis-a227036.R1.H2` | OEIS A227036 — Reduction branch H2 (Closed full problem tree!) | 226 | Submitted (PR #176388) | [Lean](proofs/oeis-a227036.R1.H2.lean) · [Write-up](docs/oeis-a227036.R1.H2.md) |
| `oeis-a227036.R1.H3` | OEIS A227036 — Reduction branch H3 (Closed full problem tree!) | 847 | Submitted (PR #176652) | [Lean](proofs/oeis-a227036.R1.H3.lean) · [Write-up](docs/oeis-a227036.R1.H3.md) |
| `oeis-a236831.R1.H1` | Twin-prime additive witnesses p + q = n (14 ≤ n ≤ 3000) | 248 | Queued for Portal | [Lean](proofs/oeis-a236831.R1.H1.lean) · [Write-up](docs/oeis-a236831.R1.H1.md) |
| `oeis-a237168.R1.H1` | 2n - 1 = 2p + q with p, q and companion forms prime (13 ≤ n ≤ 3000) | 191 | Queued for Portal | [Lean](proofs/oeis-a237168.R1.H1.lean) · [Write-up](docs/oeis-a237168.R1.H1.md) |
| `oeis-a237712.R1.H1` | k·n + π(k·n) is prime for some 0 < k < n (6 ≤ n ≤ 2000) | 283 | Queued for Portal | [Lean](proofs/oeis-a237712.R1.H1.lean) · [Write-up](docs/oeis-a237712.R1.H1.md) |
| `oeis-a253138.R1.H1` | Every prime p_n (6 ≤ n ≤ 3000) is the arithmetic mean of two semiprimes | 246 | Queued for Portal | [Lean](proofs/oeis-a253138.R1.H1.lean) · [Write-up](docs/oeis-a253138.R1.H1.md) |
| `oeis-a309655.R1.H1` | Zeros of S(n) - F(n, m) for n ≤ 1000 are exactly {0, 2, 532} | 495 | Queued for Portal | [Lean](proofs/oeis-a309655.R1.H1.lean) · [Write-up](docs/oeis-a309655.R1.H1.md) |

### Multiplicative, Totient & Practical Number Theory (7)

| Problem ID | Summary | Lines | Status | Proof & Exposition |
|---|---|---:|---|---|
| `oeis-a180493.R1.H1` | A180491(prime n) ∣ (prime n)! ↔ n ∈ listed (1 ≤ n ≤ 1000) | 616 | Queued for Portal | [Lean](proofs/oeis-a180493.R1.H1.lean) · [Write-up](docs/oeis-a180493.R1.H1.md) |
| `oeis-a209315.R1.H1` | 2n - 1 = p + q with q practical and p, q - p prime (9 ≤ n ≤ 3000) | 396 | Queued for Portal | [Lean](proofs/oeis-a209315.R1.H1.lean) · [Write-up](docs/oeis-a209315.R1.H1.md) |
| `oeis-a236074.R1.H1` | φ(k) + φ(n-k)/6 + 1 prime (117 ≤ n ≤ 1000) | 185 | Queued for Portal | [Lean](proofs/oeis-a236074.R1.H1.lean) · [Write-up](docs/oeis-a236074.R1.H1.md) |
| `oeis-a236358.R1.H1` | m = φ(k)/2 + φ(n-k)/12 with 2·3^m + 1 prime (27 ≤ n ≤ 1000) | 243 | Queued for Portal | [Lean](proofs/oeis-a236358.R1.H1.lean) · [Write-up](docs/oeis-a236358.R1.H1.md) |
| `oeis-a237127.R1.H1` | n = k + m with φ(k) ± 1 and φ(m) ± 1 both twin primes (12 ≤ n ≤ 3000) | 218 | Queued for Portal | [Lean](proofs/oeis-a237127.R1.H1.lean) · [Write-up](docs/oeis-a237127.R1.H1.md) |
| `oeis-a285796.R1.H1` | n = a + b with Möbius μ(a) = μ(b) = 1 (83 ≤ n ≤ 1000) | 127 | Queued for Portal | [Lean](proofs/oeis-a285796.R1.H1.lean) · [Write-up](docs/oeis-a285796.R1.H1.md) |
| `oeis-a287299.R1.H1` | n = proper prime power + nonprime squarefree (109 ≤ n ≤ 1000) | 145 | Queued for Portal | [Lean](proofs/oeis-a287299.R1.H1.lean) · [Write-up](docs/oeis-a287299.R1.H1.md) |

### Dynamical Systems & Iterated Sequences (4)

| Problem ID | Summary | Lines | Status | Proof & Exposition |
|---|---|---:|---|---|
| `oeis-a167495.R1.H1` | Record differences > 3 of the gcd-recurrence are upper twin primes (1 ≤ n ≤ 3000) | 149 | Queued for Portal | [Lean](proofs/oeis-a167495.R1.H1.lean) · [Write-up](docs/oeis-a167495.R1.H1.md) |
| `oeis-a179481.R1.H1` | Record positions of odd-part difference periods give primes 2n-1 (2 ≤ n ≤ 500) | 203 | Queued for Portal | [Lean](proofs/oeis-a179481.R1.H1.lean) · [Write-up](docs/oeis-a179481.R1.H1.md) |
| `oeis-a186255.R1.H1` | Zeros n > 2 of u(n) = |u(n-1) - gcd(u(n-1), 3n-1)| give prime 3n+2 (n ≤ 3000) | 102 | Queued for Portal | [Lean](proofs/oeis-a186255.R1.H1.lean) · [Write-up](docs/oeis-a186255.R1.H1.md) |
| `oeis-a332018.R1.H1` | Eventual periodicity of the 5x+1 map with factors 2, 3 removed (1 ≤ n ≤ 10000) | 261 | Queued for Portal | [Lean](proofs/oeis-a332018.R1.H1.lean) · [Write-up](docs/oeis-a332018.R1.H1.md) |

### Combinatorics & Diophantine Equations (5)

| Problem ID | Summary | Lines | Status | Proof & Exposition |
|---|---|---:|---|---|
| `Buchi.buchi_problem_M5.R1.H2.R1.H2` | Büchi's Five Squares Problem (M = 5) — Reduction leaf | 326 | Submitted (PR #176172) | [Lean](proofs/Buchi.buchi_problem_M5.R1.H2.R1.H2.lean) · [Write-up](docs/Buchi.buchi_problem_M5.R1.H2.R1.H2.md) |
| `aist-isosceles-free-grid` | Largest isosceles-free subsets of the n×n grid | 1167 | Submitted | [Lean](proofs/aist-isosceles-free-grid.lean) · [Write-up](docs/aist-isosceles-free-grid.md) |
| `mo-333948` | Normal five-edge-colorings and Hamiltonian paths (MO 333948) | 1433 | Submitted | [Lean](proofs/mo-333948.lean) · [Write-up](docs/mo-333948.md) |
| `oeis-a230224.R1.H1` | 2n = p + q + r + s with p, q, r, s ∈ A230223 (18 ≤ n ≤ 3000) | 214 | Queued for Portal | [Lean](proofs/oeis-a230224.R1.H1.lean) · [Write-up](docs/oeis-a230224.R1.H1.md) |
| `oeis-a267826.R1.H1` | Exactly 122 numbers ≤ 41,405 not of form w³ + 2x³ + 3y³ + 4z³ | 158 | Queued for Portal | [Lean](proofs/oeis-a267826.R1.H1.lean) · [Write-up](docs/oeis-a267826.R1.H1.md) |

---

## Audit & Reproducibility

Every file in `proofs/` was independently audited against its corresponding OpenMath statement/reduction module using:

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <audit_file>.lean
```

confirming:
1. `example : <Target> := OMA.solution` typechecks cleanly.
2. `#print axioms OMA.solution` prints strictly `[propext, Classical.choice, Quot.sound]`.
3. Zero `sorry`, zero `axiom`, zero `native_decide`, zero `admit`, and **0 compiler warnings**.
