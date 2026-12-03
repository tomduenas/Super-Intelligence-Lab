# Mathematical Theory & Reusable Formalization Engines

Across the 36 formally verified Lean 4 proofs in **Super Intelligence Lab**, we developed a suite of reusable, kernel-checked mathematical engines that bridge classical number theory, combinatorics, and dynamical systems with fast, zero-`native_decide` verification in Lean 4 + Mathlib.

---

## 1. Primality Certification Engines (Trial Division, Proth, Pocklington, Lucas / Pratt)

- **Early-Exit Trial Division (`isPrime`, `trialDiv`)**: For numbers up to $2 \times 10^6$, we prove equivalence `isPrimeB n = true ↔ n.Prime` using `Nat.minFac_prime` and `Nat.minFac_sq_le_self`, certifying completeness of the small prime list up to $\sqrt{B}$ once by `decide`.
- **Proth's Theorem (`oeis-a088104.R1.H1`)**: Certifies 100-digit primes of the form $N = k \cdot 2^m + 1$ ($2^m > k$) using a single base $a$ with $a^{(N-1)/2} \equiv -1 \pmod N$, requiring zero factorization of $N - 1$.
- **Pocklington's Criterion (`oeis-a236358.R1.H1`)**: Certifies primes of the form $2 \cdot 3^m + 1$ up to $m = 65$ using the known prime-power factor $3^m > \sqrt{N}$.
- **Recursive Pratt Trees via `lucas_primality` (`oeis-a240545.R1.H1`, `oeis-a180481.R1.H1`)**: Certifies arbitrary primes up to $10^{12}$ (2,907 simultaneous Pratt certificates in `oeis-a180481.R1.H1`) using fuel-bounded binary modular exponentiation `modPowAux` proved equal to `(a : ZMod m) ^ e` by strong induction.

---

## 2. Stewart's Sufficiency Theorem for Practical Numbers (`oeis-a209315.R1.H1`)

A positive integer $m$ is **practical** (A005153) if every $k \le \sigma(m)$ is a sum of distinct divisors of $m$. We formalize Stewart's 1954 sufficiency theorem from first principles:
- Base case: $1$ is practical with $\sigma(1) = 1$.
- Prime-power extension: If $a$ is practical, $p$ is prime with $p \nmid a$, and $p \le \sigma(a) + 1$, then $a p^e$ is practical for all $e \ge 0$ and $\sigma(a p^e) = \sigma(a) \cdot \sum_{j=0}^e p^j$.
- Proof mechanism: Decomposes `(a * p^(e+1)).divisors` as the disjoint union `a.divisors ∪ (a * p^e).divisors.image (· * p)`, writes any $k \le \sigma(a) + p \cdot \sigma(a p^e)$ as $k = r + q \cdot p$ with $r \le \sigma(a)$ and $q \le \sigma(a p^e)$, and combines the inductive subsets.

---

## 3. Exact Prime-Table & Prefix-Sum Certification via `Nat.nth_count`

Used in `oeis-a309655.R1.H1`, `oeis-a085105.R1.H1`, `oeis-a182662.R1.H1`, `oeis-a180481.R1.H1`, and `oeis-a180493.R1.H1`:
- By Mathlib's `Nat.nth_count`, whenever $x$ is prime we have `Nat.nth Nat.Prime (Nat.count Nat.Prime x) = x`.
- Therefore, as $x$ advances by $1$, the pair `(Nat.count Nat.Prime x, S (Nat.count Nat.Prime x))` updates by `(c + 1, s + x)` if $x$ is prime and stays `(c, s)` otherwise.
- This allows certifying thousands of exact values of `Nat.nth Nat.Prime k` and prime prefix sums $S(k) = \sum_{i < k} p_i$ in independent blocks of 1,000, with sliding-window `pref.drop` slicing for fast kernel indexing.

---

## 4. Sparse Modular Polynomial Arithmetic for Ramanujan's $\tau(n)$ (`oeis-a181104.R1.H1`)

To prove Lehmer's conjecture $\tau(n) \ne 0$ for all $1 \le n \le 1000$:
- Reduces $\prod_{k=1}^{m} (1 - X^k)^{24} \in \mathbb{Z}[X]$ via `Int.castRingHom (ZMod 691)` modulo $X^{1000}$.
- Splits $\prod_{k=1}^{999} (1 - X^k)$ at $k = 500$: for $k \ge 500$, all cross terms $X^k X^j$ have degree $\ge 1000$, collapsing $\prod_{k=500}^{999} (1 - X^k) \equiv 1 - \sum_{k=500}^{999} X^k \pmod{X^{1000}}$.
- Certifies that $P = \prod_{k=1}^{999} (1 - X^k)$ equals the 51-term Euler pentagonal polynomial and $P^3$ equals the 45-term Jacobi triangular polynomial, then computes $P^{24} = P^3 \cdot (P^3)^7$ in 7 sparse multiplications and verifies every coefficient $0 < \tau(n) \bmod 691 < 691$.

---

## 5. Exact 2D Partition Bijection DP (`oeis-a240545.R1.H1`)

Computes `Fintype.card (Nat.Partition k)` up to $k = 89$ ($p(89) = 49{,}995{,}925$) by formalizing explicit `Equiv` bijections on $P(n, m) = \{\pi : \text{Nat.Partition } n \mid \forall x \in \pi.\text{parts}, x \le m\}$:
$$P(n+1, m+1) \simeq P(n+1, m) \oplus P(n-m, m+1) \quad (m \le n)$$
and implementing a zero-allocation reverse-accumulating row stepper `stepRowRev` proved exact by induction.

---

## 6. Exact 41,406-Bit Bitmask Convolution (`oeis-a267826.R1.H1`)

Encodes the entire set of integers $n \le 41{,}405$ representable as $w^3 + 2x^3 + 3y^3 + 4z^3$ in a single 41,406-bit `Nat` via 4 shift-OR layers (109 total shifts). Proving `m4.testBit n = true ↔ Rep n` alongside `m4 ||| missingMask = mask41406` and `m4 &&& missingMask = 0` certifies all 41,284 positive representations and all 122 non-representations simultaneously in 158 lines.

---

## 7. Strong-Induction Orbit Descent & Running-Maximum Recurrence Scanners

- **Strong-Induction Descent (`oeis-a332018.R1.H1`)**: Proves eventual periodicity for $1 \le n \le 10{,}000$ by proving every multiple of $2$ or $3$ drops in 1 step analytically, and every coprime-to-6 start drops strictly below $n$ in $\le 24$ steps.
- **Running-Maximum Scanners (`oeis-a167495.R1.H1`, `oeis-a179481.R1.H1`, `oeis-a186255.R1.H1`)**: Certifies record-value conjectures in a single linear pass by maintaining a witness index `mxIdx < n` achieving the running maximum, refuting every non-record automatically.
