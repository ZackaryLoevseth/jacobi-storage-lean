module

public import Mathlib

/-!
# When storing the matrix breaks a Jacobi iteration

Theorems 1 and 2 of the paper <https://hexagonmath.org/2612.08275>, numbered as in version 1, and
all definitions that they need.  `Solution.lean` proves them with the library `Jacobi`.

**The question.**  Let `A` be a real symmetric positive definite `4 × 4` matrix with unit
diagonal.  Its Jacobi iteration matrix is `1 - A`, and the iteration converges from every start
exactly when all eigenvalues of `1 - A` lie strictly between `-1` and `1`.  Now every entry of `A`
is rounded once to `p` significant bits.  It can happen that the iteration converges for `A` and
diverges for the rounded matrix.  Call such an `A` a crossing.  How small can its condition number
be?

**The answer.**  Slightly below `3`.  The infimum differs from `3` by a constant times `2 ^ (-p)`,
up to smaller terms, and the constant depends on whether `p` is even or odd.

**About the definitions.**  Rounding is to nearest, ties to even, for real numbers and without a
limit on the exponent, so there is no overflow or underflow.  The iteration itself is exact.  The
condition number is the largest over the smallest eigenvalue, which for symmetric positive definite
matrices is the condition number in the 2-norm.  `kappaInf` is an infimum of real numbers, which in
Mathlib is `0` for the empty set.  The values in the theorems are positive, so they also say that
crossings exist.
-/

@[expose] public section

open Matrix

namespace JacobiStorage

/-! ## Definitions -/

/-- The nearest integer, ties to even. -/
noncomputable def roundEven (t : ℝ) : ℤ :=
  if Int.fract t < 1 / 2 then ⌊t⌋
  else if 1 / 2 < Int.fract t then ⌊t⌋ + 1
  else if Even ⌊t⌋ then ⌊t⌋ else ⌊t⌋ + 1

/-- The nearest number with `p` significant binary digits, ties to even.  The exponent is unbounded.
The spacing of these numbers next to `x` is `2 ^ (e + 1 - p)`, where `2 ^ e ≤ |x| < 2 ^ (e + 1)`. -/
noncomputable def roundSig (p : ℕ) (x : ℝ) : ℝ :=
  (roundEven (x / (2 : ℝ) ^ (Int.log 2 |x| + 1 - (p : ℤ))) : ℝ) *
    (2 : ℝ) ^ (Int.log 2 |x| + 1 - (p : ℤ))

/-- The matrix after storage: every entry is rounded once. -/
noncomputable def store (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A.map (roundSig p)

/-- `A` is symmetric positive definite with unit diagonal, its Jacobi iteration matrix `1 - A` has
spectral radius below one, and after storage the spectral radius is above one. -/
structure Crossing (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  posDef : A.PosDef
  diag : ∀ i, A i i = 1
  conv : ∀ μ ∈ spectrum ℝ (1 - A), |μ| < 1
  div : ∃ μ ∈ spectrum ℝ (1 - store p A), 1 < |μ|

/-- The condition number in the 2-norm of a symmetric positive definite matrix:
largest over smallest eigenvalue. -/
noncomputable def cond (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  sSup (spectrum ℝ A) / sInf (spectrum ℝ A)

/-- The infimum of the condition number over all crossings, `κ_p` in the paper. -/
noncomputable def kappaInf (p : ℕ) : ℝ := sInf (cond '' {A | Crossing p A})

/-- All entries are numbers with at most `q` significant bits: rounding to `q` bits doesn't
change them. -/
def HasBits (q : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop := ∀ i j, roundSig q (A i j) = A i j

/-- The number `g / D` of the paper, where `D = 2 ^ (p + 1)`, `g = h + 2 ^ (p - q)` and, for even
`p`, `h = (2 * D - 1) / 6`.  For even `p` the tie `h / D` is rounded down, and `g / D` is the next
number with `q` bits. -/
noncomputable def gridEntry (p q : ℕ) : ℝ :=
  ((2 * 2 ^ (p + 1) - 1) / 6 + 2 ^ p / 2 ^ q) / 2 ^ (p + 1)

/-! ## Main results -/

/-- **Theorem 1.**  Let `p ≥ 4` be even.  Then `κ_p = 3 - 6 / (2 ^ (p + 3) + 1)`, and no crossing
attains this value. -/
theorem theorem_1 {p : ℕ} (hp : Even p) (h4 : 4 ≤ p) :
    kappaInf p = 3 - 6 / (2 ^ (p + 3) + 1) ∧
      ∀ A, Crossing p A → 3 - 6 / (2 ^ (p + 3) + 1) < cond A := by sorry

/-- **Theorem 1 for inputs with at most `q` significant bits**, `q ≥ p + 3`.  With `a = g / D` the
condition number of such a crossing has the minimum `(1 + 3 * a) / (1 - a) = (D + 3 * g) / (D - g)`.
It is attained exactly at the matrices with unit diagonal and all off-diagonal entries equal to `a`,
and at their conjugates by diagonal sign matrices. -/
theorem theorem_1_bits {p q : ℕ} (hp : Even p) (h4 : 4 ≤ p) (hq : p + 3 ≤ q) :
    IsLeast (cond '' {A | Crossing p A ∧ HasBits q A})
        ((1 + 3 * gridEntry p q) / (1 - gridEntry p q)) ∧
      ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
        (Crossing p A ∧ HasBits q A ∧
            cond A = (1 + 3 * gridEntry p q) / (1 - gridEntry p q)) ↔
          (∀ i, A i i = 1) ∧ ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
            ∀ i j, i ≠ j → A i j = e i * e j * gridEntry p q := by sorry

/-- **Theorem 2.**  Let `p ≥ 5` be odd, `D = 2 ^ (p + 1)` and `C = 3 - 3 / √2`.  Then
`3 - C / (D - 3 / 4) ≤ κ_p ≤ 3 - C / D + 5 / D ^ 2`. -/
theorem theorem_2 {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) :
    3 - (3 - 3 / √2) / (2 ^ (p + 1) - 3 / 4) ≤ kappaInf p ∧
      kappaInf p ≤ 3 - (3 - 3 / √2) / 2 ^ (p + 1) + 5 / (2 ^ (p + 1)) ^ 2 := by sorry

/-- **Theorem 2, the rounded pattern.**  Let `p ≥ 5` be odd, `D = 2 ^ (p + 1)` and
`H = (D + 2) / 3`, which is an integer.  Every crossing with condition number below
`3 - 3 / (4 * D - 1)` has, up to a permutation `i, j, k, l` of the indices and a diagonal
sign conjugation, the rounded off-diagonal entries `H, H, H - 1, H, H - 1, H - 2` over `D` in
the order `ij, ik, il, jk, jl, kl`. -/
theorem theorem_2_pattern {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Crossing p A) (hc : cond A < 3 - 3 / (4 * 2 ^ (p + 1) - 1)) :
    ∃ H : ℤ, 3 * H = 2 ^ (p + 1) + 2 ∧ ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        roundSig p (A i j) = e i * e j * (H / 2 ^ (p + 1)) ∧
        roundSig p (A i k) = e i * e k * (H / 2 ^ (p + 1)) ∧
        roundSig p (A i l) = e i * e l * ((H - 1) / 2 ^ (p + 1)) ∧
        roundSig p (A j k) = e j * e k * (H / 2 ^ (p + 1)) ∧
        roundSig p (A j l) = e j * e l * ((H - 1) / 2 ^ (p + 1)) ∧
        roundSig p (A k l) = e k * e l * ((H - 2) / 2 ^ (p + 1)) := by sorry

end JacobiStorage
