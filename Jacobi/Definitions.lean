module

public import Mathlib

/-!
# The definitions

Every definition that the main results need.  `Challenge.lean` has a copy of this text, so that the
statements can be read without the proofs.
-/

@[expose] public section

open Matrix

namespace JacobiStorage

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

end JacobiStorage
