import Mathlib

/-!
Definitions for the storage theorem, and the link between eigenvalues and the quadratic form.
-/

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

/-- The infimum of the condition number over all crossings. -/
noncomputable def kappaInf (p : ℕ) : ℝ := sInf (cond '' {A | Crossing p A})

/-! ### Eigenvalues and the quadratic form -/

/-- `|v|²` -/
def S (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

/-- the off-diagonal part of the quadratic form -/
def Q (x : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  2 * (x 0 1 * (v 0 * v 1) + x 0 2 * (v 0 * v 2) + x 0 3 * (v 0 * v 3) + x 1 2 * (v 1 * v 2) +
    x 1 3 * (v 1 * v 3) + x 2 3 * (v 2 * v 3))

lemma S_nonneg (v : Fin 4 → ℝ) : 0 ≤ S v := by unfold S; positivity

lemma S_pos {v : Fin 4 → ℝ} (h : v ≠ 0) : 0 < S v := by
  rcases (S_nonneg v).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h; unfold S at h1
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    funext i; fin_cases i <;> simp [h0, h1', h2, h3]

lemma dot_self (v : Fin 4 → ℝ) : v ⬝ᵥ v = S v := by
  simp only [dotProduct, Fin.sum_univ_four, S]; ring

lemma dot_mulVec {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    (v : Fin 4 → ℝ) : v ⬝ᵥ A *ᵥ v = S v + Q A v := by
  simp only [dotProduct, mulVec, Fin.sum_univ_four, S, Q, hd]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]; ring

lemma mem_spectrum_iff {A : Matrix (Fin 4) (Fin 4) ℝ} {μ : ℝ} :
    μ ∈ spectrum ℝ A ↔ ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, sub_eq_zero] at h
    rw [← h]; ext i; simp [Matrix.mulVec_diagonal]
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, h, sub_eq_zero]
    ext i; simp [Matrix.mulVec_diagonal]

/-- an eigenvalue is a value of the quadratic form -/
lemma form_of_mem {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    {μ : ℝ} (h : μ ∈ spectrum ℝ A) : ∃ v : Fin 4 → ℝ, 0 < S v ∧ S v + Q A v = μ * S v := by
  obtain ⟨v, hv, h⟩ := mem_spectrum_iff.1 h
  refine ⟨v, S_pos hv, ?_⟩
  rw [← dot_mulVec hs hd, h, dotProduct_smul, dot_self, smul_eq_mul]

lemma isHermitian_of {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) : A.IsHermitian := by
  ext i j; simp [hs j i]

lemma spectrum_finite {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) :
    (spectrum ℝ A).Finite := by
  rw [(isHermitian_of hs).spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _

lemma spectrum_nonempty {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) :
    (spectrum ℝ A).Nonempty := by
  rw [(isHermitian_of hs).spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _

/-- the quadratic form lies below the largest eigenvalue -/
lemma form_le {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    {M : ℝ} (hM : ∀ μ ∈ spectrum ℝ A, μ ≤ M) (v : Fin 4 → ℝ) : S v + Q A v ≤ M * S v := by
  have h : (algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) M - A).PosSemidef := by
    rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨isHermitian_of fun i j => ?_, fun μ hμ => ?_⟩
    · simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_apply, hs i j]
      by_cases hij : i = j
      · simp [hij]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · rw [← spectrum.singleton_sub_eq] at hμ
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.1 hμ
      rw [Set.mem_singleton_iff] at ha; subst ha
      simpa using hM b hb
  have h2 := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dot_mulVec hs hd,
    Matrix.algebraMap_eq_diagonal] at h2
  have h3 : v ⬝ᵥ (diagonal ((algebraMap ℝ (Fin 4 → ℝ)) M)) *ᵥ v = M * S v := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, S, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]; ring
  linarith

/-- the quadratic form lies above the smallest eigenvalue -/
lemma le_form {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    {m : ℝ} (hm : ∀ μ ∈ spectrum ℝ A, m ≤ μ) (v : Fin 4 → ℝ) : m * S v ≤ S v + Q A v := by
  have h : (A - algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) m).PosSemidef := by
    rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨isHermitian_of fun i j => ?_, fun μ hμ => ?_⟩
    · simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_apply, hs i j]
      by_cases hij : i = j
      · simp [hij]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · rw [← spectrum.sub_singleton_eq] at hμ
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.1 hμ
      rw [Set.mem_singleton_iff] at hb; subst hb
      simpa using hm a ha
  have h2 := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dot_mulVec hs hd,
    Matrix.algebraMap_eq_diagonal] at h2
  have h3 : v ⬝ᵥ (diagonal ((algebraMap ℝ (Fin 4 → ℝ)) m)) *ᵥ v = m * S v := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, S, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]; ring
  linarith

lemma form_le_sSup {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    (v : Fin 4 → ℝ) : S v + Q A v ≤ sSup (spectrum ℝ A) * S v :=
  form_le hs hd (fun _ h => le_csSup (spectrum_finite hs).bddAbove h) v

lemma sInf_le_form {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    (v : Fin 4 → ℝ) : sInf (spectrum ℝ A) * S v ≤ S v + Q A v :=
  le_form hs hd (fun _ h => csInf_le (spectrum_finite hs).bddBelow h) v

lemma sSup_le_of {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    {M : ℝ} (h : ∀ v, S v + Q A v ≤ M * S v) : sSup (spectrum ℝ A) ≤ M := by
  refine csSup_le (spectrum_nonempty hs) fun μ hμ => ?_
  obtain ⟨v, hv, h1⟩ := form_of_mem hs hd hμ
  have := h v; rw [h1] at this; exact le_of_mul_le_mul_right this hv

lemma le_sInf_of {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    {m : ℝ} (h : ∀ v, m * S v ≤ S v + Q A v) : m ≤ sInf (spectrum ℝ A) := by
  refine le_csInf (spectrum_nonempty hs) fun μ hμ => ?_
  obtain ⟨v, hv, h1⟩ := form_of_mem hs hd hμ
  have := h v; rw [h1] at this; exact le_of_mul_le_mul_right this hv

lemma mem_spectrum_one_sub {A : Matrix (Fin 4) (Fin 4) ℝ} {μ : ℝ} :
    μ ∈ spectrum ℝ (1 - A) ↔ 1 - μ ∈ spectrum ℝ A := by
  rw [mem_spectrum_iff, mem_spectrum_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_smul, one_smul]
  constructor <;> intro h
  · rw [← h]; abel
  · rw [h]; abel

end JacobiStorage
