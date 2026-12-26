module

public import Jacobi.Odd

/-! Theorem 2: the upper bound, and both bounds together. -/

@[expose] public section

namespace JacobiStorage

lemma cauchy4 (a b c e w x y z : ℝ) : (a * w + b * x + c * y + e * z) ^ 2 ≤
    (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (a * x - b * w), sq_nonneg (a * y - c * w), sq_nonneg (a * z - e * w),
    sq_nonneg (b * y - c * x), sq_nonneg (b * z - e * x), sq_nonneg (c * z - e * y)]

/-- bounds of the form of the extremal matrix -/
lemma extremal_form {D s δ : ℝ} (hs : s * s = 2) (s1 : 1.41 < s) (s3 : s < 1.42) (h64 : 64 ≤ D)
    (hδ : δ * (4 * D / 3 - 3) = 1) (hδ0 : 0 < δ) (v : Fin 4 → ℝ) :
    (2 * D / 3 + 1 / 3 - 3 * s / 8 - δ) * S v ≤ D * S v +
      2 * ((D / 3 + 1 / 6 + (3 * s - 4) / 8) * (v 0 * v 1) + (D / 3 + 1 / 6) * (v 0 * v 2) +
        (D / 3 - 5 / 6) * (v 0 * v 3) + (D / 3 + 1 / 6) * (v 1 * v 2) +
        (D / 3 - 5 / 6) * (v 1 * v 3) + (D / 3 - 5 / 6 - (3 * s - 4) / 8 - s / 4) * (v 2 * v 3)) ∧
    D * S v +
      2 * ((D / 3 + 1 / 6 + (3 * s - 4) / 8) * (v 0 * v 1) + (D / 3 + 1 / 6) * (v 0 * v 2) +
        (D / 3 - 5 / 6) * (v 0 * v 3) + (D / 3 + 1 / 6) * (v 1 * v 2) +
        (D / 3 - 5 / 6) * (v 1 * v 3) + (D / 3 - 5 / 6 - (3 * s - 4) / 8 - s / 4) * (v 2 * v 3)) ≤
      (2 * D - 1 - s / 8 + δ) * S v := by
  obtain ⟨t, ht⟩ : ∃ t, t = v 0 + v 1 + v 2 + v 3 := ⟨_, rfl⟩
  obtain ⟨w0, h0⟩ : ∃ w, w = v 0 - t / 4 := ⟨_, rfl⟩
  obtain ⟨w1, h1⟩ : ∃ w, w = v 1 - t / 4 := ⟨_, rfl⟩
  obtain ⟨w2, h2⟩ : ∃ w, w = v 2 - t / 4 := ⟨_, rfl⟩
  obtain ⟨w3, h3⟩ : ∃ w, w = v 3 - t / 4 := ⟨_, rfl⟩
  have hw : w0 + w1 + w2 + w3 = 0 := by linarith
  have e0 : v 0 = t / 4 + w0 := by linarith
  have e1 : v 1 = t / 4 + w1 := by linarith
  have e2 : v 2 = t / 4 + w2 := by linarith
  have e3 : v 3 = t / 4 + w3 := by linarith
  have hsplit := form_split D s t w0 w1 w2 w3 hs hw
  have hS : S v = (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) + t ^ 2 / 4 := by
    unfold S; rw [e0, e1, e2, e3]; linear_combination (t / 2) * hw
  have hS' : S v = (t / 4 + w0) ^ 2 + (t / 4 + w1) ^ 2 + (t / 4 + w2) ^ 2 + (t / 4 + w3) ^ 2 := by
    unfold S; rw [e0, e1, e2, e3]
  rw [← hS'] at hsplit
  rw [e0, e1, e2, e3, hsplit, hS]
  clear hsplit hS hS' e0 e1 e2 e3 h0 h1 h2 h3 ht
  set W := w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 with hW
  set l := s / 2 * (w0 + w1) + (1 - s / 2) * w2 - (1 + s / 2) * w3 with hl
  set R := s / 16 * (w0 + w1) ^ 2 + 2 * (1 / 4 - s / 16) * ((w0 + w1) * w2) -
        2 * (1 / 4 + s / 16) * ((w0 + w1) * w3) + (9 * s / 16 - 1 / 2) * w2 ^ 2 -
        7 * s / 8 * (w2 * w3) + (9 * s / 16 + 1 / 2) * w3 ^ 2 with hR
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hl4 : l ^ 2 ≤ 4 * W := by
    have h := cauchy4 (s / 2) (s / 2) (1 - s / 2) (-(1 + s / 2)) w0 w1 w2 w3
    have h' : (s / 2) ^ 2 + (s / 2) ^ 2 + (1 - s / 2) ^ 2 + (-(1 + s / 2)) ^ 2 = 4 := by
      linear_combination hs
    rw [h'] at h
    calc l ^ 2 = (s / 2 * w0 + s / 2 * w1 + (1 - s / 2) * w2 + -(1 + s / 2) * w3) ^ 2 := by
          rw [hl]; ring
      _ ≤ _ := h
  have hR1 : (9 * s / 16 - 1 / 2) * R = ((1 / 4 - s / 16) * w0 + (1 / 4 - s / 16) * w1 +
      (9 * s / 16 - 1 / 2) * w2 + -(7 * s / 16) * w3) ^ 2 := by
    rw [hR]; linear_combination ((w0 + w1 - 2 * w3) ^ 2 / 32) * hs
  have hc0 : 0 < 9 * s / 16 - 1 / 2 := by linarith
  have hR0 : 0 ≤ R := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hc0 h
    rw [hR1] at this; exact absurd this (not_lt.2 (sq_nonneg _))
  have hR2 : R ≤ 5 * s / 4 * W := by
    have h := cauchy4 (1 / 4 - s / 16) (1 / 4 - s / 16) (9 * s / 16 - 1 / 2) (-(7 * s / 16)) w0 w1 w2 w3
    have h' : (1 / 4 - s / 16) ^ 2 + (1 / 4 - s / 16) ^ 2 + (9 * s / 16 - 1 / 2) ^ 2 +
        (-(7 * s / 16)) ^ 2 = (9 * s / 16 - 1 / 2) * (5 * s / 4) := by
      linear_combination (-3 / 16 : ℝ) * hs
    rw [h', ← hR1, mul_assoc] at h
    exact le_of_mul_le_mul_left h hc0
  set G := 4 * D / 3 - 3 with hG
  have hG0 : 0 < G := by rw [hG]; linarith
  have a1 : 0 ≤ δ * (l / 2 + G * t / 2) ^ 2 := by positivity
  have a1' : δ * (l / 2 + G * t / 2) ^ 2 = δ * l ^ 2 / 4 + t * l / 2 + G * t ^ 2 / 4 := by
    linear_combination (l * t / 2 + G * t ^ 2 / 4) * hδ
  have a2 : 0 ≤ δ * (t / 2 - G * l / 2) ^ 2 := by positivity
  have a2' : δ * (t / 2 - G * l / 2) ^ 2 = δ * t ^ 2 / 4 - t * l / 2 + G * l ^ 2 / 4 := by
    linear_combination (-(l * t / 2) + G * l ^ 2 / 4) * hδ
  have b1 := mul_le_mul_of_nonneg_left hl4 hδ0.le
  have b2 := mul_le_mul_of_nonneg_left hl4 hG0.le
  have b3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 3 + s / 4) (sq_nonneg t)
  have b4 := mul_nonneg hδ0.le (sq_nonneg t)
  have b5 := mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 3 - s) hW0
  have b6 := mul_nonneg hδ0.le hW0
  rw [a1'] at a1; rw [a2'] at a2
  clear a1' a2'
  rw [hG] at a1 a2 b2
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
lemma extremal_crossing {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) : ∃ A, Crossing p A ∧
    cond A ≤ 3 - (3 - 3 / √2) / 2 ^ (p + 1) + 5 / (2 ^ (p + 1)) ^ 2 := by
  obtain ⟨H, hH, heven, h64⟩ := odd_H hp h5
  set D : ℝ := 2 ^ (p + 1) with hD
  have hD0 : 0 < D := by linarith
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s1 : 1.41 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s3 : √2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC : 3 - 3 / √2 = 3 / 2 * (2 - √2) := by
    have : √2 ≠ 0 := by linarith
    field_simp; linarith
  rw [hC]
  generalize √2 = s at hs s1 s3
  have hG0 : 0 < 4 * D / 3 - 3 := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (4 * D / 3 - 3) := ⟨_, rfl⟩
  have hδ1 : δ * (4 * D / 3 - 3) = 1 := by rw [hδ, one_div, inv_mul_cancel₀ hG0.ne']
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδD : δ * D ≤ 0.78 := by
    by_contra h; push Not at h
    have : δ * 64 ≤ δ * D := by gcongr
    nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (100 * D) := ⟨_, rfl⟩
  have hηD : η * D = 0.01 := by rw [hη]; field_simp; norm_num
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η < 0.01 := by nlinarith
  have hδ2 : δ < 0.02 := by nlinarith
  -- the matrix
  set A := six D (D / 3 + 1 / 6 + (3 * s - 4) / 8) (D / 3 + 1 / 6) (D / 3 - 5 / 6 + η)
    (D / 3 + 1 / 6) (D / 3 - 5 / 6 + η) (D / 3 - 5 / 6 - (3 * s - 4) / 8 - s / 4) with hA
  have hDH : D / 3 = H - 2 / 3 := by linarith
  have r1 : ∀ {x : ℝ} {n : ℤ}, D / 4 ≤ x → x < D / 2 → roundEven x = n →
      roundSig p (x / D) = n / D := fun {x n} h1 h2 h => by
    apply round_entry hD
    · rw [le_div_iff₀ hD0]; linarith
    · rw [div_lt_iff₀ hD0]; linarith
    · rw [show D * (x / D) = x by field_simp]; exact h
  have e1 : roundSig p ((D / 3 + 1 / 6 + (3 * s - 4) / 8) / D) = H / D := by
    apply r1 (by linarith) (by linarith)
    apply roundEven_of_lt; rw [abs_lt]; constructor <;> linarith
  have e2 : roundSig p ((D / 3 + 1 / 6) / D) = H / D := by
    apply r1 (by linarith) (by linarith)
    have h1 : ¬ Even (H - 1) := by rw [Int.even_sub]; simp [heven]
    have h2 := roundEven_half_odd h1
    rw [show D / 3 + 1 / 6 = ((H - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; linarith, h2]; ring
  have e3 : roundSig p ((D / 3 - 5 / 6 + η) / D) = ((H - 1 : ℤ) : ℝ) / D := by
    apply r1 (by linarith) (by linarith)
    apply roundEven_of_lt; push_cast; rw [abs_lt]; constructor <;> linarith
  have e4 : roundSig p ((D / 3 - 5 / 6 - (3 * s - 4) / 8 - s / 4) / D) = ((H - 2 : ℤ) : ℝ) / D := by
    apply r1 (by linarith) (by linarith)
    apply roundEven_of_lt; push_cast; rw [abs_lt]; constructor <;> linarith
  have hst : store p A = six D H H (H - 1 : ℤ) H (H - 1 : ℤ) (H - 2 : ℤ) := by
    have h1 := roundSig_one (p := p) (by omega)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [store, hA, six, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> first | exact h1 | exact e1 | exact e2 | exact e3 | exact e4
  -- the form
  have hform : ∀ v, S v + Q A v = (D * S v +
      2 * ((D / 3 + 1 / 6 + (3 * s - 4) / 8) * (v 0 * v 1) + (D / 3 + 1 / 6) * (v 0 * v 2) +
        (D / 3 - 5 / 6) * (v 0 * v 3) + (D / 3 + 1 / 6) * (v 1 * v 2) +
        (D / 3 - 5 / 6) * (v 1 * v 3) + (D / 3 - 5 / 6 - (3 * s - 4) / 8 - s / 4) * (v 2 * v 3)) +
      2 * η * (v 0 * v 3 + v 1 * v 3)) / D := fun v => by
    rw [hA, Q_six]; field_simp; ring
  have hηv : ∀ v : Fin 4 → ℝ, |2 * η * (v 0 * v 3 + v 1 * v 3)| ≤ 2 * η * S v := fun v => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * η)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold S; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v 0 + v 3), sq_nonneg (v 1 + v 3), sq_nonneg (v 0 - v 3),
      sq_nonneg (v 1 - v 3), sq_nonneg (v 2), sq_nonneg (v 0), sq_nonneg (v 1)]
  set m0 := 2 * D / 3 + 1 / 3 - 3 * s / 8 - δ - 2 * η with hm0
  set M0 := 2 * D - 1 - s / 8 + δ + 2 * η with hM0
  have hm0pos : 0 < m0 := by rw [hm0]; linarith
  have lo : ∀ v, m0 / D * S v ≤ S v + Q A v := fun v => by
    rw [hform, le_div_iff₀ hD0]
    have h1 := (extremal_form hs s1 s3 h64 hδ1 hδ0 v).1
    have h2 := (abs_le.1 (hηv v)).1
    have h3 : m0 / D * S v * D = m0 * S v := by field_simp
    rw [h3, hm0]; linarith
  have hi : ∀ v, S v + Q A v ≤ M0 / D * S v := fun v => by
    rw [hform, div_le_iff₀ hD0]
    have h1 := (extremal_form hs s1 s3 h64 hδ1 hδ0 v).2
    have h2 := (abs_le.1 (hηv v)).2
    have h3 : M0 / D * S v * D = M0 * S v := by field_simp
    rw [h3, hM0]; linarith
  obtain ⟨hcross, hcond⟩ := crossing_of (p := p) (by omega) (six_symm _ _ _ _ _ _ _)
    (six_diag _ _ _ _ _ _ _) (div_pos hm0pos hD0)
    (by rw [div_lt_iff₀ hD0, hM0]; linarith) lo hi (v := ![D + 1, D + 1, D, D - 2])
    (by apply S_pos; intro h; have := congrFun h 0; simp at this; linarith)
    (by
      rw [hst, Q_six, lt_div_iff₀ hD0]
      have hH' : (H : ℝ) = (D + 2) / 3 := by linarith
      push_cast; rw [hH']
      simp [S]; nlinarith)
  refine ⟨A, hcross, hcond.trans ?_⟩
  have h1 : M0 / D / (m0 / D) = M0 / m0 := by field_simp
  rw [h1, div_le_iff₀ hm0pos]
  -- `M0 - 3 m0 = -(2 - s) + 4 δ + 8 η`
  have h2 : m0 ≤ 2 * D / 3 := by rw [hm0]; linarith
  have h3 : 2 * D / 3 - 1 / 4 - 0.02 ≤ m0 := by rw [hm0]; linarith
  have h4 : 3 / 2 * (2 - s) / D * m0 ≤ 2 - s := by
    calc 3 / 2 * (2 - s) / D * m0 ≤ 3 / 2 * (2 - s) / D * (2 * D / 3) := by
          apply mul_le_mul_of_nonneg_left h2; apply div_nonneg _ hD0.le; linarith
      _ = 2 - s := by field_simp
  have h5 : 4 * δ + 8 * η ≤ 5 / D ^ 2 * m0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (4 * δ + 8 * η) * D ^ 2 = (4 * (δ * D) + 8 * (η * D)) * D := by ring
    rw [this, hηD]; nlinarith
  have h6 : M0 = 3 * m0 - (2 - s) + (4 * δ + 8 * η) := by rw [hM0, hm0]; ring
  rw [h6]; linarith

/-- **Theorem 2.**  For odd `p ≥ 5`, with `D = 2 ^ (p + 1)` and `C = 3 - 3 / √2`, the infimum of the
condition number over all crossings lies between `3 - C / (D - 3/4)` and `3 - C / D + 5 / D ^ 2`. -/
theorem odd_precision {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) :
    3 - (3 - 3 / √2) / (2 ^ (p + 1) - 3 / 4) ≤ kappaInf p ∧
      kappaInf p ≤ 3 - (3 - 3 / √2) / 2 ^ (p + 1) + 5 / (2 ^ (p + 1)) ^ 2 := by
  obtain ⟨A, hA, hc⟩ := extremal_crossing hp h5
  have hlb : 3 - (3 - 3 / √2) / (2 ^ (p + 1) - 3 / 4) ∈ lowerBounds (cond '' {A | Crossing p A}) := by
    rintro _ ⟨B, hB, rfl⟩; exact odd_lower hp h5 hB
  exact ⟨le_csInf ⟨_, A, hA, rfl⟩ hlb, (csInf_le ⟨_, hlb⟩ ⟨A, hA, rfl⟩).trans hc⟩

end JacobiStorage
