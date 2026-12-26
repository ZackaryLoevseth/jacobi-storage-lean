module

public import Jacobi.OddCore
public import Jacobi.Even

/-! Theorem 2: odd precision. -/

@[expose] public section

namespace JacobiStorage

lemma odd_H {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) :
    ∃ H : ℤ, 3 * (H : ℝ) = (2 : ℝ) ^ (p + 1) + 2 ∧ Even H ∧ (64 : ℝ) ≤ 2 ^ (p + 1) := by
  have h1 : (2 : ℤ) + 1 ∣ 2 ^ p + 1 ^ p := Odd.add_dvd_pow_add_pow 2 1 hp
  obtain ⟨k, hk⟩ := h1
  refine ⟨2 * k, ?_, even_two_mul k, ?_⟩
  · have h2 : (2 : ℤ) ^ p + 1 = 3 * k := by rw [one_pow] at hk; linarith
    have h3 : ((2 : ℤ) ^ p + 1 : ℝ) = 3 * k := by exact_mod_cast h2
    push_cast at h3 ⊢; rw [pow_succ]; linarith
  · calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Theorem 2, the pattern.**  A crossing with condition number below `3 - 3 / (4 D - 1)`,
`D = 2 ^ (p + 1)`, is stored as `(H, H, H - 1, H, H - 1, H - 2) / D` up to a permutation of the
indices and a diagonal sign conjugation, where `3 H = D + 2`. -/
theorem odd_pattern {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Crossing p A) (hc : cond A < 3 - 3 / (4 * 2 ^ (p + 1) - 1)) :
    ∃ H : ℤ, 3 * H = 2 ^ (p + 1) + 2 ∧ ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        roundSig p (A i j) = e i * e j * (H / 2 ^ (p + 1)) ∧
        roundSig p (A i k) = e i * e k * (H / 2 ^ (p + 1)) ∧
        roundSig p (A i l) = e i * e l * ((H - 1) / 2 ^ (p + 1)) ∧
        roundSig p (A j k) = e j * e k * (H / 2 ^ (p + 1)) ∧
        roundSig p (A j l) = e j * e l * ((H - 1) / 2 ^ (p + 1)) ∧
        roundSig p (A k l) = e k * e l * ((H - 2) / 2 ^ (p + 1)) := by
  obtain ⟨H, hH, -, h64⟩ := odd_H hp h5
  set D : ℝ := 2 ^ (p + 1) with hD
  have hD0 : 0 < D := by linarith
  have hpos : (0 : ℝ) < 3 / (4 * D - 1) := by apply div_pos <;> linarith
  have hs : ∀ i j, A i j = A j i := fun i j => by
    have := hA.posDef.isHermitian.apply j i; simpa using this
  obtain ⟨e, d, he, hP, hr⟩ := reduction hA (by linarith) hD (H := H) (N := 4)
    (Or.inr ⟨hH, rfl, h64⟩)
  have h0 := sInf_pos hA.posDef hs
  have hτ : (D - ((H : ℝ) - 1 / 2)) * (D * sSup (spectrum ℝ A)) <
      (2 * D - 1) * (D * sInf (spectrum ℝ A)) := by
    unfold cond at hc; rw [div_lt_iff₀ h0] at hc
    have h1 : D - ((H : ℝ) - 1 / 2) = (4 * D - 1) / 6 := by linarith
    have h2 : (4 * D - 1) / 6 * (3 - 3 / (4 * D - 1)) = 2 * D - 1 := by
      have : (4 * D - 1) ≠ 0 := by linarith
      field_simp; ring
    rw [h1]
    calc (4 * D - 1) / 6 * (D * sSup (spectrum ℝ A))
        = ((4 * D - 1) / 6 * D) * sSup (spectrum ℝ A) := by ring
      _ < ((4 * D - 1) / 6 * D) * ((3 - 3 / (4 * D - 1)) * sInf (spectrum ℝ A)) := by
          apply mul_lt_mul_of_pos_left hc; apply mul_pos _ hD0; linarith
      _ = ((4 * D - 1) / 6 * (3 - 3 / (4 * D - 1))) * (D * sInf (spectrum ℝ A)) := by ring
      _ = _ := by rw [h2]
  obtain ⟨i, j, k, l, n1, n2, n3, n4, n5, n6, q1, q2, q3, q4, q5, q6⟩ := odd_core hP hH h64 hτ
  have key : ∀ a b, a ≠ b → roundSig p (A a b) = e a * e b * (((H : ℝ) - d a b) / D) := by
    intro a b hab
    have h1 := hP.rnd a b hab
    obtain ⟨h2, h3⟩ := hr a b hab
    beta_reduce at h1 h2 h3
    have h4 : roundSig p (e a * e b * A a b) = ((H - d a b : ℤ) : ℝ) / D := by
      apply round_entry hD
      · have : D * (1 / 4) ≤ D * (e a * e b * A a b) := by linarith
        exact le_of_mul_le_mul_left this hD0
      · have : D * (e a * e b * A a b) < D * (1 / 2) := by linarith
        exact lt_of_mul_lt_mul_left this hD0.le
      · rw [← h1]; congr 1; ring
    push_cast at h4
    rw [← h4]
    rcases he a with h | h <;> rcases he b with h' | h' <;> rw [h, h'] <;> simp [roundSig_neg]
  refine ⟨H, ?_, e, he, i, j, k, l, n1, n2, n3, n4, n5, n6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (3 : ℝ) * H = (2 : ℝ) ^ (p + 1) + 2 := by rw [← hD]; exact hH
    exact_mod_cast this
  · rw [key _ _ n1, q1]; simp
  · rw [key _ _ n2, q2]; simp
  · rw [key _ _ n3, q3]; simp
  · rw [key _ _ n4, q4]; simp
  · rw [key _ _ n5, q5]; simp
  · rw [key _ _ n6, q6]; simp

/-- **Theorem 2, lower bound.** -/
theorem odd_lower {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Crossing p A) :
    3 - (3 - 3 / √2) / (2 ^ (p + 1) - 3 / 4) ≤ cond A := by
  obtain ⟨H, hH, -, h64⟩ := odd_H hp h5
  set D : ℝ := 2 ^ (p + 1) with hD
  have hD0 : 0 < D := by linarith
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have s15 : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC : 3 - 3 / √2 = 3 / 2 * (2 - √2) := by
    field_simp; linarith
  rw [hC]
  have hden : 0 < D - 3 / 4 := by linarith
  by_contra hneg; push Not at hneg
  have hs : ∀ i j, A i j = A j i := fun i j => by
    have := hA.posDef.isHermitian.apply j i; simpa using this
  have h0 := sInf_pos hA.posDef hs
  have hq : 0 < 3 / 2 * (2 - √2) / (D - 3 / 4) := by apply div_pos _ hden; linarith
  have hc3 : cond A < 3 := by linarith
  obtain ⟨e, d, he, hP, -⟩ := reduction hA hc3 hD (H := H) (N := 4) (Or.inr ⟨hH, rfl, h64⟩)
  set m := D * sInf (spectrum ℝ A) with hm
  set M := D * sSup (spectrum ℝ A) with hM
  have hm0 : 0 < m := mul_pos hD0 h0
  have hMm : M < (3 - 3 / 2 * (2 - √2) / (D - 3 / 4)) * m := by
    unfold cond at hneg; rw [div_lt_iff₀ h0] at hneg
    rw [hm, hM]; nlinarith
  have hτ : (D - ((H : ℝ) - 1 / 2)) * M < (2 * D - 1) * m := by
    have h1 : D - ((H : ℝ) - 1 / 2) = (4 * D - 1) / 6 := by linarith
    have h2 : (4 * D - 1) / 6 * (3 - 3 / 2 * (2 - √2) / (D - 3 / 4)) ≤ 2 * D - 1 := by
      have h3 : (4 * D - 1) / 6 * (3 / 2 * (2 - √2) / (D - 3 / 4)) ≥ 1 / 2 := by
        rw [ge_iff_le, ← mul_div_assoc, le_div_iff₀ hden]; nlinarith
      linarith
    rw [h1]
    calc (4 * D - 1) / 6 * M < (4 * D - 1) / 6 * ((3 - 3 / 2 * (2 - √2) / (D - 3 / 4)) * m) := by
          apply mul_lt_mul_of_pos_left hMm; linarith
      _ = ((4 * D - 1) / 6 * (3 - 3 / 2 * (2 - √2) / (D - 3 / 4))) * m := by ring
      _ ≤ (2 * D - 1) * m := by gcongr
  have hb := pattern_bound hP hH (odd_core hP hH h64 hτ)
  have hml := hP.mlow
  -- `(2 - √2) = q * (2 D - 3/2) / 3 < q * m`
  have h4 : 3 / 2 * (2 - √2) / (D - 3 / 4) * ((2 * D - 3 / 2) / 3) = 2 - √2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hden.ne']; ring
  have h5' := mul_lt_mul_of_pos_left hml hq
  rw [h4] at h5'
  linarith

/-! ### The upper bound -/

/-- a symmetric matrix with unit diagonal from its six entries, divided by `D` -/
noncomputable def six (D a b c e f g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a / D, b / D, c / D; a / D, 1, e / D, f / D; b / D, e / D, 1, g / D; c / D, f / D, g / D, 1]

lemma six_symm (D a b c e f g : ℝ) (i j : Fin 4) : six D a b c e f g i j = six D a b c e f g j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma six_diag (D a b c e f g : ℝ) (i : Fin 4) : six D a b c e f g i i = 1 := by
  fin_cases i <;> rfl

lemma Q_six {D : ℝ} (a b c e f g : ℝ) (v : Fin 4 → ℝ) :
    Q (six D a b c e f g) v = 2 * (a * (v 0 * v 1) + b * (v 0 * v 2) + c * (v 0 * v 3) +
      e * (v 1 * v 2) + f * (v 1 * v 3) + g * (v 2 * v 3)) / D := by
  simp [Q, six]; ring

/-- the two sides of the form of the extremal matrix; `t` is the sum of the vector `v` and
`w` its part orthogonal to the constant vector -/
lemma form_split (D s t w0 w1 w2 w3 : ℝ) (hs : s * s = 2) (hw : w0 + w1 + w2 + w3 = 0) :
    D * ((t / 4 + w0) ^ 2 + (t / 4 + w1) ^ 2 + (t / 4 + w2) ^ 2 + (t / 4 + w3) ^ 2) +
      2 * ((D / 3 + 1 / 6 + (3 * s - 4) / 8) * ((t / 4 + w0) * (t / 4 + w1)) +
        (D / 3 + 1 / 6) * ((t / 4 + w0) * (t / 4 + w2)) +
        (D / 3 - 5 / 6) * ((t / 4 + w0) * (t / 4 + w3)) +
        (D / 3 + 1 / 6) * ((t / 4 + w1) * (t / 4 + w2)) +
        (D / 3 - 5 / 6) * ((t / 4 + w1) * (t / 4 + w3)) +
        (D / 3 - 5 / 6 - (3 * s - 4) / 8 - s / 4) * ((t / 4 + w2) * (t / 4 + w3))) =
    (2 * D - 1 - s / 8) * (t ^ 2 / 4) +
      t / 2 * (s / 2 * (w0 + w1) + (1 - s / 2) * w2 - (1 + s / 2) * w3) +
      (2 * D / 3 + 1 / 3 - 3 * s / 8) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) +
      (s / 16 * (w0 + w1) ^ 2 + 2 * (1 / 4 - s / 16) * ((w0 + w1) * w2) -
        2 * (1 / 4 + s / 16) * ((w0 + w1) * w3) + (9 * s / 16 - 1 / 2) * w2 ^ 2 -
        7 * s / 8 * (w2 * w3) + (9 * s / 16 + 1 / 2) * w3 ^ 2) := by
  have h : w3 = -(w0 + w1 + w2) := by linarith
  subst h; ring

end JacobiStorage
