module

public import Jacobi.EvenCore

/-! Theorem 1: even precision. -/

@[expose] public section

namespace JacobiStorage

/-! ### How to show that a matrix is a crossing -/

lemma crossing_of {p : ℕ} (hp : 1 ≤ p) {A : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 1) {m0 M0 : ℝ} (h0 : 0 < m0) (h2 : M0 < 2)
    (lo : ∀ v, m0 * S v ≤ S v + Q A v) (hi : ∀ v, S v + Q A v ≤ M0 * S v)
    {v : Fin 4 → ℝ} (hv : 0 < S v) (top : S v < Q (store p A) v) :
    Crossing p A ∧ cond A ≤ M0 / m0 := by
  have hsS : ∀ i j, store p A i j = store p A j i := fun i j => by simp [store, hs i j]
  have hdS : ∀ i, store p A i i = 1 := fun i => by simp [store, hd i, roundSig_one hp]
  have h1 := le_sInf_of hs hd lo
  have h3 := sSup_le_of hs hd hi
  refine ⟨⟨?_, hd, fun μ hμ => ?_, ?_⟩, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of hs) fun w hw => ?_
    rw [star_trivial, dot_mulVec hs hd]
    exact lt_of_lt_of_le (mul_pos h0 (S_pos hw)) (lo w)
  · have h4 := mem_spectrum_one_sub.1 hμ
    have h5 := csInf_le (spectrum_finite hs).bddBelow h4
    have h6 := le_csSup (spectrum_finite hs).bddAbove h4
    rw [abs_lt]; constructor <;> linarith
  · by_contra hneg
    push Not at hneg
    have h4 : ∀ ν ∈ spectrum ℝ (store p A), ν ≤ 2 := fun ν hν => by
      have h5 : 1 - ν ∈ spectrum ℝ (1 - store p A) := mem_spectrum_one_sub.2 (by simpa using hν)
      have := (abs_le.1 (hneg _ h5)).1; linarith
    have := form_le hsS hdS h4 v
    linarith
  · unfold cond
    have hp1 : 0 < sInf (spectrum ℝ A) := lt_of_lt_of_le h0 h1
    have hM : 0 ≤ M0 := by
      have a := lo v; have b := hi v
      have : m0 * S v ≤ M0 * S v := a.trans b
      have := le_of_mul_le_mul_right this hv; linarith
    calc sSup (spectrum ℝ A) / sInf (spectrum ℝ A) ≤ M0 / sInf (spectrum ℝ A) := by gcongr
      _ ≤ M0 / m0 := by gcongr

/-- all off-diagonal entries equal -/
noncomputable def constM (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = j then 1 else a

lemma constM_symm (a : ℝ) (i j : Fin 4) : constM a i j = constM a j i := by
  simp [constM, eq_comm]

lemma Q_const (a : ℝ) (v : Fin 4 → ℝ) :
    Q (constM a) v = a * ((v 0 + v 1 + v 2 + v 3) ^ 2 - S v) := by
  simp [Q, constM, S]; ring

lemma const_lo {a : ℝ} (ha : 0 ≤ a) (v : Fin 4 → ℝ) : (1 - a) * S v ≤ S v + Q (constM a) v := by
  rw [Q_const]; nlinarith [mul_nonneg ha (sq_nonneg (v 0 + v 1 + v 2 + v 3))]

lemma const_hi {a : ℝ} (ha : 0 ≤ a) (v : Fin 4 → ℝ) :
    S v + Q (constM a) v ≤ (1 + 3 * a) * S v := by
  rw [Q_const]
  have h : (v 0 + v 1 + v 2 + v 3) ^ 2 ≤ 4 * S v := by
    unfold S
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 0 - v 3),
      sq_nonneg (v 1 - v 2), sq_nonneg (v 1 - v 3), sq_nonneg (v 2 - v 3)]
  nlinarith [mul_le_mul_of_nonneg_left h ha]

lemma cond_const {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : cond (constM a) = (1 + 3 * a) / (1 - a) := by
  have hs := constM_symm a
  have hd : ∀ i, constM a i i = 1 := fun i => by simp [constM]
  have h1 := le_sInf_of hs hd (const_lo ha)
  have h2 := sSup_le_of hs hd (const_hi ha)
  have h3 := form_le_sSup hs hd ![1, 1, 1, 1]
  have h4 := sInf_le_form hs hd ![1, -1, 0, 0]
  rw [Q_const] at h3 h4
  simp [S] at h3 h4
  unfold cond
  rw [le_antisymm h2 (by linarith), le_antisymm (by linarith : sInf (spectrum ℝ (constM a)) ≤ 1 - a) h1]

/-- rounding of one entry, from its scaled value -/
lemma round_entry {p : ℕ} {D a : ℝ} (hD : D = 2 ^ (p + 1)) {n : ℤ} (h1 : 1 / 4 ≤ a) (h2 : a < 1 / 2)
    (h : roundEven (D * a) = n) : roundSig p a = n / D := by
  rw [roundSig_mid p h1 h2, ← hD, h]

lemma const_crossing {p : ℕ} (hp : 1 ≤ p) {D t : ℝ} (hD : D = 2 ^ (p + 1)) (hD32 : 32 ≤ D) {H : ℤ}
    (hH : 3 * (H : ℝ) = D + 1) (h1 : (H : ℝ) - 1 / 2 < t) (h2 : t < D / 3) :
    Crossing p (constM (t / D)) ∧ cond (constM (t / D)) = (D + 3 * t) / (D - t) := by
  have hD0 : 0 < D := by linarith
  have ht0 : 0 ≤ t / D := by apply div_nonneg <;> linarith
  have ht3 : t / D < 1 / 3 := by rw [div_lt_iff₀ hD0]; linarith
  have ht4 : 1 / 4 ≤ t / D := by rw [le_div_iff₀ hD0]; linarith
  have hr : roundSig p (t / D) = H / D := by
    apply round_entry hD ht4 (by linarith)
    rw [show D * (t / D) = t by field_simp]
    apply roundEven_of_lt; rw [abs_lt]; constructor <;> linarith
  have hst : store p (constM (t / D)) = constM (H / D) := by
    ext i j
    simp only [store, constM, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · exact roundSig_one hp
    · exact hr
  constructor
  · refine (crossing_of hp (constM_symm _) (fun i => by simp [constM]) (by linarith) (by linarith)
      (const_lo ht0) (const_hi ht0) (v := ![1, 1, 1, 1]) (by simp [S]; norm_num) ?_).1
    rw [hst, Q_const]
    have h5 : 1 < 3 * ((H : ℝ) / D) := by rw [← mul_div_assoc, lt_div_iff₀ hD0]; linarith
    simp [S]; linarith
  · rw [cond_const ht0 (by linarith)]
    rw [div_eq_div_iff (by linarith) (by linarith)]; field_simp

/-! ### Even precision -/

lemma even_H {p : ℕ} (hp : Even p) (h4 : 4 ≤ p) :
    ∃ H : ℤ, 3 * (H : ℝ) = (2 : ℝ) ^ (p + 1) + 1 ∧ ¬ Even H ∧ (32 : ℝ) ≤ 2 ^ (p + 1) := by
  have h1 : (2 : ℤ) + 1 ∣ 2 ^ (p + 1) + 1 ^ (p + 1) := Odd.add_dvd_pow_add_pow 2 1 hp.add_one
  obtain ⟨H, hH⟩ := h1
  refine ⟨H, ?_, ?_, ?_⟩
  · have h2 : (2 : ℤ) ^ (p + 1) + 1 = 3 * H := by rw [← hH.trans (by ring : ((2 : ℤ) + 1) * H = 3 * H)]; simp
    have h3 : ((2 : ℤ) ^ (p + 1) + 1 : ℝ) = 3 * H := by exact_mod_cast h2
    push_cast at h3; linarith
  · rintro ⟨k, hk⟩
    rw [one_pow, pow_succ, hk] at hH; omega
  · calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- what rounding says about one edge when `H` is odd -/
lemma edge_even {t : ℝ} {H d : ℤ} (hH : ¬ Even H) (h : roundEven t = H - d) (hd : 0 ≤ d) :
    (d = 0 ∧ (H : ℝ) - 1 / 2 < t) ∨ (1 ≤ d ∧ t ≤ (H : ℝ) - 1 / 2) := by
  have he := abs_le.1 (roundEven_err t)
  rw [h] at he; push_cast at he
  rcases hd.eq_or_lt with h0 | h0
  · left; refine ⟨h0.symm, ?_⟩
    rw [← h0] at he h; push_cast at he
    rcases (show (H : ℝ) - 1 / 2 ≤ t by linarith).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have h2 : Even (H - 1) := by rw [Int.even_sub]; simp [hH]
      have h3 := roundEven_half_even h2
      rw [show ((H - 1 : ℤ) : ℝ) + 1 / 2 = t by rw [← h1]; push_cast; ring, h] at h3
      omega
  · right; refine ⟨h0, ?_⟩
    have : (1 : ℝ) ≤ d := by exact_mod_cast h0
    linarith

/-- the ratio of the scaled bounds is the condition number -/
lemma cond_le_scaled {p : ℕ} {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Crossing p A) {D K : ℝ}
    (hD : 0 < D) (h : cond A ≤ K) : D * sSup (spectrum ℝ A) ≤ K * (D * sInf (spectrum ℝ A)) := by
  have hs : ∀ i j, A i j = A j i := fun i j => by
    have := hA.posDef.isHermitian.apply j i; simpa using this
  have h0 := sInf_pos hA.posDef hs
  unfold cond at h; rw [div_le_iff₀ h0] at h; nlinarith

/-- **Theorem 1.**  For even `p ≥ 4` the infimum of the condition number over all crossings is
`3 - 6 / (2 ^ (p + 3) + 1)`, and no crossing attains it. -/
theorem even_precision {p : ℕ} (hp : Even p) (h4 : 4 ≤ p) :
    IsGLB (cond '' {A | Crossing p A}) (3 - 6 / (2 ^ (p + 3) + 1)) ∧
      ∀ A, Crossing p A → 3 - 6 / (2 ^ (p + 3) + 1) < cond A := by
  obtain ⟨H, hH, hodd, h32⟩ := even_H hp h4
  set D : ℝ := 2 ^ (p + 1) with hD
  have hD0 : 0 < D := by linarith
  have hval : (3 : ℝ) - 6 / (2 ^ (p + 3) + 1) = (D + 3 * (H - 1 / 2)) / (D - (H - 1 / 2)) := by
    have h1 : (2 : ℝ) ^ (p + 3) = 4 * D := by rw [hD]; ring
    have h2 : (H : ℝ) = (D + 1) / 3 := by linarith
    rw [h1, h2, eq_div_iff (by linarith)]
    have : (4 * D + 1) ≠ 0 := by positivity
    field_simp; ring
  have hden : 0 < D - ((H : ℝ) - 1 / 2) := by linarith
  have strict : ∀ A, Crossing p A → 3 - 6 / (2 ^ (p + 3) + 1) < cond A := by
    intro A hA
    rw [hval]
    by_contra hneg; push Not at hneg
    set K := (D + 3 * ((H : ℝ) - 1 / 2)) / (D - (H - 1 / 2)) with hK
    have hg : D + 3 * ((H : ℝ) - 1 / 2) = K * (D - (H - 1 / 2)) := by
      rw [hK, div_mul_cancel₀ _ hden.ne']
    have hK1 : 11 / 4 < K := by rw [hK, lt_div_iff₀ hden]; linarith
    have hK2 : K < 3 := by rw [hK, div_lt_iff₀ hden]; linarith
    obtain ⟨e, d, he, hP, -⟩ := reduction hA (lt_of_le_of_lt hneg hK2) hD (H := H) (N := 2)
      (Or.inl ⟨hH, rfl, h32⟩)
    have hX := fun i j (hij : i ≠ j) => edge_even hodd (hP.rnd i j hij) (hP.d0 i j hij)
    have hall := even_core hP hg hK1 hK2 (cond_le_scaled hA hD0 hneg) fun i j hij =>
      (hX i j hij).imp (fun h => ⟨h.1, h.2.le⟩) id
    have hlow : ∀ i j, i ≠ j → 1 ≤ d i j := fun i j hij => by
      rcases hX i j hij with h | h
      · exact absurd (hall i j hij) h.2.ne'
      · exact h.1
    have := hP.sum
    have := hlow 0 1 (by decide); have := hlow 0 2 (by decide); have := hlow 0 3 (by decide)
    have := hlow 1 2 (by decide); have := hlow 1 3 (by decide); have := hlow 2 3 (by decide)
    omega
  refine ⟨⟨?_, ?_⟩, strict⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (strict A hA).le
  · intro c hc
    rw [hval, le_div_iff₀ hden]
    have key : ∀ t, (H : ℝ) - 1 / 2 < t → t < D / 3 → c * (D - t) ≤ D + 3 * t := fun t h1 h2 => by
      obtain ⟨hA, hk⟩ := const_crossing (by omega) hD h32 hH h1 h2
      have := hc ⟨_, hA, rfl⟩
      rwa [hk, le_div_iff₀ (by linarith)] at this
    by_contra hneg; push Not at hneg
    set r := c * (D - (H - 1 / 2)) - (D + 3 * ((H : ℝ) - 1 / 2)) with hr
    have hr0 : 0 < r := by linarith
    have hc3 : 0 < |c| + 3 := by positivity
    set δ := min (1 / 12) (r / (2 * (|c| + 3))) with hδ
    have hδ0 : 0 < δ := by rw [hδ]; apply lt_min <;> positivity
    have hδ1 : δ ≤ 1 / 12 := min_le_left _ _
    have hδ2 : δ * (|c| + 3) ≤ r / 2 := by
      have : δ ≤ r / (2 * (|c| + 3)) := min_le_right _ _
      calc δ * (|c| + 3) ≤ r / (2 * (|c| + 3)) * (|c| + 3) := by gcongr
        _ = r / 2 := by field_simp
    have h1 := key (H - 1 / 2 + δ) (by linarith) (by linarith)
    have h2 : c * δ ≤ |c| * δ := by gcongr; exact le_abs_self c
    nlinarith

theorem kappaInf_even {p : ℕ} (hp : Even p) (h4 : 4 ≤ p) :
    kappaInf p = 3 - 6 / (2 ^ (p + 3) + 1) := by
  have h := (even_precision hp h4).1
  have hne : (cond '' {A | Crossing p A}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at h
    have := h.2 (show (4 : ℝ) ∈ lowerBounds ∅ by simp)
    have h6 : (0 : ℝ) < 6 / (2 ^ (p + 3) + 1) := by positivity
    linarith
  exact h.csInf_eq hne

end JacobiStorage
