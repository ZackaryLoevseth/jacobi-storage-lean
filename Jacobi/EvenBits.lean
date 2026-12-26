import Jacobi.Even

/-! Theorem 1, second part: even precision `p`, input numbers with `q ≥ p + 3` significant bits. -/

namespace JacobiStorage

/-- all entries are numbers with `q` significant bits -/
def HasBits (q : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop := ∀ i j, roundSig q (A i j) = A i j

/-- the smallest entry with `q` bits that is stored as `H / D`: `6 D a = 2 D - 1 + 6 * 2 ^ p / 2 ^ q` -/
noncomputable def gridEntry (p q : ℕ) : ℝ :=
  ((2 * 2 ^ (p + 1) - 1) / 6 + 2 ^ p / 2 ^ q) / 2 ^ (p + 1)

/-- **Theorem 1 for inputs with `q` bits.**  Let `p ≥ 4` be even and `q ≥ p + 3`.  Among the crossings
whose entries have `q` significant bits the condition number has a minimum.  It is attained exactly
by the matrices with all off-diagonal entries equal to `gridEntry p q`, up to a diagonal sign
conjugation. -/
theorem even_precision_bits {p q : ℕ} (hp : Even p) (h4 : 4 ≤ p) (hq : p + 3 ≤ q) :
    IsLeast (cond '' {A | Crossing p A ∧ HasBits q A})
        ((1 + 3 * gridEntry p q) / (1 - gridEntry p q)) ∧
      ∀ A, Crossing p A → HasBits q A →
        cond A = (1 + 3 * gridEntry p q) / (1 - gridEntry p q) →
        ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
          ∀ i j, i ≠ j → A i j = e i * e j * gridEntry p q := by
  obtain ⟨H, hH, hodd, h32⟩ := even_H hp h4
  set D : ℝ := 2 ^ (p + 1) with hD
  have hD0 : 0 < D := by linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 ^ p / 2 ^ (p + 3 + r) := ⟨_, rfl⟩
  have hε' : ε = 1 / (8 * 2 ^ r) := by rw [hε]; field_simp; ring
  have hr1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hε0 : 0 < ε := by rw [hε']; positivity
  have hε1 : ε ≤ 1 / 8 := by
    rw [hε']; apply one_div_le_one_div_of_le <;> linarith
  have hε8 : ε * (8 * 2 ^ r) = 1 := by rw [hε']; field_simp
  set g : ℝ := (H : ℝ) - 1 / 2 + ε with hg
  have hgrid : gridEntry p (p + 3 + r) = g / D := by
    unfold gridEntry; rw [← hD, ← hε, hg]; congr 1; linarith
  have hg3 : g < D / 3 := by rw [hg]; linarith
  have hden : 0 < D - g := by linarith
  have hval : (1 + 3 * gridEntry p (p + 3 + r)) / (1 - gridEntry p (p + 3 + r)) =
      (D + 3 * g) / (D - g) := by
    rw [hgrid]
    have h1 : 1 - g / D ≠ 0 := by
      have : g / D < 1 := by rw [div_lt_one hD0]; linarith
      linarith
    rw [div_eq_div_iff h1 hden.ne']; field_simp
  rw [hval]
  -- multiples of `ε`: an entry in `[D/4, D/2)` with `q` bits is one
  have hmult : ∀ a : ℝ, D / 4 ≤ D * a → D * a < D / 2 → roundSig (p + 3 + r) a = a →
      ∃ n : ℤ, D * a = n * ε := fun a h1 h2 h => by
    have h1' : 1 / 4 ≤ a := by
      have : D * (1 / 4) ≤ D * a := by linarith
      exact le_of_mul_le_mul_left this hD0
    have h2' : a < 1 / 2 := by
      have : D * a < D * (1 / 2) := by linarith
      exact lt_of_mul_lt_mul_left this hD0.le
    rw [roundSig_mid _ h1' h2'] at h
    refine ⟨roundEven (2 ^ (p + 3 + r + 1) * a), ?_⟩
    have h3 : (2 : ℝ) ^ (p + 3 + r + 1) = D * (8 * 2 ^ r) := by rw [hD]; ring
    rw [h3] at h ⊢
    have h4 : D * a = (roundEven (D * (8 * 2 ^ r) * a) : ℝ) / (8 * 2 ^ r) := by
      conv_lhs => rw [← h]
      field_simp
    rw [h4, hε']
    have h5 : D * ((roundEven (D * (8 * 2 ^ r) * a) : ℝ) / (8 * 2 ^ r)) =
      (roundEven (D * (8 * 2 ^ r) * a) : ℝ) / (8 * 2 ^ r) * D := by ring
    ring_nf
  have hhalf : (H : ℝ) - 1 / 2 = ((8 * 2 ^ r * H - 4 * 2 ^ r : ℤ) : ℝ) * ε := by
    push_cast
    have : (8 * 2 ^ r * (H : ℝ) - 4 * 2 ^ r) * ε = (H - 1 / 2) * (ε * (8 * 2 ^ r)) := by ring
    rw [this, hε8, mul_one]
  set K := (D + 3 * g) / (D - g) with hK
  have hgK : D + 3 * g = K * (D - g) := by rw [hK, div_mul_cancel₀ _ hden.ne']
  have hK1 : 11 / 4 < K := by rw [hK, lt_div_iff₀ hden]; linarith
  have hK2 : K < 3 := by rw [hK, div_lt_iff₀ hden]; linarith
  -- the lower bound together with the case of equality
  have main : ∀ A, Crossing p A → HasBits (p + 3 + r) A → cond A ≤ K →
      ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ i j, i ≠ j → A i j = e i * e j * (g / D) := by
    intro A hA hb hc
    obtain ⟨e, d, he, hP, hrange⟩ := reduction hA (lt_of_le_of_lt hc hK2) hD (H := H) (N := 2)
      (Or.inl ⟨hH, rfl, h32⟩)
    have hall := even_core hP hgK hK1 hK2 (cond_le_scaled hA hD0 hc) fun i j hij => by
      rcases edge_even hodd (hP.rnd i j hij) (hP.d0 i j hij) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨h1, ?_⟩
        obtain ⟨h3, h4⟩ := hrange i j hij
        beta_reduce at h2 h3 h4 ⊢
        have hbit : roundSig (p + 3 + r) (e i * e j * A i j) = e i * e j * A i j := by
          have := hb i j
          rcases he i with h | h <;> rcases he j with h' | h' <;> rw [h, h'] <;>
            simp [roundSig_neg, this]
        have hc1 : D * (e i * e j * A i j) = e i * e j * (D * A i j) := by ring
        obtain ⟨n, hn⟩ := hmult (e i * e j * A i j) (by rw [hc1]; exact h3) (by rw [hc1]; exact h4) hbit
        rw [hc1] at hn
        rw [hn] at h2 ⊢
        rw [hhalf] at h2
        have h5 : (8 * 2 ^ r * H - 4 * 2 ^ r : ℤ) < n := by
          exact_mod_cast lt_of_mul_lt_mul_right h2 hε0.le
        have h6 : ((8 * 2 ^ r * H - 4 * 2 ^ r : ℤ) : ℝ) + 1 ≤ n := by exact_mod_cast h5
        rw [hg, hhalf]
        have := mul_le_mul_of_nonneg_right h6 hε0.le
        linarith
      · exact Or.inr ⟨h1, by linarith⟩
    refine ⟨e, he, fun i j hij => ?_⟩
    have h1 := hall i j hij
    beta_reduce at h1
    rw [← h1]
    rcases he i with h | h <;> rcases he j with h' | h' <;> rw [h, h'] <;> field_simp
  have hcc := const_crossing (p := p) (by omega) hD h32 hH (t := g) (by linarith) hg3
  have hbits : HasBits (p + 3 + r) (constM (g / D)) := by
    intro i j
    simp only [constM, Matrix.of_apply]
    split_ifs
    · exact roundSig_one (by omega)
    · have h1 : 1 / 4 ≤ g / D := by rw [le_div_iff₀ hD0]; linarith
      have h2 : g / D < 1 / 2 := by rw [div_lt_iff₀ hD0]; linarith
      rw [roundSig_mid _ h1 h2]
      have h3 : (2 : ℝ) ^ (p + 3 + r + 1) = D * (8 * 2 ^ r) := by rw [hD]; ring
      have h4 : (2 : ℝ) ^ (p + 3 + r + 1) * (g / D) =
          ((8 * 2 ^ r * H - 4 * 2 ^ r + 1 : ℤ) : ℝ) := by
        rw [h3, hg]; push_cast
        have : D * (8 * 2 ^ r) * (((H : ℝ) - 1 / 2 + ε) / D) =
            8 * 2 ^ r * H - 4 * 2 ^ r + ε * (8 * 2 ^ r) := by field_simp; ring
        rw [this, hε8]
      rw [h4, roundEven_int, ← h4]; field_simp
  refine ⟨⟨⟨_, ⟨hcc.1, hbits⟩, hcc.2⟩, ?_⟩, fun A hA hb hc => ?_⟩
  · rintro _ ⟨A, ⟨hA, hb⟩, rfl⟩
    by_contra hneg; push Not at hneg
    obtain ⟨e, he, hAe⟩ := main A hA hb hneg.le
    -- then the condition number is that of the constant matrix
    have hs := fun i j => (by simpa using hA.posDef.isHermitian.apply j i : A i j = A j i)
    have hQ : ∀ v, Q A v = Q (constM (g / D)) (fun i => e i * v i) := fun v => by
      refine (Q_congr (x := A) (fun i j hij => ?_) v).trans (Q_flip (constM (g / D)) e v)
      rw [hAe i j hij]; simp [constM, hij]
    have hg0 : 0 ≤ g / D := by apply div_nonneg <;> linarith
    have hlt : g / D < 1 := by rw [div_lt_one hD0]; linarith
    have h1 := form_le_sSup hs hA.diag (fun i => e i * ![1, 1, 1, 1] i)
    have h2 := sInf_le_form hs hA.diag (fun i => e i * ![1, -1, 0, 0] i)
    have hee : ∀ w : Fin 4 → ℝ, (fun i => e i * (e i * w i)) = w := fun w => by
      funext i; rcases he i with h | h <;> rw [h] <;> ring
    rw [hQ, S_flip he, hee, Q_const] at h1 h2
    simp [S] at h1 h2
    have h0 := sInf_pos hA.posDef hs
    have h3 : 1 + 3 * (g / D) ≤ sSup (spectrum ℝ A) := by linarith
    have h4 : sInf (spectrum ℝ A) ≤ 1 - g / D := by linarith
    have h5 : K = (1 + 3 * (g / D)) / (1 - g / D) := by
      rw [hK, div_eq_div_iff hden.ne' (by linarith)]; field_simp
    have h6 : K ≤ cond A := by
      rw [h5]; unfold cond
      apply div_le_div₀ (by linarith) h3 h0 h4
    linarith
  · obtain ⟨e, he, hAe⟩ := main A hA hb hc.le
    exact ⟨e, he, fun i j hij => by rw [hgrid]; exact hAe i j hij⟩

end JacobiStorage
