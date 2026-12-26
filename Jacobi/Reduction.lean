module

public import Jacobi.Reduce

/-! The reduction lemma itself. -/

@[expose] public section

namespace JacobiStorage

lemma Q_congr {x y : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, i ≠ j → x i j = y i j) (v : Fin 4 → ℝ) :
    Q x v = Q y v := by
  unfold Q
  rw [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
    h 1 3 (by decide), h 2 3 (by decide)]

lemma Q_smul (D : ℝ) (x : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    Q (fun i j => D * x i j) v = D * Q x v := by unfold Q; ring

lemma scaled_err1 (p : ℕ) {a : ℝ} (h : |a| < 1) :
    |2 ^ (p + 1) * roundSig p a - 2 ^ (p + 1) * a| ≤ 1 := by
  have h1 := (roundSig_bound p (k := 0) (by simpa using h)).1
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (p + 1))]
  calc (2 : ℝ) ^ (p + 1) * |roundSig p a - a| ≤ 2 ^ (p + 1) * ((2 : ℝ) ^ ((0 : ℤ) - p) / 2) := by gcongr
    _ = 1 := by rw [zero_sub, zpow_neg, zpow_natCast]; field_simp; ring

lemma scaled_err2 (p : ℕ) {a : ℝ} (h : |a| < 1 / 2) :
    |2 ^ (p + 1) * roundSig p a - 2 ^ (p + 1) * a| ≤ 1 / 2 := by
  have h1 := (roundSig_bound p (k := -1) (by norm_num; simpa using h)).1
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (p + 1))]
  calc (2 : ℝ) ^ (p + 1) * |roundSig p a - a| ≤ 2 ^ (p + 1) * ((2 : ℝ) ^ ((-1 : ℤ) - p) / 2) := by gcongr
    _ = 1 / 2 := by
      rw [show (-1 : ℤ) - p = -((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      field_simp

lemma scaled_small (p : ℕ) {a : ℝ} (h : |a| < 1 / 4) : |roundSig p a| ≤ 1 / 4 := by
  have h1 := (roundSig_bound p (k := -2) (by norm_num; simpa using h)).2
  norm_num at h1; simpa using h1

lemma scaled_mid (p : ℕ) {a : ℝ} (h1 : 1 / 4 ≤ |a|) (h2 : |a| < 1 / 2) :
    2 ^ (p + 1) * roundSig p a = roundEven (2 ^ (p + 1) * a) := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at h1 h2; rw [roundSig_mid p h1 h2]; field_simp
  · rw [abs_of_nonpos h] at h1 h2
    have := roundSig_mid p h1 h2
    rw [roundSig_neg, mul_neg, roundEven_neg] at this
    push_cast at this
    have h3 : roundSig p a = (roundEven (2 ^ (p + 1) * a) : ℝ) / 2 ^ (p + 1) := by
      rw [neg_div] at this; linarith
    rw [h3]; field_simp

lemma sInf_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosDef) (hs : ∀ i j, A i j = A j i)
    : 0 < sInf (spectrum ℝ A) := by
  have h := (spectrum_nonempty hs).csInf_mem (spectrum_finite hs)
  obtain ⟨v, hv, h⟩ := mem_spectrum_iff.1 h
  have h1 := hA.dotProduct_mulVec_pos hv
  rw [star_trivial, h, dotProduct_smul, dot_self, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 (S_nonneg v)

set_option maxHeartbeats 3000000 in
theorem reduction {p : ℕ} {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Crossing p A) (hc : cond A < 3)
    {D : ℝ} (hD : D = 2 ^ (p + 1)) {H N : ℤ}
    (hcase : (3 * (H : ℝ) = D + 1 ∧ N = 2 ∧ 32 ≤ D) ∨ (3 * (H : ℝ) = D + 2 ∧ N = 4 ∧ 64 ≤ D)) :
    ∃ (e : Fin 4 → ℝ) (d : Fin 4 → Fin 4 → ℤ), (∀ i, e i = 1 ∨ e i = -1) ∧
      Pos D H N (D * sInf (spectrum ℝ A)) (D * sSup (spectrum ℝ A))
        (fun i j => e i * e j * (D * A i j)) d ∧
      ∀ i j, i ≠ j → D / 4 ≤ e i * e j * (D * A i j) ∧ e i * e j * (D * A i j) < D / 2 := by
  have hs : ∀ i j, A i j = A j i := fun i j => by
    have := hA.posDef.isHermitian.apply j i; simpa using this
  have hd := hA.diag
  have hDpos : 0 < D := by rw [hD]; positivity
  have hD32 : 32 ≤ D := by rcases hcase with h | h <;> linarith [h.2.2]
  have hmin := sInf_pos hA.posDef hs
  set m := D * sInf (spectrum ℝ A) with hm
  set M := D * sSup (spectrum ℝ A) with hM
  have hMm : M < 3 * m := by
    unfold cond at hc; rw [div_lt_iff₀ hmin] at hc; rw [hm, hM]; nlinarith
  set x : Fin 4 → Fin 4 → ℝ := fun i j => D * A i j with hx
  set y : Fin 4 → Fin 4 → ℝ := fun i j => D * roundSig p (A i j) with hy
  have xs : ∀ i j, x i j = x j i := fun i j => by simp only [hx, hs i j]
  have ys : ∀ i j, y i j = y j i := fun i j => by simp only [hy, hs i j]
  have lo : ∀ v, m * S v ≤ D * S v + Q x v := fun v => by
    have := sInf_le_form hs hd v
    have hq : Q x v = D * Q A v := Q_smul D A v
    rw [hq, hm]; nlinarith
  have hi : ∀ v, D * S v + Q x v ≤ M * S v := fun v => by
    have := form_le_sSup hs hd v
    have hq : Q x v = D * Q A v := Q_smul D A v
    rw [hq, hM]; nlinarith
  have hMD : D ≤ M := by
    have := hi ![1, 0, 0, 0]; simp [S, Q] at this; linarith
  have xb := abs_entry_le xs lo
  have xA : ∀ i j, |x i j| = D * |A i j| := fun i j => by
    simp only [hx]; rw [abs_mul, abs_of_pos hDpos]
  have err1 : ∀ i j, i ≠ j → |y i j - x i j| ≤ 1 := fun i j hij => by
    have h1 := xb i j hij
    rw [xA] at h1
    have h2 : |A i j| < 1 := by
      by_contra h; push Not at h; nlinarith
    have := scaled_err1 p h2
    rw [← hD] at this; exact this
  -- the stored matrix has an eigenvalue above 2
  have hsS : ∀ i j, store p A i j = store p A j i := fun i j => by simp [store, hs i j]
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; norm_num at hD; linarith
    · exact h
  have hdS : ∀ i, store p A i i = 1 := fun i => by simp [store, hd i, roundSig_one hp]
  have hQS : ∀ v, Q y v = D * Q (store p A) v := fun v => Q_smul D (store p A) v
  obtain ⟨v, hv, htop⟩ : ∃ v, 0 < S v ∧ D * S v < Q y v := by
    obtain ⟨μ, hμ, hμ1⟩ := hA.div
    obtain ⟨v, hv, h1⟩ := form_of_mem hsS hdS (mem_spectrum_one_sub.1 hμ)
    refine ⟨v, hv, ?_⟩
    rcases lt_abs.1 hμ1 with h | h
    · exfalso
      have h2 := (abs_le.1 (Q_err err1 v)).1
      have h3 := lo v
      have h4 : D * S v + Q y v = D * ((1 - μ) * S v) := by rw [hQS, ← h1]; ring
      have h5 : D * ((1 - μ) * S v) < 0 := by
        apply mul_neg_of_pos_of_neg hDpos; apply mul_neg_of_neg_of_pos _ hv; linarith
      nlinarith
    · have h4 : D * S v + Q y v = D * ((1 - μ) * S v) := by rw [hQS, ← h1]; ring
      have h5 : D * (2 * S v) < D * ((1 - μ) * S v) := by
        apply mul_lt_mul_of_pos_left _ hDpos; apply mul_lt_mul_of_pos_right _ hv; linarith
      linarith
  have hM3 : 2 * D - 3 < M := by
    have h2 := (abs_le.1 (Q_err err1 v)).2
    have h3 := hi v
    have : (2 * D - 3) * S v < M * S v := by linarith
    exact lt_of_mul_lt_mul_right this hv.le
  have Ahalf : ∀ i j, i ≠ j → |A i j| < 1 / 2 := fun i j hij => by
    have h1 := xb i j hij
    rw [xA] at h1
    by_contra h; push Not at h; nlinarith
  have err2 : ∀ i j, i ≠ j → |y i j - x i j| ≤ 1 / 2 := fun i j hij => by
    have := scaled_err2 p (Ahalf i j hij)
    rw [← hD] at this; exact this
  have hM2 : 2 * D - 3 / 2 < M := by
    have h2 := (abs_le.1 (Q_err err2 v)).2
    have h3 := hi v
    have : (2 * D - 3 / 2) * S v < M * S v := by linarith
    exact lt_of_mul_lt_mul_right this hv.le
  have hm2 : (2 * D - 3 / 2) / 3 < m := by linarith
  have xH : ∀ i j, i ≠ j → |x i j| < H + 1 / 2 := fun i j hij => by
    have h1 := xb i j hij
    rcases hcase with h | h <;> linarith [h.1]
  have mid : ∀ i j, i ≠ j → 1 / 4 ≤ |A i j| → y i j = roundEven (x i j) := fun i j hij h => by
    have := scaled_mid p h (Ahalf i j hij)
    rw [← hD] at this; exact this
  have yH : ∀ i j, i ≠ j → |y i j| ≤ H := fun i j hij => by
    rcases lt_or_ge |A i j| (1 / 4) with h | h
    · have h1 := scaled_small p h
      have h2 : |y i j| = D * |roundSig p (A i j)| := by
        simp only [hy]; rw [abs_mul, abs_of_pos hDpos]
      rw [h2]
      rcases hcase with h | h <;> nlinarith [h.1]
    · rw [mid i j hij h]
      have h1 := roundEven_err (x i j)
      have h2 := xH i j hij
      have h3 : |(roundEven (x i j) : ℝ)| < H + 1 := by
        calc |(roundEven (x i j) : ℝ)| = |((roundEven (x i j) : ℝ) - x i j) + x i j| := by ring_nf
          _ ≤ |(roundEven (x i j) : ℝ) - x i j| + |x i j| := abs_add_le _ _
          _ < H + 1 := by linarith
      have h4 : |roundEven (x i j)| < H + 1 := by exact_mod_cast h3
      have h5 : |roundEven (x i j)| ≤ H := by omega
      exact_mod_cast h5
  have sq := sq_sum_of_top hDpos hv htop
  have hHpos : (0 : ℝ) ≤ H := by rcases hcase with h | h <;> linarith [h.1]
  have ysq : ∀ i j, i ≠ j → y i j ^ 2 ≤ (H : ℝ) ^ 2 := fun i j hij => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (yH i j hij) 2
  have y01 := ysq 0 1 (by decide); have y02 := ysq 0 2 (by decide); have y03 := ysq 0 3 (by decide)
  have y12 := ysq 1 2 (by decide); have y13 := ysq 1 3 (by decide); have y23 := ysq 2 3 (by decide)
  have hHN : (0 : ℝ) ≤ H - (N + 1) := by
    rcases hcase with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;> rw [h'] <;> push_cast <;> linarith
  have big : ∀ i j, i ≠ j → (H : ℝ) - (N + 1) < |y i j| := by
    refine forall_edges (P := fun i j => (H : ℝ) - (N + 1) < |y i j|)
      (fun i j h => by rw [ys j i]; exact h) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      beta_reduce
      by_contra hneg; push Not at hneg
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hneg 2
      rw [sq_abs] at h1
      rcases hcase with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
      · have h3 : D = 3 * H - 1 := by linarith
        rw [h'] at h1; push_cast at h1; rw [h3] at sq h''; nlinarith
      · have h3 : D = 3 * H - 2 := by linarith
        rw [h'] at h1; push_cast at h1; rw [h3] at sq h''; nlinarith
  have A4 : ∀ i j, i ≠ j → 1 / 4 ≤ |A i j| := fun i j hij => by
    by_contra h; push Not at h
    have h1 := scaled_small p h
    have h2 : |y i j| = D * |roundSig p (A i j)| := by
      simp only [hy]; rw [abs_mul, abs_of_pos hDpos]
    have h3 := big i j hij
    rw [h2] at h3
    rcases hcase with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;> rw [h'] at h3 <;> push_cast at h3 <;> nlinarith
  have yint : ∀ i j, i ≠ j → y i j = roundEven (x i j) := fun i j hij => mid i j hij (A4 i j hij)
  have big' : ∀ i j, i ≠ j → H - N ≤ |roundEven (x i j)| := fun i j hij => by
    have h := big i j hij
    rw [yint i j hij] at h
    have : H - (N + 1) < |roundEven (x i j)| := by exact_mod_cast h
    omega
  have xlow : ∀ i j, i ≠ j → (H : ℝ) - N - 1 / 2 ≤ |x i j| := fun i j hij => by
    have h := big' i j hij
    have h' : (H : ℝ) - N ≤ |y i j| := by rw [yint i j hij]; exact_mod_cast h
    have h2 := err2 i j hij
    have h3 : |y i j| ≤ |y i j - x i j| + |x i j| := by
      calc |y i j| = |(y i j - x i j) + x i j| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  -- signs
  set e : Fin 4 → ℝ := fun i => if i = 0 then 1 else if 0 ≤ x 0 i then 1 else -1 with he
  have he1 : ∀ i, e i = 1 ∨ e i = -1 := fun i => by
    simp only [he]; split_ifs <;> simp
  have e0 : e 0 = 1 := by simp [he]
  have hexa : ∀ i, i ≠ 0 → e i * x 0 i = |x 0 i| := fun i hi => by
    simp only [he, if_neg hi]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have pos0 : ∀ i, i ≠ 0 → ∀ j, j ≠ 0 → i ≠ j → e i * e j * x i j = |x i j| := by
    intro i hi0 j hj0 hij
    have hsgn : e i * e j * x i j = |x i j| ∨ e i * e j * x i j = -|x i j| := by
      rcases he1 i with h | h <;> rcases he1 j with h' | h' <;> rw [h, h'] <;>
        rcases abs_choice (x i j) with h'' | h'' <;> rw [h''] <;> first | (left; ring1) | (right; ring1)
    rcases hsgn with h | h
    · exact h
    · exfalso
      have ht := triangle xs lo (-e i) (-e j) 0 i j hi0.symm hj0.symm hij
      have h1 := hexa i hi0
      have h2 := hexa j hj0
      have hei : e i ^ 2 = 1 := by rcases he1 i with h | h <;> rw [h] <;> norm_num
      have hej : e j ^ 2 = 1 := by rcases he1 j with h | h <;> rw [h] <;> norm_num
      have l1 := xlow 0 i hi0.symm
      have l2 := xlow 0 j hj0.symm
      have l3 := xlow i j hij
      rw [neg_sq, neg_sq, hei, hej] at ht
      have ht' : 3 * m ≤ 3 * D - 2 * (|x 0 i| + |x 0 j| + |x i j|) := by
        rw [← h1, ← h2]; linarith
      rcases hcase with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;> rw [h'] at l1 l2 l3 <;>
        push_cast at l1 l2 l3 <;> linarith
  have pos : ∀ i j, i ≠ j → e i * e j * x i j = |x i j| := by
    intro i j hij
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [e0, one_mul]; exact hexa j hij.symm
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [e0, mul_one, xs i 0]; exact hexa i hi0
      · exact pos0 i hi0 j hj0 hij
  have rabs : ∀ t : ℝ, roundEven |t| = |roundEven t| := by
    have key : ∀ t : ℝ, 0 ≤ t → roundEven |t| = |roundEven t| := fun t ht => by
      have h1 : roundEven (-t) ≤ 0 := roundEven_le (by push_cast; linarith)
      rw [roundEven_neg] at h1
      rw [abs_of_nonneg ht, abs_of_nonneg (by omega)]
    intro t
    rcases le_total 0 t with h | h
    · exact key t h
    · have := key (-t) (by linarith)
      rwa [abs_neg, roundEven_neg, abs_neg] at this
  set d : Fin 4 → Fin 4 → ℤ := fun i j => H - |roundEven (x i j)| with hdd
  have d0 : ∀ i j, i ≠ j → 0 ≤ d i j := fun i j hij => by
    have h := yH i j hij
    rw [yint i j hij] at h
    have : |roundEven (x i j)| ≤ H := by exact_mod_cast h
    simp only [hdd]; omega
  have dN : ∀ i j, i ≠ j → d i j ≤ N := fun i j hij => by
    have := big' i j hij; simp only [hdd]; omega
  have yd : ∀ i j, i ≠ j → y i j ^ 2 = ((H : ℝ) - d i j) ^ 2 := fun i j hij => by
    rw [yint i j hij]; simp only [hdd]; push_cast; rw [← sq_abs]; ring
  have ey : ∀ i j, i ≠ j → y i j = e i * e j * ((H : ℝ) - d i j) := fun i j hij => by
    have h1 : ((H : ℝ) - d i j) = (roundEven (e i * e j * x i j) : ℝ) := by
      rw [pos i j hij, rabs]; simp only [hdd]; push_cast; ring
    rw [h1, yint i j hij]
    rcases he1 i with h | h <;> rcases he1 j with h' | h' <;> rw [h, h'] <;>
      simp [roundEven_neg]
  refine ⟨e, d, he1, ⟨fun i j => ?_, fun i j => ?_, fun w => ?_, fun w => ?_, ?_, fun i j hij => ?_,
    d0, ?_, hm2, hM2, hMm⟩, fun i j hij => ?_⟩
  · change e i * e j * x i j = e j * e i * x j i; rw [xs i j]; ring
  · simp only [hdd, xs i j]
  · have h1 := lo (fun i => e i * w i)
    rw [S_flip he1, ← Q_flip] at h1; exact h1
  · have h1 := hi (fun i => e i * w i)
    rw [S_flip he1, ← Q_flip] at h1; exact h1
  · refine ⟨fun i => e i * v i, by rw [S_flip he1]; exact hv, ?_⟩
    rw [S_flip he1, ← Q_flip, ← Q_congr ey]; exact htop
  · change roundEven (e i * e j * x i j) = H - d i j
    rw [pos i j hij, rabs]; simp only [hdd]; ring
  · by_contra hneg; push Not at hneg
    rw [yd 0 1 (by decide), yd 0 2 (by decide), yd 0 3 (by decide), yd 1 2 (by decide),
      yd 1 3 (by decide), yd 2 3 (by decide)] at sq
    have hq : ∀ i j, i ≠ j → ((H : ℝ) - d i j) ^ 2 ≤ (H : ℝ) ^ 2 - (2 * H - N) * d i j := fun i j hij => by
      have h1 : (0 : ℝ) ≤ d i j := by exact_mod_cast d0 i j hij
      have h2 : (d i j : ℝ) ≤ N := by exact_mod_cast dN i j hij
      nlinarith
    have q1 := hq 0 1 (by decide); have q2 := hq 0 2 (by decide); have q3 := hq 0 3 (by decide)
    have q4 := hq 1 2 (by decide); have q5 := hq 1 3 (by decide); have q6 := hq 2 3 (by decide)
    have hs1 : (N : ℝ) + 1 ≤ d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 := by exact_mod_cast hneg
    set s : ℝ := (d 0 1 : ℝ) + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 with hsd
    have hq7 : 2 * D ^ 2 < 3 * (6 * (H : ℝ) ^ 2 - (2 * H - N) * s) := by rw [hsd]; linarith
    have hq8 : (2 * (H : ℝ) - N) * (N + 1) ≤ (2 * H - N) * s := by
      apply mul_le_mul_of_nonneg_left hs1; linarith
    rcases hcase with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · have h3 : D = 3 * H - 1 := by linarith
      rw [h'] at hq7 hq8; push_cast at hq7 hq8; rw [h3] at hq7 h''; nlinarith
    · have h3 : D = 3 * H - 2 := by linarith
      rw [h'] at hq7 hq8; push_cast at hq7 hq8; rw [h3] at hq7 h''; nlinarith
  · change D / 4 ≤ e i * e j * x i j ∧ e i * e j * x i j < D / 2
    rw [pos i j hij, xA]
    have h1 := A4 i j hij; have h2 := Ahalf i j hij
    constructor <;> nlinarith

end JacobiStorage
