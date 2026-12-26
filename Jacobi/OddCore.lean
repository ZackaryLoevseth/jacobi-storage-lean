module

public import Jacobi.EvenCore

/-!
Odd precision, lower bound: below `τ = 3 - 3 / (4 D - 1)` only one rounded pattern is left, and
for that pattern the certificate gives `M - 3 m ≥ -(2 - √2)`.
-/

@[expose] public section

namespace JacobiStorage

variable {D : ℝ} {H : ℤ} {m M : ℝ} {X : Fin 4 → Fin 4 → ℝ} {d : Fin 4 → Fin 4 → ℤ}

/-- the rounded entries are `H, H, H - 1, H, H - 1, H - 2` on the edges `ij, ik, il, jk, jl, kl` -/
def Pattern (d : Fin 4 → Fin 4 → ℤ) : Prop :=
  ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    d i j = 0 ∧ d i k = 0 ∧ d i l = 1 ∧ d j k = 0 ∧ d j l = 1 ∧ d k l = 2

/-- what rounding says about one edge when `H` is even -/
lemma edge_odd {t : ℝ} {H d : ℤ} (h : roundEven t = H - d) :
    (H : ℝ) - 1 / 2 - d ≤ t ∧ t ≤ (H : ℝ) + 1 / 2 - d := by
  have he := abs_le.1 (roundEven_err t)
  rw [h] at he; push_cast at he
  constructor <;> linarith [he.1, he.2]

/-- two high edges at `i` whose ends are not joined by a high edge -/
lemma cherry (hP : Pos D H 4 m M X d) (hH : 3 * (H : ℝ) = D + 2) (h64 : 64 ≤ D)
    (hs : d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 = 4)
    (hc : (D - (H - 1 / 2)) * M < (2 * D - 1) * m)
    (hsum : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i j + d i k + d i l + d j k + d j l + d k l =
        d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3)
    (i j k l : Fin 4) (n1 : i ≠ j) (n2 : i ≠ k) (n3 : i ≠ l) (n4 : j ≠ k) (n5 : j ≠ l) (n6 : k ≠ l)
    (h1 : d i j = 0) (h2 : d i k = 0) (h3 : 1 ≤ d j k) : False := by
  have hM := hP.sum_le i j k l n1 n2 n3 n4 n5 n6
  have hm := hP.test (-2) 1 1 0 i j k l n1 n2 n3 n4 n5 n6
  have e1 := edge_odd (hP.rnd i j n1); have e2 := edge_odd (hP.rnd i k n2)
  have e3 := edge_odd (hP.rnd i l n3); have e4 := edge_odd (hP.rnd j k n4)
  have e5 := edge_odd (hP.rnd j l n5); have e6 := edge_odd (hP.rnd k l n6)
  have ht : ((d i j : ℝ) + d i k + d i l + d j k + d j l + d k l) = 4 := by
    exact_mod_cast (hsum i j k l n1 n2 n3 n4 n5 n6).trans hs
  have h3' : (1 : ℝ) ≤ d j k := by exact_mod_cast h3
  rw [h1] at e1 ht; rw [h2] at e2 ht; push_cast at e1 e2 ht
  set h : ℝ := (H : ℝ) - 1 / 2 with hh
  set u : ℝ := X j k - (h - d j k) with hu
  have hu0 : 0 ≤ u := by linarith [e4.1]
  have hu1 : u ≤ 1 := by linarith [e4.2]
  have hD : D = 3 * h - 1 / 2 := by linarith
  have q1 : 2 * D - 3 / 2 + u / 2 ≤ M := by linarith [e1.1, e2.1, e3.1, e5.1, e6.1]
  have q2 : m ≤ D - h - (d j k - u) / 3 := by linarith [e1.1, e2.1]
  have hDh : 0 < D - h := by linarith
  have q3 := mul_le_mul_of_nonneg_left q1 hDh.le
  have q4 := mul_le_mul_of_nonneg_left q2 (by linarith : (0 : ℝ) ≤ 2 * D - 1)
  have q5 := mul_nonneg (by linarith : (0 : ℝ) ≤ (2 * D - 1) / 3 - (D - h) / 2) (sub_nonneg.2 hu1)
  have q6 := mul_nonneg (by linarith : (0 : ℝ) ≤ (2 * D - 1) / 3) (sub_nonneg.2 h3')
  linarith

/-- `S` and `Q` written in any order of the four indices -/
lemma form_at {y : Fin 4 → Fin 4 → ℝ} (hs : ∀ i j, y i j = y j i) (v : Fin 4 → ℝ) :
    ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    S v = v i ^ 2 + v j ^ 2 + v k ^ 2 + v l ^ 2 ∧
      Q y v = 2 * (y i j * (v i * v j) + y i k * (v i * v k) + y i l * (v i * v l) +
        y j k * (v j * v k) + y j l * (v j * v l) + y k l * (v k * v l)) := by
  intro i j k l h1 h2 h3 h4 h5 h6
  have h10 := hs 1 0; have h20 := hs 2 0; have h30 := hs 3 0
  have h21 := hs 2 1; have h31 := hs 3 1; have h32 := hs 3 2
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | skip
  all_goals fin_cases k <;> first | exact absurd rfl h2 | exact absurd rfl h4 | skip
  all_goals fin_cases l <;>
    first | exact absurd rfl h3 | exact absurd rfl h5 | exact absurd rfl h6 | skip
  all_goals
    simp only [S, Q, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h10, h20, h30, h21,
      h31, h32]
    constructor <;> first | trivial | ring1

/-- two disjoint high edges: every row of the rounded matrix sums to `2 D`, so nothing crosses -/
lemma disjoint_edges (hP : Pos D H 4 m M X d) (hH : 3 * (H : ℝ) = D + 2) (h64 : 64 ≤ D)
    (i j k l : Fin 4) (n1 : i ≠ j) (n2 : i ≠ k) (n3 : i ≠ l) (n4 : j ≠ k) (n5 : j ≠ l) (n6 : k ≠ l)
    (h1 : d i j = 0) (h2 : d i k = 1) (h3 : d i l = 1) (h4 : d j k = 1) (h5 : d j l = 1)
    (h6 : d k l = 0) : False := by
  obtain ⟨v, hv, top⟩ := hP.top
  have hq : ∀ a b c e : ℝ, (H - 1 : ℝ) * (a + b + c + e) ^ 2 ≤
      (H - 1 : ℝ) * (4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)) := fun a b c e => by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c),
      sq_nonneg (b - e), sq_nonneg (c - e)]
  have hD : D = 3 * H - 2 := by linarith
  obtain ⟨f1, f2⟩ := form_at (y := fun i j => (H : ℝ) - d i j) (fun a b => by
    beta_reduce; rw [hP.dsymm a b]) v i j k l n1 n2 n3 n4 n5 n6
  beta_reduce at f2
  rw [f1, f2, h1, h2, h3, h4, h5, h6, hD] at top
  have hq' := hq (v i) (v j) (v k) (v l)
  push_cast at top
  nlinarith [sq_nonneg (v i - v j), sq_nonneg (v k - v l)]

/-- a high triangle leaves the deficits 1, 1, 2 -/
lemma triangle_pattern (ds : ∀ i j, d i j = d j i) (i j k l : Fin 4) (n1 : i ≠ j) (n2 : i ≠ k)
    (n3 : i ≠ l) (n4 : j ≠ k) (n5 : j ≠ l) (n6 : k ≠ l) (h1 : d i j = 0) (h2 : d i k = 0)
    (h4 : d j k = 0) (h3 : 1 ≤ d i l) (h5 : 1 ≤ d j l) (h6 : 1 ≤ d k l)
    (hs : d i l + d j l + d k l = 4) : Pattern d := by
  rcases (by omega : (d i l = 1 ∧ d j l = 1 ∧ d k l = 2) ∨ (d i l = 1 ∧ d j l = 2 ∧ d k l = 1) ∨
    (d i l = 2 ∧ d j l = 1 ∧ d k l = 1)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨i, j, k, l, n1, n2, n3, n4, n5, n6, h1, h2, a, h4, b, c⟩
  · exact ⟨i, k, j, l, n2, n1, n3, n4.symm, n6, n5, h2, h1, a, by rw [ds]; exact h4, c, b⟩
  · exact ⟨k, j, i, l, n4.symm, n2.symm, n6, n1.symm, n5, n3, by rw [ds]; exact h4,
      by rw [ds]; exact h2, c, by rw [ds]; exact h1, b, a⟩

/-- the certificate for the one pattern -/
lemma pattern_bound (hP : Pos D H 4 m M X d) (hH : 3 * (H : ℝ) = D + 2) (hpat : Pattern d) :
    -(2 - √2) ≤ M - 3 * m := by
  obtain ⟨i, j, k, l, n1, n2, n3, n4, n5, n6, h1, h2, h3, h4, h5, h6⟩ := hpat
  have hM := hP.sum_le i j k l n1 n2 n3 n4 n5 n6
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have s1 : √2 ≤ 2 := by nlinarith
  have ha := hP.test (√2) (√2) (-(√2 + 1)) (-(√2 - 1)) i j k l n1 n2 n3 n4 n5 n6
  have hb := hP.test 1 (-1) 0 0 i j k l n1 n2 n3 n4 n5 n6
  have e2 := (edge_odd (hP.rnd i k n2)).1; have e3 := (edge_odd (hP.rnd i l n3)).1
  have e4 := (edge_odd (hP.rnd j k n4)).1; have e5 := (edge_odd (hP.rnd j l n5)).1
  rw [h2] at e2; rw [h3] at e3; rw [h4] at e4; rw [h5] at e5
  push_cast at e2 e3 e4 e5
  have ha' : m * 10 ≤ D * 10 + 2 * (2 * X i j - (2 + √2) * (X i k + X j k) -
      (2 - √2) * (X i l + X j l) + X k l) := by
    have t1 : √2 ^ 2 + √2 ^ 2 + (-(√2 + 1)) ^ 2 + (-(√2 - 1)) ^ 2 = 10 := by nlinarith
    rw [t1] at ha
    have t2 : √2 * √2 * X i j + √2 * (-(√2 + 1)) * X i k + √2 * (-(√2 - 1)) * X i l +
        √2 * (-(√2 + 1)) * X j k + √2 * (-(√2 - 1)) * X j l + (-(√2 + 1)) * (-(√2 - 1)) * X k l =
        2 * X i j - (2 + √2) * (X i k + X j k) - (2 - √2) * (X i l + X j l) + X k l := by
      linear_combination (X i j - X i k - X i l - X j k - X j l + X k l) * s2
    rw [t2] at ha; exact ha
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 + √2) (sub_nonneg.2 e2)
  have p4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 + √2) (sub_nonneg.2 e4)
  have p3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - √2) (sub_nonneg.2 e3)
  have p5 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - √2) (sub_nonneg.2 e5)
  have hHD : (H : ℝ) = (D + 2) / 3 := by linarith
  rw [hHD] at p2 p3 p4 p5
  linarith

/-- below `τ` only the one pattern is left -/
theorem odd_core (hP : Pos D H 4 m M X d) (hH : 3 * (H : ℝ) = D + 2) (h64 : 64 ≤ D)
    (hc : (D - (H - 1 / 2)) * M < (2 * D - 1) * m) : Pattern d := by
  have ds := hP.dsymm
  have hsum4 := hP.sum
  have d01 := hP.d0 0 1 (by decide); have d02 := hP.d0 0 2 (by decide)
  have d03 := hP.d0 0 3 (by decide); have d12 := hP.d0 1 2 (by decide)
  have d13 := hP.d0 1 3 (by decide); have d23 := hP.d0 2 3 (by decide)
  -- total deficit 4
  have hs : d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 = 4 := by
    by_contra hne
    have h3 : d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 ≤ 3 := by omega
    have h3' : (d 0 1 : ℝ) + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 ≤ 3 := by exact_mod_cast h3
    have hM := hP.sum_le 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e1 := (edge_odd (hP.rnd 0 1 (by decide))).1; have e2 := (edge_odd (hP.rnd 0 2 (by decide))).1
    have e3 := (edge_odd (hP.rnd 0 3 (by decide))).1; have e4 := (edge_odd (hP.rnd 1 2 (by decide))).1
    have e5 := (edge_odd (hP.rnd 1 3 (by decide))).1; have e6 := (edge_odd (hP.rnd 2 3 (by decide))).1
    have hM' : 2 * D - 1 ≤ M := by linarith
    have xb := abs_entry_le hP.symm hP.lo
    have hm : m ≤ D - (H - 1 / 2) := by
      have key : ∀ i j, i ≠ j → d i j = 0 → (H : ℝ) - 1 / 2 - d i j ≤ X i j →
          m ≤ D - (H - 1 / 2) := fun i j hij h0 h => by
        have := (abs_le.1 (xb i j hij)).2
        rw [h0] at h; push_cast at h; linarith
      rcases (by omega : d 0 1 = 0 ∨ d 0 2 = 0 ∨ d 0 3 = 0 ∨ d 1 2 = 0) with h | h | h | h
      · exact key _ _ (by decide) h e1
      · exact key _ _ (by decide) h e2
      · exact key _ _ (by decide) h e3
      · exact key _ _ (by decide) h e4
    have hDh : 0 < D - ((H : ℝ) - 1 / 2) := by linarith
    have q1 := mul_le_mul_of_nonneg_left hM' hDh.le
    have q2 := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 2 * D - 1)
    linarith
  have hsum : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i j + d i k + d i l + d j k + d j l + d k l =
        d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 := by
    intro i j k l n1 n2 n3 n4 n5 n6
    have s10 := ds 1 0; have s20 := ds 2 0; have s30 := ds 3 0
    have s21 := ds 2 1; have s31 := ds 3 1; have s32 := ds 3 2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl n1 | skip
    all_goals fin_cases k <;> first | exact absurd rfl n2 | exact absurd rfl n4 | skip
    all_goals fin_cases l <;>
      first | exact absurd rfl n3 | exact absurd rfl n5 | exact absurd rfl n6 | skip
    all_goals
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> omega
  have ch := cherry hP hH h64 hs hc hsum
  have dj := disjoint_edges hP hH h64
  have tr := triangle_pattern ds
  have s0 : ∀ {i j}, d i j = 0 → d j i = 0 := fun h => by rw [ds]; exact h
  have s1 : ∀ {i j}, 1 ≤ d i j → 1 ≤ d j i := fun h => by rw [ds]; exact h
  have t10 := ds 1 0; have t20 := ds 2 0; have t30 := ds 3 0
  have t21 := ds 2 1; have t31 := ds 3 1; have t32 := ds 3 2
  clear hsum hc hP hsum4
  rcases d01.eq_or_lt with h01 | h01 <;> rcases d02.eq_or_lt with h02 | h02 <;>
  rcases d03.eq_or_lt with h03 | h03 <;> rcases d12.eq_or_lt with h12 | h12 <;>
  rcases d13.eq_or_lt with h13 | h13 <;> rcases d23.eq_or_lt with h23 | h23
  · exfalso; omega
  · exact (ch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm h03.symm h23).elim
  · exact (ch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13).elim
  · exact (ch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h13.symm h03).elim
  · exact (ch 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h13.symm h03).elim
  · exact (ch 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) h23.symm h03).elim
  · exact tr 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12.symm h03 h13 h23
      (by have a := ds 1 0; have b := ds 2 0; have c := ds 3 0; have e := ds 2 1; have f := ds 3 1; have g := ds 3 2; omega)
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h02.symm h12).elim
  · exact (ch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h12.symm h02).elim
  · exact (ch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h12.symm h02).elim
  · exact (ch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13).elim
  · exact (ch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13).elim
  · exact (ch 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h03.symm) (s0 h23.symm) h02).elim
  · exact tr 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13.symm h02 h12 (s1 h23)
      (by have a := ds 1 0; have b := ds 2 0; have c := ds 3 0; have e := ds 2 1; have f := ds 3 1; have g := ds 3 2; omega)
  · exact (ch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13).elim
  · exact (ch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm h03.symm h13).elim
  · exact (ch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h12.symm h02).elim
  · exact (ch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h12.symm h02).elim
  · exact (ch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h12.symm h02).elim
  · exact (ch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h12.symm h02).elim
  · exact (ch 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h13.symm h03).elim
  · exact (ch 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h01.symm) h13.symm h03).elim
  · exact (dj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01.symm (by omega) (by omega) (by omega) (by omega) h23.symm).elim
  · exfalso; omega
  · exact (ch 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) (s0 h12.symm) h01).elim
  · exact (ch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm h03.symm h23).elim
  · exact (ch 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) (s0 h12.symm) h01).elim
  · exact (ch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm h03.symm h23).elim
  · exact (ch 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h03.symm) (s0 h13.symm) h01).elim
  · exact (ch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm h03.symm h23).elim
  · exact tr 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm h03.symm h23.symm h01 (s1 h12) (s1 h13)
      (by have a := ds 1 0; have b := ds 2 0; have c := ds 3 0; have e := ds 2 1; have f := ds 3 1; have g := ds 3 2; omega)
  · exact (ch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm h03.symm h23).elim
  · exact (ch 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) (s0 h12.symm) h01).elim
  · exact (ch 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12.symm h13.symm h23).elim
  · exact (ch 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) (s0 h12.symm) h01).elim
  · exact (ch 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) (s0 h12.symm) h01).elim
  · exact (ch 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) h23.symm h03).elim
  · exact (dj 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02.symm (by omega) (by omega) (by omega) (by omega) h13.symm).elim
  · exact (ch 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h02.symm) h23.symm h03).elim
  · exfalso; omega
  · exact (ch 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h03.symm) (s0 h13.symm) h01).elim
  · exact (ch 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12.symm h13.symm h23).elim
  · exact (ch 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h12.symm) h23.symm h13).elim
  · exact (dj 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03.symm (by omega) (by omega) (by omega) (by omega) h12.symm).elim
  · exact (ch 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h03.symm) (s0 h13.symm) h01).elim
  · exact (ch 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h03.symm) (s0 h13.symm) h01).elim
  · exact (ch 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h03.symm) (s0 h23.symm) h02).elim
  · exfalso; omega
  · exact tr 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12.symm h13.symm h23.symm (s1 h01) (s1 h02) (s1 h03)
      (by have a := ds 1 0; have b := ds 2 0; have c := ds 3 0; have e := ds 2 1; have f := ds 3 1; have g := ds 3 2; omega)
  · exact (ch 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12.symm h13.symm h23).elim
  · exact (ch 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h12.symm) h23.symm h13).elim
  · exfalso; omega
  · exact (ch 3 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (s0 h13.symm) (s0 h23.symm) h12).elim
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end JacobiStorage
