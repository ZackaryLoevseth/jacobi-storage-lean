module

public import Jacobi.Reduction

/-!
Even precision: if at most two edges are not high, then `K m ≤ M`, with equality only if all
entries equal `g`.
-/

@[expose] public section

namespace JacobiStorage

/-- a property of all six edges, given in any order of the four indices -/
lemma perm_edges {P : Fin 4 → Fin 4 → Prop} (hs : ∀ i j, P i j → P j i) : ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    P i j → P i k → P i l → P j k → P j l → P k l → ∀ a b, a ≠ b → P a b := by
  intro i j k l h1 h2 h3 h4 h5 h6 p1 p2 p3 p4 p5 p6 a b hab
  have cover : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∀ c, c = i ∨ c = j ∨ c = k ∨ c = l := by decide
  rcases cover i j k l h1 h2 h3 h4 h5 h6 a with rfl | rfl | rfl | rfl <;>
    rcases cover _ _ _ _ h1 h2 h3 h4 h5 h6 b with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hab | assumption | (apply hs; assumption)

/-- the form at a vector given in any order of the four indices -/
lemma form_perm {x : Fin 4 → Fin 4 → ℝ} (hs : ∀ i j, x i j = x j i) (a b c d : ℝ) :
    ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ v : Fin 4 → ℝ, S v = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
      Q x v = 2 * (a * b * x i j + a * c * x i k + a * d * x i l + b * c * x j k + b * d * x j l +
        c * d * x k l) := by
  intro i j k l h1 h2 h3 h4 h5 h6
  have h10 := hs 1 0; have h20 := hs 2 0; have h30 := hs 3 0
  have h21 := hs 2 1; have h31 := hs 3 1; have h32 := hs 3 2
  refine ⟨fun t => if t = i then a else if t = j then b else if t = k then c else d, ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | skip
  all_goals fin_cases k <;> first | exact absurd rfl h2 | exact absurd rfl h4 | skip
  all_goals fin_cases l <;>
    first | exact absurd rfl h3 | exact absurd rfl h5 | exact absurd rfl h6 | skip
  all_goals
    simp [S, Q]
    try simp only [h10, h20, h30, h21, h31, h32]
    first | (constructor <;> ring) | ring

variable {D : ℝ} {H N : ℤ} {m M : ℝ} {X : Fin 4 → Fin 4 → ℝ} {d : Fin 4 → Fin 4 → ℤ} {g K : ℝ}

lemma Pos.sum_le (hP : Pos D H N m M X d) (i j k l : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l)
    (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    D + (X i j + X i k + X i l + X j k + X j l + X k l) / 2 ≤ M := by
  obtain ⟨v, hS, hQ⟩ := form_perm hP.symm 1 1 1 1 i j k l h1 h2 h3 h4 h5 h6
  have := hP.hi v; rw [hS, hQ] at this; linarith

lemma Pos.test (hP : Pos D H N m M X d) (a b c e : ℝ) (i j k l : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k)
    (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    m * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ≤ D * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) +
      2 * (a * b * X i j + a * c * X i k + a * e * X i l + b * c * X j k + b * e * X j l +
        c * e * X k l) := by
  obtain ⟨v, hS, hQ⟩ := form_perm hP.symm a b c e i j k l h1 h2 h3 h4 h5 h6
  have := hP.lo v; rw [hS, hQ] at this; exact this

lemma core0 (hP : Pos D H N m M X d) (hg : D + 3 * g = K * (D - g)) (hK1 : 11 / 4 < K) (hK2 : K < 3)
    (hc : M ≤ K * m) (h1 : g ≤ X 0 1) (h2 : g ≤ X 0 2) (h3 : g ≤ X 0 3) (h4 : g ≤ X 1 2)
    (h5 : g ≤ X 1 3) (h6 : g ≤ X 2 3) : ∀ a b, a ≠ b → X a b = g := by
  have hM := hP.sum_le 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hm := hP.test 1 (-1) 0 0 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hm' : m ≤ D - X 0 1 := by linarith
  have hKm := mul_le_mul_of_nonneg_left hm' (by linarith : (0 : ℝ) ≤ K)
  have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h1)
  apply perm_edges (P := fun a b => X a b = g) (fun i j h => by rw [hP.symm j i]; exact h) 0 1 2 3
  all_goals first | decide | (beta_reduce; linarith)

lemma core1 (hP : Pos D H N m M X d) (hg : D + 3 * g = K * (D - g)) (hK1 : 11 / 4 < K) (hK2 : K < 3)
    (hc : M ≤ K * m) (i j k l : Fin 4) (n1 : i ≠ j) (n2 : i ≠ k) (n3 : i ≠ l)
    (n4 : j ≠ k) (n5 : j ≠ l) (n6 : k ≠ l) (h1 : X i j ≤ g) (h2 : g ≤ X i k) (h3 : g ≤ X i l)
    (h4 : g ≤ X j k) (h5 : g ≤ X j l) (h6 : g ≤ X k l) : ∀ a b, a ≠ b → X a b = g := by
  have hM := hP.sum_le i j k l n1 n2 n3 n4 n5 n6
  have hm := hP.test 1 1 (-2) 0 i j k l n1 n2 n3 n4 n5 n6
  have hKm := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ K)
  have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ K - 11 / 4) (sub_nonneg.2 h1)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h2)
  have p4 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h4)
  apply perm_edges (P := fun a b => X a b = g) (fun i j h => by rw [hP.symm j i]; exact h) i j k l
    n1 n2 n3 n4 n5 n6
  all_goals beta_reduce; linarith

lemma core2d (hP : Pos D H N m M X d) (hg : D + 3 * g = K * (D - g)) (hK1 : 11 / 4 < K) (hK2 : K < 3)
    (hc : M ≤ K * m) (i j k l : Fin 4) (n1 : i ≠ j) (n2 : i ≠ k) (n3 : i ≠ l)
    (n4 : j ≠ k) (n5 : j ≠ l) (n6 : k ≠ l) (h1 : X i j ≤ g) (h2 : g ≤ X i k) (h3 : g ≤ X i l)
    (h4 : g ≤ X j k) (h5 : g ≤ X j l) (h6 : X k l ≤ g) : ∀ a b, a ≠ b → X a b = g := by
  have hM := hP.sum_le i j k l n1 n2 n3 n4 n5 n6
  have hm := hP.test 1 1 (-1) (-1) i j k l n1 n2 n3 n4 n5 n6
  have hKm := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ K)
  have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ K - 11 / 4) (sub_nonneg.2 h1)
  have p6 := mul_nonneg (by linarith : (0 : ℝ) ≤ K - 11 / 4) (sub_nonneg.2 h6)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h2)
  have p3 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h3)
  have p4 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h4)
  have p5 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h5)
  apply perm_edges (P := fun a b => X a b = g) (fun i j h => by rw [hP.symm j i]; exact h) i j k l
    n1 n2 n3 n4 n5 n6
  all_goals beta_reduce; linarith

lemma core2a (hP : Pos D H N m M X d) (hg : D + 3 * g = K * (D - g)) (hK1 : 11 / 4 < K) (hK2 : K < 3)
    (hc : M ≤ K * m) (i j k l : Fin 4) (n1 : i ≠ j) (n2 : i ≠ k) (n3 : i ≠ l)
    (n4 : j ≠ k) (n5 : j ≠ l) (n6 : k ≠ l) (h1 : X i j ≤ g) (h2 : X i k ≤ g) (h3 : g ≤ X i l)
    (h4 : g ≤ X j k) (h5 : g ≤ X j l) (h6 : g ≤ X k l) : ∀ a b, a ≠ b → X a b = g := by
  have hM := hP.sum_le i j k l n1 n2 n3 n4 n5 n6
  have hm := hP.test 2 1 1 (-4) i j k l n1 n2 n3 n4 n5 n6
  have hKm := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ K)
  have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ K - 11 / 4) (sub_nonneg.2 h1)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ K - 11 / 4) (sub_nonneg.2 h2)
  have p3 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h3)
  have p5 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h5)
  have p6 := mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 h6)
  have p4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - K) (sub_nonneg.2 h4)
  -- strictness in `11/4 < K` forces the two low entries to be `g`
  have q : (K - 11 / 4) * (g - X i j) + (K - 11 / 4) * (g - X i k) ≤ 0 := by linarith
  have q1 : X i j = g := by
    by_contra hne
    have : 0 < (K - 11 / 4) * (g - X i j) :=
      mul_pos (by linarith) (by rcases h1.lt_or_eq with h | h; · linarith
                                · exact absurd h hne)
    linarith
  have q2 : X i k = g := by
    by_contra hne
    have : 0 < (K - 11 / 4) * (g - X i k) :=
      mul_pos (by linarith) (by rcases h2.lt_or_eq with h | h; · linarith
                                · exact absurd h hne)
    linarith
  rw [q1] at p1 hKm hM
  rw [q2] at p2 hKm hM
  apply perm_edges (P := fun a b => X a b = g) (fun i j h => by rw [hP.symm j i]; exact h) i j k l
    n1 n2 n3 n4 n5 n6
  all_goals first | exact q1 | exact q2 | (beta_reduce; linarith)

/-- every edge is high with entry at least `g`, or not high with entry at most `g` -/
theorem even_core (hP : Pos D H 2 m M X d) (hg : D + 3 * g = K * (D - g)) (hK1 : 11 / 4 < K)
    (hK2 : K < 3) (hc : M ≤ K * m)
    (hX : ∀ i j, i ≠ j → (d i j = 0 ∧ g ≤ X i j) ∨ (1 ≤ d i j ∧ X i j ≤ g)) :
    ∀ a b, a ≠ b → X a b = g := by
  have hsum := hP.sum
  have d01 := hP.d0 0 1 (by decide); have d02 := hP.d0 0 2 (by decide)
  have d03 := hP.d0 0 3 (by decide); have d12 := hP.d0 1 2 (by decide)
  have d13 := hP.d0 1 3 (by decide); have d23 := hP.d0 2 3 (by decide)
  have sw1 : ∀ {i j}, g ≤ X i j → g ≤ X j i := fun h => by rw [hP.symm]; exact h
  have sw2 : ∀ {i j}, X i j ≤ g → X j i ≤ g := fun h => by rw [hP.symm]; exact h
  rcases hX 0 1 (by decide) with ⟨e01, h01⟩ | ⟨e01, h01⟩ <;>
  rcases hX 0 2 (by decide) with ⟨e02, h02⟩ | ⟨e02, h02⟩ <;>
  rcases hX 0 3 (by decide) with ⟨e03, h03⟩ | ⟨e03, h03⟩ <;>
  rcases hX 1 2 (by decide) with ⟨e12, h12⟩ | ⟨e12, h12⟩ <;>
  rcases hX 1 3 (by decide) with ⟨e13, h13⟩ | ⟨e13, h13⟩ <;>
  rcases hX 2 3 (by decide) with ⟨e23, h23⟩ | ⟨e23, h23⟩
  · exact core0 hP hg hK1 hK2 hc h01 h02 h03 h12 h13 h23
  · exact core1 hP hg hK1 hK2 hc 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h23 (by first | exact sw1 h02 | exact sw2 h02) (by first | exact sw1 h12 | exact sw2 h12) (by first | exact sw1 h03 | exact sw2 h03) (by first | exact sw1 h13 | exact sw2 h13) h01
  · exact core1 hP hg hK1 hK2 hc 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h13 (by first | exact sw1 h01 | exact sw2 h01) h12 (by first | exact sw1 h03 | exact sw2 h03) (by first | exact sw1 h23 | exact sw2 h23) h02
  · exact core2a hP hg hK1 hK2 hc 3 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h13 | exact sw2 h13) (by first | exact sw1 h23 | exact sw2 h23) (by first | exact sw1 h03 | exact sw2 h03) h12 (by first | exact sw1 h01 | exact sw2 h01) (by first | exact sw1 h02 | exact sw2 h02)
  · exact core1 hP hg hK1 hK2 hc 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12 (by first | exact sw1 h01 | exact sw2 h01) h13 (by first | exact sw1 h02 | exact sw2 h02) h23 h03
  · exact core2a hP hg hK1 hK2 hc 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h12 | exact sw2 h12) h23 (by first | exact sw1 h02 | exact sw2 h02) h13 (by first | exact sw1 h01 | exact sw2 h01) (by first | exact sw1 h03 | exact sw2 h03)
  · exact core2a hP hg hK1 hK2 hc 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12 h13 (by first | exact sw1 h01 | exact sw2 h01) h23 (by first | exact sw1 h02 | exact sw2 h02) (by first | exact sw1 h03 | exact sw2 h03)
  · exfalso; omega
  · exact core1 hP hg hK1 hK2 hc 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 h01 h02 (by first | exact sw1 h13 | exact sw2 h13) (by first | exact sw1 h23 | exact sw2 h23) h12
  · exact core2a hP hg hK1 hK2 hc 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h03 | exact sw2 h03) (by first | exact sw1 h23 | exact sw2 h23) (by first | exact sw1 h13 | exact sw2 h13) h02 h01 (by first | exact sw1 h12 | exact sw2 h12)
  · exact core2a hP hg hK1 hK2 hc 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h03 | exact sw2 h03) (by first | exact sw1 h13 | exact sw2 h13) (by first | exact sw1 h23 | exact sw2 h23) h01 h02 h12
  · exfalso; omega
  · exact core2d hP hg hK1 hK2 hc 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 h01 h02 (by first | exact sw1 h13 | exact sw2 h13) (by first | exact sw1 h23 | exact sw2 h23) h12
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact core1 hP hg hK1 hK2 hc 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h01 h03 (by first | exact sw1 h12 | exact sw2 h12) h23 h13
  · exact core2a hP hg hK1 hK2 hc 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h02 | exact sw2 h02) h23 (by first | exact sw1 h12 | exact sw2 h12) h03 h01 (by first | exact sw1 h13 | exact sw2 h13)
  · exact core2d hP hg hK1 hK2 hc 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h01 h03 (by first | exact sw1 h12 | exact sw2 h12) h23 h13
  · exfalso; omega
  · exact core2a hP hg hK1 hK2 hc 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h02 | exact sw2 h02) (by first | exact sw1 h12 | exact sw2 h12) h23 h01 h03 h13
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact core2a hP hg hK1 hK2 hc 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h01 h23 (by first | exact sw1 h12 | exact sw2 h12) (by first | exact sw1 h13 | exact sw2 h13)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact core1 hP hg hK1 hK2 hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h03 h12 h13 h23
  · exact core2d hP hg hK1 hK2 hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h03 h12 h13 h23
  · exact core2a hP hg hK1 hK2 hc 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h01 | exact sw2 h01) h13 h12 h03 h02 (by first | exact sw1 h23 | exact sw2 h23)
  · exfalso; omega
  · exact core2a hP hg hK1 hK2 hc 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by first | exact sw1 h01 | exact sw2 h01) h12 h13 h02 h03 h23
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact core2a hP hg hK1 hK2 hc 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h02 h13 h12 (by first | exact sw1 h23 | exact sw2 h23)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact core2a hP hg hK1 hK2 hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h03 h12 h13 h23
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end JacobiStorage
