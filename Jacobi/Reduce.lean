module

public import Jacobi.Rounding

/-!
The reduction lemma: a crossing with condition number below 3 has, after a diagonal sign
conjugation, positive entries that round to `H - d` with small deficits `d`.
Everything is scaled by `D = 2 ^ (p + 1)`.
-/

@[expose] public section

namespace JacobiStorage

/-- A crossing after scaling and sign conjugation.  `m`, `M` are bounds of the quadratic form. -/
structure Pos (D : ℝ) (H N : ℤ) (m M : ℝ) (X : Fin 4 → Fin 4 → ℝ) (d : Fin 4 → Fin 4 → ℤ) : Prop where
  symm : ∀ i j, X i j = X j i
  dsymm : ∀ i j, d i j = d j i
  lo : ∀ v, m * S v ≤ D * S v + Q X v
  hi : ∀ v, D * S v + Q X v ≤ M * S v
  top : ∃ v, 0 < S v ∧ D * S v < Q (fun i j => (H : ℝ) - d i j) v
  rnd : ∀ i j, i ≠ j → roundEven (X i j) = H - d i j
  d0 : ∀ i j, i ≠ j → 0 ≤ d i j
  sum : d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3 ≤ N
  mlow : (2 * D - 3 / 2) / 3 < m
  Mlow : 2 * D - 3 / 2 < M
  cond3 : M < 3 * m

lemma forall_edges {P : Fin 4 → Fin 4 → Prop} (hs : ∀ i j, P i j → P j i)
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ i j, i ≠ j → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply hs; assumption)

lemma Q_flip (x : Fin 4 → Fin 4 → ℝ) (e v : Fin 4 → ℝ) :
    Q (fun i j => e i * e j * x i j) v = Q x (fun i => e i * v i) := by
  unfold Q; ring

lemma S_flip {e : Fin 4 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (v : Fin 4 → ℝ) :
    S (fun i => e i * v i) = S v := by
  have h : ∀ i, e i ^ 2 = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  unfold S; simp only [mul_pow, h, one_mul]

/-- errors of size `c` change the form by at most `3 c |v|²` -/
lemma Q_err {x y : Fin 4 → Fin 4 → ℝ} {c : ℝ} (h : ∀ i j, i ≠ j → |y i j - x i j| ≤ c)
    (v : Fin 4 → ℝ) : |Q y v - Q x v| ≤ 3 * c * S v := by
  have key : ∀ i j, i ≠ j → |2 * ((y i j - x i j) * (v i * v j))| ≤ c * (v i ^ 2 + v j ^ 2) := by
    intro i j hij
    rw [abs_mul, abs_mul, abs_two]
    have h1 : 2 * |v i * v j| ≤ v i ^ 2 + v j ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have h2 := h i j hij
    have h3 : 0 ≤ |v i * v j| := abs_nonneg _
    nlinarith [abs_nonneg (y i j - x i j)]
  have a := abs_le.1 (key 0 1 (by decide))
  have b := abs_le.1 (key 0 2 (by decide))
  have c' := abs_le.1 (key 0 3 (by decide))
  have d := abs_le.1 (key 1 2 (by decide))
  have e := abs_le.1 (key 1 3 (by decide))
  have f := abs_le.1 (key 2 3 (by decide))
  rw [abs_le]; unfold Q S
  constructor <;> linarith [a.1, a.2, b.1, b.2, c'.1, c'.2, d.1, d.2, e.1, e.2, f.1, f.2]

/-- a form value above `D` forces large entries -/
lemma sq_sum_of_top {y : Fin 4 → Fin 4 → ℝ} {D : ℝ} (hD : 0 < D) {v : Fin 4 → ℝ} (hv : 0 < S v)
    (h : D * S v < Q y v) :
    2 * D ^ 2 < 3 * (y 0 1 ^ 2 + y 0 2 ^ 2 + y 0 3 ^ 2 + y 1 2 ^ 2 + y 1 3 ^ 2 + y 2 3 ^ 2) := by
  set P := (v 0 * v 1) ^ 2 + (v 0 * v 2) ^ 2 + (v 0 * v 3) ^ 2 + (v 1 * v 2) ^ 2 + (v 1 * v 3) ^ 2 +
    (v 2 * v 3) ^ 2 with hP
  set Y := y 0 1 ^ 2 + y 0 2 ^ 2 + y 0 3 ^ 2 + y 1 2 ^ 2 + y 1 3 ^ 2 + y 2 3 ^ 2 with hY
  have h1 : 8 * P ≤ 3 * S v ^ 2 := by
    rw [hP]; unfold S
    nlinarith [sq_nonneg (v 0 ^ 2 - v 1 ^ 2), sq_nonneg (v 0 ^ 2 - v 2 ^ 2),
      sq_nonneg (v 0 ^ 2 - v 3 ^ 2), sq_nonneg (v 1 ^ 2 - v 2 ^ 2), sq_nonneg (v 1 ^ 2 - v 3 ^ 2),
      sq_nonneg (v 2 ^ 2 - v 3 ^ 2)]
  have h2 : 0 ≤ 9 * S v ^ 2 * Y - 12 * S v * D * Q y v + 16 * D ^ 2 * P := by
    have : 9 * S v ^ 2 * Y - 12 * S v * D * Q y v + 16 * D ^ 2 * P =
        (3 * S v * y 0 1 - 4 * D * (v 0 * v 1)) ^ 2 + (3 * S v * y 0 2 - 4 * D * (v 0 * v 2)) ^ 2 +
        (3 * S v * y 0 3 - 4 * D * (v 0 * v 3)) ^ 2 + (3 * S v * y 1 2 - 4 * D * (v 1 * v 2)) ^ 2 +
        (3 * S v * y 1 3 - 4 * D * (v 1 * v 3)) ^ 2 +
        (3 * S v * y 2 3 - 4 * D * (v 2 * v 3)) ^ 2 := by
      rw [hY, hP]; unfold Q; ring
    rw [this]; positivity
  have h3 : 12 * S v * D * (D * S v) < 12 * S v * D * Q y v := by
    apply mul_lt_mul_of_pos_left h; positivity
  have h4 : 16 * D ^ 2 * P ≤ 2 * D ^ 2 * (3 * S v ^ 2) := by nlinarith [sq_nonneg D]
  have h5 : S v ^ 2 * (2 * D ^ 2) < S v ^ 2 * (3 * Y) := by nlinarith
  exact lt_of_mul_lt_mul_left h5 (by positivity)

/-- the test vectors `e i ± e j` -/
lemma abs_entry_le {D m : ℝ} {x : Fin 4 → Fin 4 → ℝ} (hs : ∀ i j, x i j = x j i)
    (lo : ∀ v, m * S v ≤ D * S v + Q x v) : ∀ i j, i ≠ j → |x i j| ≤ D - m := by
  refine forall_edges (P := fun i j => |x i j| ≤ D - m) (fun i j h => by rw [hs j i]; exact h) ?_ ?_ ?_ ?_ ?_ ?_
  · have a := lo ![1, 1, 0, 0]; have b := lo ![1, -1, 0, 0]
    simp [S, Q] at a b; rw [abs_le]; constructor <;> linarith
  · have a := lo ![1, 0, 1, 0]; have b := lo ![1, 0, -1, 0]
    simp [S, Q] at a b; rw [abs_le]; constructor <;> linarith
  · have a := lo ![1, 0, 0, 1]; have b := lo ![1, 0, 0, -1]
    simp [S, Q] at a b; rw [abs_le]; constructor <;> linarith
  · have a := lo ![0, 1, 1, 0]; have b := lo ![0, 1, -1, 0]
    simp [S, Q] at a b; rw [abs_le]; constructor <;> linarith
  · have a := lo ![0, 1, 0, 1]; have b := lo ![0, 1, 0, -1]
    simp [S, Q] at a b; rw [abs_le]; constructor <;> linarith
  · have a := lo ![0, 0, 1, 1]; have b := lo ![0, 0, 1, -1]
    simp [S, Q] at a b; rw [abs_le]; constructor <;> linarith

/-- the vector with entries `1, a, b` on a triangle -/
lemma triangle {D m : ℝ} {x : Fin 4 → Fin 4 → ℝ} (hs : ∀ i j, x i j = x j i)
    (lo : ∀ v, m * S v ≤ D * S v + Q x v) (a b : ℝ) : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    m * (1 + a ^ 2 + b ^ 2) ≤ D * (1 + a ^ 2 + b ^ 2) + 2 * (a * x i j + b * x i k + a * b * x j k) := by
  intro i j k hij hik hjk
  have h := lo (fun l => if l = i then 1 else if l = j then a else if l = k then b else 0)
  have h10 := hs 1 0; have h20 := hs 2 0; have h30 := hs 3 0
  have h21 := hs 2 1; have h31 := hs 3 1; have h32 := hs 3 2
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals fin_cases k <;> first | exact absurd rfl hik | exact absurd rfl hjk | skip
  all_goals
    simp [S, Q] at h ⊢
    try simp only [h10, h20, h30, h21, h31, h32]
    linarith

end JacobiStorage
