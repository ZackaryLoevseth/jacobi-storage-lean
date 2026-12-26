module

public import Jacobi.EvenBits

/-! Theorem 1, inputs with `q` bits: the matrices that attain the minimum, in both directions. -/

@[expose] public section

open Matrix

namespace JacobiStorage

lemma sign_mul_self {e : Fin 4 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin 4) : e i * e i = 1 := by
  rcases he i with h | h <;> rw [h] <;> norm_num

lemma spectrum_flip_sub {e : Fin 4 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i j, A i j = e i * e j * B i j) : spectrum ℝ B ⊆ spectrum ℝ A := by
  intro μ hμ
  obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff.1 hμ
  refine mem_spectrum_iff.2 ⟨fun i => e i * v i, fun h0 => hv ?_, ?_⟩
  · funext i
    have h1 : e i * v i = 0 := congrFun h0 i
    have h2 := sign_mul_self he i
    show v i = 0
    linear_combination e i * h1 - v i * h2
  · funext i
    have h1 := congrFun hBv i
    simp only [mulVec, dotProduct, Fin.sum_univ_four, h, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination e i * h1 + e i * B i 0 * v 0 * sign_mul_self he 0 +
      e i * B i 1 * v 1 * sign_mul_self he 1 + e i * B i 2 * v 2 * sign_mul_self he 2 +
      e i * B i 3 * v 3 * sign_mul_self he 3

/-- a diagonal sign conjugation keeps the eigenvalues -/
lemma spectrum_flip {e : Fin 4 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i j, A i j = e i * e j * B i j) : spectrum ℝ A = spectrum ℝ B := by
  refine (spectrum_flip_sub he fun i j => ?_).antisymm (spectrum_flip_sub he h)
  rw [h i j]
  linear_combination (-(B i j) * e j * e j) * sign_mul_self he i - B i j * sign_mul_self he j

lemma roundSig_flip (p : ℕ) {e : Fin 4 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (i j : Fin 4) (x : ℝ) :
    roundSig p (e i * e j * x) = e i * e j * roundSig p x := by
  rcases he i with h | h <;> rcases he j with h' | h' <;> rw [h, h'] <;> simp [roundSig_neg]

/-- a diagonal sign conjugation keeps crossings and their condition number -/
lemma crossing_flip {p : ℕ} {e : Fin 4 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1)
    {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, A i j = e i * e j * B i j) (hB : Crossing p B) :
    Crossing p A ∧ cond A = cond B := by
  have hsB : ∀ i j, B i j = B j i := fun i j => by simpa using hB.posDef.isHermitian.apply j i
  have hsA : ∀ i j, A i j = A j i := fun i j => by rw [h i j, h j i, hsB i j]; ring
  have hdA : ∀ i, A i i = 1 := fun i => by rw [h i i, hB.diag i, mul_one, sign_mul_self he i]
  have hone : ∀ i j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j =
      e i * e j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one, sign_mul_self he i]
    · rw [Matrix.one_apply_ne hij, mul_zero]
  have hst : ∀ i j, store p A i j = e i * e j * store p B i j := fun i j => by
    simp only [store, Matrix.map_apply]; rw [h i j, roundSig_flip p he]
  have h1 : spectrum ℝ (1 - A) = spectrum ℝ (1 - B) := spectrum_flip he fun i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply, h i j]; linear_combination hone i j
  have h2 : spectrum ℝ (1 - store p A) = spectrum ℝ (1 - store p B) := spectrum_flip he fun i j => by
    rw [Matrix.sub_apply, Matrix.sub_apply, hst i j]; linear_combination hone i j
  refine ⟨⟨?_, hdA, by rw [h1]; exact hB.conv, by rw [h2]; exact hB.div⟩, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of hsA) fun w hw => ?_
    have h3 : (fun i => e i * w i) ≠ 0 := fun h0 => hw (by
      funext i
      have h4 : e i * w i = 0 := congrFun h0 i
      show w i = 0
      linear_combination e i * h4 - w i * sign_mul_self he i)
    have h5 := hB.posDef.dotProduct_mulVec_pos h3
    rw [star_trivial, dot_mulVec hsB hB.diag, S_flip he] at h5
    rw [star_trivial, dot_mulVec hsA hdA, (Q_congr (x := A) (fun i j _ => h i j) w).trans (Q_flip B e w)]
    exact h5
  · unfold cond; rw [spectrum_flip he h]

/-- **Theorem 1 for inputs with `q` bits, the matrices that attain the minimum.**  A matrix is a
crossing with `q`-bit entries and least condition number exactly if it has unit diagonal and all its
off-diagonal entries equal `gridEntry p q` up to a diagonal sign conjugation. -/
theorem even_precision_bits_iff {p q : ℕ} (hp : Even p) (h4 : 4 ≤ p) (hq : p + 3 ≤ q)
    (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (Crossing p A ∧ HasBits q A ∧
        cond A = (1 + 3 * gridEntry p q) / (1 - gridEntry p q)) ↔
      (∀ i, A i i = 1) ∧ ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
        ∀ i j, i ≠ j → A i j = e i * e j * gridEntry p q := by
  obtain ⟨⟨⟨B, ⟨hB, hbB⟩, hcB⟩, -⟩, huniq⟩ := even_precision_bits hp h4 hq
  constructor
  · rintro ⟨hA, hb, hc⟩; exact ⟨hA.diag, huniq A hA hb hc⟩
  · rintro ⟨hd, e, he, hAe⟩
    obtain ⟨f, hf, hBf⟩ := huniq B hB hbB hcB
    have hef : ∀ i, e i * f i = 1 ∨ e i * f i = -1 := fun i => by
      rcases he i with h | h <;> rcases hf i with h' | h' <;> rw [h, h'] <;> norm_num
    have h : ∀ i j, A i j = (fun i => e i * f i) i * (fun i => e i * f i) j * B i j := fun i j => by
      by_cases hij : i = j
      · subst hij; rw [hd i, hB.diag i, mul_one]; exact (sign_mul_self hef i).symm
      · rw [hAe i j hij, hBf i j hij]
        linear_combination (-(e i * e j * gridEntry p q) * f j * f j) * sign_mul_self hf i -
          e i * e j * gridEntry p q * sign_mul_self hf j
    obtain ⟨h1, h2⟩ := crossing_flip hef h hB
    exact ⟨h1, fun i j => by rw [h i j, roundSig_flip q hef, hbB i j], h2.trans hcB⟩

end JacobiStorage
