module

public import Jacobi

/-!
# The proofs of the statements in `Challenge.lean`

The statements are the same.  The proofs come from the library `Jacobi`; `README.md` says where to
find each step of the paper.
-/

@[expose] public section

open Matrix

namespace JacobiStorage

theorem theorem_1 {p : ℕ} (hp : Even p) (h4 : 4 ≤ p) :
    kappaInf p = 3 - 6 / (2 ^ (p + 3) + 1) ∧
      ∀ A, Crossing p A → 3 - 6 / (2 ^ (p + 3) + 1) < cond A :=
  ⟨kappaInf_even hp h4, (even_precision hp h4).2⟩

theorem theorem_1_bits {p q : ℕ} (hp : Even p) (h4 : 4 ≤ p) (hq : p + 3 ≤ q) :
    IsLeast (cond '' {A | Crossing p A ∧ HasBits q A})
        ((1 + 3 * gridEntry p q) / (1 - gridEntry p q)) ∧
      ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
        (Crossing p A ∧ HasBits q A ∧
            cond A = (1 + 3 * gridEntry p q) / (1 - gridEntry p q)) ↔
          (∀ i, A i i = 1) ∧ ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
            ∀ i j, i ≠ j → A i j = e i * e j * gridEntry p q :=
  ⟨(even_precision_bits hp h4 hq).1, even_precision_bits_iff hp h4 hq⟩

theorem theorem_2 {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) :
    3 - (3 - 3 / √2) / (2 ^ (p + 1) - 3 / 4) ≤ kappaInf p ∧
      kappaInf p ≤ 3 - (3 - 3 / √2) / 2 ^ (p + 1) + 5 / (2 ^ (p + 1)) ^ 2 :=
  odd_precision hp h5

theorem theorem_2_pattern {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Crossing p A) (hc : cond A < 3 - 3 / (4 * 2 ^ (p + 1) - 1)) :
    ∃ H : ℤ, 3 * H = 2 ^ (p + 1) + 2 ∧ ∃ e : Fin 4 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        roundSig p (A i j) = e i * e j * (H / 2 ^ (p + 1)) ∧
        roundSig p (A i k) = e i * e k * (H / 2 ^ (p + 1)) ∧
        roundSig p (A i l) = e i * e l * ((H - 1) / 2 ^ (p + 1)) ∧
        roundSig p (A j k) = e j * e k * (H / 2 ^ (p + 1)) ∧
        roundSig p (A j l) = e j * e l * ((H - 1) / 2 ^ (p + 1)) ∧
        roundSig p (A k l) = e k * e l * ((H - 2) / 2 ^ (p + 1)) :=
  odd_pattern hp h5 hA hc

end JacobiStorage
