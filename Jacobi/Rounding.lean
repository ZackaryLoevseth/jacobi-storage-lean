module

public import Jacobi.Basic

/-!
What the proof uses about rounding.  Entries `a` are looked at as `D * a` with `D = 2 ^ (p + 1)`.
-/

@[expose] public section

namespace JacobiStorage

lemma roundEven_err (t : ℝ) : |(roundEven t : ℝ) - t| ≤ 1 / 2 := by
  have h1 := Int.fract_add_floor t
  have h2 := Int.fract_nonneg t
  have h3 := Int.fract_lt_one t
  unfold roundEven
  split_ifs with h h' h'' <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

lemma roundEven_of_lt {t : ℝ} {n : ℤ} (h : |t - n| < 1 / 2) : roundEven t = n := by
  have h1 := roundEven_err t
  have h2 : |((roundEven t - n : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(roundEven t : ℝ) - n| = |((roundEven t : ℝ) - t) + (t - n)| := by ring_nf
      _ ≤ |(roundEven t : ℝ) - t| + |t - n| := abs_add_le _ _
      _ < 1 := by linarith
  have h3 : |roundEven t - n| < 1 := by exact_mod_cast h2
  have := Int.abs_lt_one_iff.1 h3
  omega

lemma roundEven_int (n : ℤ) : roundEven n = n := roundEven_of_lt (by simp)

/-- half above an even number goes down to it -/
lemma roundEven_half_even {n : ℤ} (hn : Even n) : roundEven ((n : ℝ) + 1 / 2) = n := by
  have hf : ⌊(n : ℝ) + 1 / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have hr : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by
    have := Int.fract_add_floor ((n : ℝ) + 1 / 2); rw [hf] at this; linarith
  unfold roundEven; rw [hf, hr]; simp [hn]

/-- half above an odd number goes up to the next one -/
lemma roundEven_half_odd {n : ℤ} (hn : ¬ Even n) : roundEven ((n : ℝ) + 1 / 2) = n + 1 := by
  have hf : ⌊(n : ℝ) + 1 / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have hr : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by
    have := Int.fract_add_floor ((n : ℝ) + 1 / 2); rw [hf] at this; linarith
  unfold roundEven; rw [hf, hr]; simp [hn]

lemma roundEven_neg (t : ℝ) : roundEven (-t) = -roundEven t := by
  rcases lt_trichotomy (Int.fract t) (1 / 2) with h | h | h
  · have h1 : roundEven t = ⌊t⌋ := by unfold roundEven; rw [if_pos h]
    rw [h1]; apply roundEven_of_lt
    have h2 := Int.fract_add_floor t
    have h3 := Int.fract_nonneg t
    push_cast; rw [abs_lt]; constructor <;> linarith
  · have h2 := Int.fract_add_floor t
    have h3 : t = (⌊t⌋ : ℝ) + 1 / 2 := by linarith
    have h4 : -t = ((-⌊t⌋ - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    by_cases he : Even ⌊t⌋
    · have h5 : roundEven t = ⌊t⌋ := by
        conv_lhs => rw [h3]
        exact roundEven_half_even he
      have h6 : ¬ Even (-⌊t⌋ - 1) := by
        rw [Int.even_sub]; simp [he]
      rw [h4, roundEven_half_odd h6, h5]; ring
    · have h5 : roundEven t = ⌊t⌋ + 1 := by
        conv_lhs => rw [h3]
        exact roundEven_half_odd he
      have h6 : Even (-⌊t⌋ - 1) := by
        rw [Int.even_sub]; simp [he]
      rw [h4, roundEven_half_even h6, h5]; ring
  · have h1 : roundEven t = ⌊t⌋ + 1 := by
      unfold roundEven; rw [if_neg (not_lt.2 h.le), if_pos h]
    rw [h1]; apply roundEven_of_lt
    have h2 := Int.fract_add_floor t
    have h3 := Int.fract_lt_one t
    push_cast; rw [abs_lt]; constructor <;> linarith

lemma roundEven_le {t : ℝ} {n : ℤ} (h : t ≤ n) : roundEven t ≤ n := by
  rcases h.eq_or_lt with h | h
  · rw [h, roundEven_int]
  · have h1 := (abs_le.1 (roundEven_err t)).2
    have h2 : (roundEven t : ℝ) < n + 1 := by linarith
    have h3 : roundEven t < n + 1 := by exact_mod_cast h2
    omega

lemma roundEven_abs_le {t : ℝ} {n : ℤ} (h : |t| ≤ n) : |roundEven t| ≤ n := by
  rw [abs_le] at h ⊢
  refine ⟨?_, roundEven_le h.2⟩
  have : roundEven (-t) ≤ n := roundEven_le (by linarith)
  rw [roundEven_neg] at this; omega

/-! ### Numbers with `p` significant bits -/

lemma roundSig_zero (p : ℕ) : roundSig p 0 = 0 := by
  have : roundEven 0 = 0 := by exact_mod_cast roundEven_int 0
  simp [roundSig, this]

lemma roundSig_neg (p : ℕ) (a : ℝ) : roundSig p (-a) = -roundSig p a := by
  unfold roundSig; rw [abs_neg, neg_div, roundEven_neg]; push_cast; ring

/-- the error and the size of a rounded number below `2 ^ k` -/
lemma roundSig_bound (p : ℕ) {a : ℝ} {k : ℤ} (h : |a| < (2 : ℝ) ^ k) :
    |roundSig p a - a| ≤ (2 : ℝ) ^ (k - p) / 2 ∧ |roundSig p a| ≤ (2 : ℝ) ^ k := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [roundSig_zero]; simp; constructor <;> positivity
  have hpos : 0 < |a| := abs_pos.2 ha
  set e := Int.log 2 |a| with he
  have hlt : e < k := (Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) one_lt_two hpos).1 (by exact_mod_cast h)
  have hup : |a| < (2 : ℝ) ^ (e + 1) := by
    exact_mod_cast (Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) one_lt_two hpos).2 (by omega : e < e + 1)
  set u : ℝ := (2 : ℝ) ^ (e + 1 - (p : ℤ)) with hu
  have hu0 : 0 < u := by positivity
  have hR : roundSig p a = (roundEven (a / u) : ℝ) * u := by unfold roundSig; rw [← he, ← hu]
  have hule : u ≤ (2 : ℝ) ^ (k - p) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  constructor
  · have h1 := roundEven_err (a / u)
    have h2 : roundSig p a - a = ((roundEven (a / u) : ℝ) - a / u) * u := by
      rw [hR]; field_simp
    rw [h2, abs_mul, abs_of_pos hu0]
    nlinarith
  · have h1 : |a / u| ≤ ((2 ^ p : ℤ) : ℝ) := by
      rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
      have : ((2 ^ p : ℤ) : ℝ) * u = (2 : ℝ) ^ (e + 1) := by
        rw [hu]; push_cast
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
      rw [this]; exact hup.le
    have h2 := roundEven_abs_le h1
    have h3 : |(roundEven (a / u) : ℝ)| ≤ (2 : ℝ) ^ p := by exact_mod_cast h2
    rw [hR, abs_mul, abs_of_pos hu0]
    calc |(roundEven (a / u) : ℝ)| * u ≤ (2 : ℝ) ^ p * u := by gcongr
      _ = (2 : ℝ) ^ (e + 1) := by
        rw [hu, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- between 1/4 and 1/2 the numbers with `q` bits are the multiples of `2 ^ (-1 - q)` -/
lemma roundSig_mid (q : ℕ) {a : ℝ} (h1 : 1 / 4 ≤ a) (h2 : a < 1 / 2) :
    roundSig q a = (roundEven (2 ^ (q + 1) * a) : ℝ) / 2 ^ (q + 1) := by
  have hpos : 0 < a := by linarith
  have hlog : Int.log 2 |a| = -2 := by
    rw [abs_of_pos hpos]
    apply le_antisymm
    · have : Int.log 2 a < -1 := (Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) one_lt_two hpos).1
        (by norm_num; linarith)
      omega
    · exact (Int.zpow_le_iff_le_log (R := ℝ) (b := 2) one_lt_two hpos).1 (by norm_num; linarith)
  have hu : (2 : ℝ) ^ ((-2 : ℤ) + 1 - (q : ℤ)) = 1 / 2 ^ (q + 1) := by
    rw [show (-2 : ℤ) + 1 - (q : ℤ) = -((q + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  unfold roundSig; rw [hlog, hu]
  rw [show a / (1 / 2 ^ (q + 1)) = 2 ^ (q + 1) * a by field_simp]; ring

lemma roundSig_one {p : ℕ} (hp : 1 ≤ p) : roundSig p 1 = 1 := by
  have hlog : Int.log 2 |(1 : ℝ)| = 0 := by simp
  unfold roundSig; rw [hlog]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hu : (2 : ℝ) ^ ((0 : ℤ) + 1 - ((1 + k : ℕ) : ℤ)) = 1 / 2 ^ k := by
    rw [show (0 : ℤ) + 1 - ((1 + k : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  rw [hu, show (1 : ℝ) / (1 / 2 ^ k) = ((2 ^ k : ℤ) : ℝ) by push_cast; field_simp, roundEven_int]
  push_cast; field_simp

end JacobiStorage
