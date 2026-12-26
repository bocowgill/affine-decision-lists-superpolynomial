module

public import AffineSuperpolynomial.Weights

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset
open scoped BigOperators

def coin (k : ℕ) := pow2 (-(8*(k:ℝ)))

lemma coin_pos (k : ℕ) : 0 < coin k := pow2_pos _

lemma coin_small {k : ℕ} (hk : 1 ≤ k) : coin k ≤ 1/2 := by
  rw [← show pow2 (-1) = (1:ℝ)/2 by rw [pow2_neg]; norm_num [pow2, Real.rpow_one]]
  apply pow2_mono
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma power_growth (k : ℕ) : (k : ℝ) + 1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : (0:ℝ) ≤ k := by positivity
    linarith

lemma big_k {k : ℕ} (hk : 8 ≤ k) : 64*(k:ℝ) ≤ pow2 (3*(k:ℝ)) := by
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  rw [show 3*(k:ℝ) = k + 2*k by ring, pow2_add, pow2_nat]
  have h64 := pow2_mono (show (6:ℝ) ≤ 2*(k:ℝ) by linarith)
  norm_num [pow2] at h64
  have h := power_growth k
  calc
    _ ≤ (2:ℝ)^k * 64 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [pow2] using h64) (by positivity)

section

variable {Y : Type*} [Fintype Y] [Nonempty Y]

def logMix (k : ℕ) (y₀ : Y) (a : ℝ) (f : Y → ℝ) : ℝ :=
  (1-coin k)*avg (fun y => Real.log (f y) - Real.log a) +
    coin k * (Real.log (f y₀) - Real.log a)

lemma forced_log {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ pow2 v * a) :
    Real.log b - Real.log a ≤ v * Real.log 2 := by
  have hh := Real.log_le_log hb h
  rw [Real.log_mul (pow2_pos _).ne' ha.ne', log_pow2] at hh
  linarith

/-- Scale at or above the selected scale. The mean bound and the forced
bound charge precisely the same overlapping prefix weight. -/
lemma drift_nonpos {k : ℕ} (hk : 8 ≤ k) {a e v : ℝ} (ha : 0 < a)
    (he : 0 ≤ e) (hv : v ≤ 4*k) {f : Y → ℝ} (hf : ∀ y, 0 < f y) (y₀ : Y)
    (hm : avg f ≤ a-e/4) (hs : f y₀ ≤ a+pow2 v*e) :
    logMix k y₀ a f ≤ 0 := by
  have hd := coin_small (show 1 ≤ k by omega)
  have hnon := (coin_pos k).le
  have hu : avg (fun y => Real.log (f y) - Real.log a) ≤ -(e/a)/4 := by
    apply (mean_log_change ha hf).trans
    apply (sub_le_iff_le_add).2
    have h := div_le_div_of_nonneg_right hm ha.le
    rw [sub_div, div_self ha.ne'] at h
    convert h using 1; ring
  have hforce : Real.log (f y₀) - Real.log a ≤ pow2 v*(e/a) := by
    rw [← Real.log_div (hf y₀).ne' ha.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos (hf y₀) ha)).trans
    apply (sub_le_iff_le_add).2
    have h := div_le_div_of_nonneg_right hs ha.le
    rw [add_div, div_self ha.ne'] at h
    convert h using 1; ring
  have hp : coin k * pow2 v ≤ 1/8 := by
    rw [coin, ← pow2_add, ← show pow2 (-3) = (1:ℝ)/8 by
      rw [pow2_neg, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, pow2_nat]; norm_num]
    have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
    apply pow2_mono
    linarith
  have hh := add_le_add (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-coin k by linarith))
    (mul_le_mul_of_nonneg_left hforce hnon)
  unfold logMix
  apply hh.trans
  have hea : 0 ≤ e/a := div_nonneg he ha.le
  nlinarith [mul_le_mul_of_nonneg_right hp hea,
    mul_le_mul_of_nonneg_right (show coin k ≤ 1/2 from hd) hea]

lemma drift_below {k : ℕ} {a v : ℝ} (hk : 8 ≤ k) (ha : 0 < a) (hv : 0 ≤ v)
    {f : Y → ℝ} (hf : ∀ y, 0 < f y) (y₀ : Y)
    (hm : avg f ≤ a) (hs : f y₀ ≤ pow2 v*a) :
    logMix k y₀ a f ≤ coin k*v := by
  have hd := coin_small (show 1 ≤ k by omega)
  have hu : avg (fun y => Real.log (f y) - Real.log a) ≤ 0 :=
    (mean_log_change ha hf).trans (by
      have h := (div_le_iff₀ ha).2 (show avg f ≤ 1*a by simpa using hm)
      linarith)
  have hl := forced_log ha (hf y₀) hs
  have hl1 := Real.log_two_lt_d9.le
  have hlv : Real.log (f y₀) - Real.log a ≤ v := hl.trans (by nlinarith)
  unfold logMix
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-coin k by linarith)
  have h2 := mul_le_mul_of_nonneg_left hlv (coin_pos k).le
  linarith

lemma drift_selected {k : ℕ} (hk : 8 ≤ k) {a e : ℝ} (ha : 0 < a)
    (he : 0 ≤ e) {f : Y → ℝ} (hf : ∀ y, 0 < f y) (y₀ : Y)
    (hm : avg f ≤ a-e/4)
    (hs : f y₀ ≤ pow2 (-(k:ℝ))*a + pow2 (4*(k:ℝ))*e)
    (hglobal : f y₀ ≤ pow2 (4*(k:ℝ))*a) :
    logMix k y₀ a f ≤ -(coin k*(k:ℝ)/4) := by
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hhalf := coin_small (show 1 ≤ k by omega)
  have hδ := (coin_pos k).le
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hu : avg (fun y => Real.log (f y) - Real.log a) ≤ -(e/a)/4 := by
    apply (mean_log_change ha hf).trans
    have h := div_le_div_of_nonneg_right hm ha.le
    rw [sub_div, div_self ha.ne'] at h
    linarith [show (e/4)/a = e/a/4 by ring]
  by_cases hh : e ≤ pow2 (-(5*(k:ℝ)))*a
  · have hforce : f y₀ ≤ pow2 (1-(k:ℝ))*a := by
      calc
        _ ≤ _ := hs
        _ ≤ pow2 (-(k:ℝ))*a + pow2 (4*(k:ℝ))*(pow2 (-(5*(k:ℝ)))*a) :=
          add_le_add (le_refl (pow2 (-(k:ℝ))*a))
            (mul_le_mul_of_nonneg_left hh (pow2_pos (4*(k:ℝ))).le)
        _ = _ := by
          rw [← mul_assoc, ← pow2_add, show 4*(k:ℝ)+ -(5*(k:ℝ)) = -(k:ℝ) by ring]
          rw [sub_eq_add_neg, pow2_add, show pow2 1 = 2 by simp [pow2, Real.rpow_one]]
          ring
    have hfl := forced_log ha (hf y₀) hforce
    have hfl' : Real.log (f y₀) - Real.log a ≤ -(k:ℝ)/4 := by
      nlinarith [mul_le_mul_of_nonpos_left hlog (show 1-(k:ℝ) ≤ 0 by linarith)]
    unfold logMix
    have h1 := mul_le_mul_of_nonneg_left (hu.trans (by
      have := div_nonneg he ha.le
      linarith : -(e/a)/4 ≤ 0)) (show 0 ≤ 1-coin k by linarith)
    have h2 := mul_le_mul_of_nonneg_left hfl' hδ
    linarith [show coin k * (-(k:ℝ)/4) = -(coin k*(k:ℝ)/4) by ring]
  · have hratio : pow2 (-(5*(k:ℝ))) ≤ e/a :=
      (le_div_iff₀ ha).2 (le_of_not_ge hh)
    have hfl := forced_log ha (hf y₀) hglobal
    have hum : avg (fun y => Real.log (f y) - Real.log a) ≤
        -pow2 (-(5*(k:ℝ)))/4 := hu.trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hum
      (show 0 ≤ 1-coin k by linarith)
    have h2 := mul_le_mul_of_nonneg_left (hfl.trans
      (mul_le_of_le_one_right (by positivity) hlog')) hδ
    have h3 : -(1-coin k)*(pow2 (-(5*(k:ℝ))))/4 ≤ -pow2 (-(5*(k:ℝ)))/8 := by
      nlinarith [mul_le_mul_of_nonneg_right hhalf (pow2_pos (-(5*(k:ℝ)))).le]
    have hb : 64*(k:ℝ)*coin k ≤ pow2 (-(5*(k:ℝ))) := by
      calc
        _ ≤ pow2 (3*(k:ℝ))*coin k :=
          mul_le_mul_of_nonneg_right (big_k hk) hδ
        _ = _ := by rw [coin, ← pow2_add]; congr 1; ring
    unfold logMix
    nlinarith

end

lemma scale_damage (j : ℕ) :
    ∑ u ∈ range j, (256:ℝ)^u * 2^(j-u) ≤ (256:ℝ)^j / 64 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ]
    have he : ∑ u ∈ range j, (256:ℝ)^u * 2^(j+1-u) =
        2 * ∑ u ∈ range j, (256:ℝ)^u * 2^(j-u) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro u hu
      rw [show j+1-u = j-u+1 by have := mem_range.1 hu; omega, pow_succ]
      ring
    rw [he, show j+1-j=1 by omega, pow_one, pow_succ]
    have hp : (0:ℝ) ≤ 256^j := by positivity
    linarith

/-- If the selected scale pays a quarter and smaller scales cost at most a
geometric increase, the combined logarithmic potential decreases. -/
lemma combine_drift {K j : ℕ} (hj : j < K) {c : ℝ} (hc : 0 < c)
    (f : ℕ → ℝ)
    (hb : ∀ u < j, f u ≤ 4*c*2^(j-u))
    (he : f j ≤ -c/4)
    (ha : ∀ u, j < u → u < K → f u ≤ 0) :
    ∑ u ∈ range K, (256:ℝ)^u * f u ≤ -c/8 := by
  have hbound (u : ℕ) (hu : u ∈ range K) :
      (256:ℝ)^u * f u ≤
      (if u < j then 4*c*((256:ℝ)^u*2^(j-u)) else
        if u = j then (256:ℝ)^j*(-c/4) else 0) := by
    split
    · rename_i hh
      simpa only [mul_left_comm, mul_assoc, mul_comm] using
        mul_le_mul_of_nonneg_left (hb u hh) (show 0 ≤ (256:ℝ)^u by positivity)
    · split
      · subst u
        exact mul_le_mul_of_nonneg_left he (by positivity)
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (ha u (by omega) (mem_range.1 hu))
  have hf := Finset.sum_le_sum hbound
  have hsplit :
      (∑ u ∈ range K, if u < j then 4*c*((256:ℝ)^u*2^(j-u)) else
          if u = j then (256:ℝ)^j*(-c/4) else 0) =
      4*c*(∑ u ∈ range j, (256:ℝ)^u * 2^(j-u)) + (256:ℝ)^j*(-c/4) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (s := range K) (p := fun u => u < j)]
    congr 1
    · have hset : (range K).filter (fun u => u < j) = range j := by
        ext u
        simp [Finset.mem_range, and_iff_right_of_imp (fun h : u < j => h.trans hj)]
      rw [hset]
      apply sum_congr rfl
      intro u hu
      simp [mem_range.1 hu]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro u hu hne
        simp_all
      · simp [hj]
  rw [hsplit] at hf
  have hdamage := mul_le_mul_of_nonneg_left (scale_damage j) (show 0 ≤ 4*c by positivity)
  have hp : (1:ℝ) ≤ 256^j := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hp hc.le]

end AffineSuperpolynomial
