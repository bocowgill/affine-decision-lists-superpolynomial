module

public import Mathlib

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset
open scoped BigOperators

def pow2 (x : ℝ) : ℝ := (2 : ℝ) ^ x

lemma pow2_pos (x : ℝ) : 0 < pow2 x := Real.rpow_pos_of_pos (by norm_num) _

lemma pow2_mono : Monotone pow2 := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

@[simp] lemma pow2_zero : pow2 0 = 1 := Real.rpow_zero _

@[simp] lemma pow2_nat (n : ℕ) : pow2 n = (2 : ℝ)^n := Real.rpow_natCast _ _

lemma pow2_add (x y : ℝ) : pow2 (x+y) = pow2 x * pow2 y :=
  Real.rpow_add (by norm_num) _ _

lemma pow2_neg (x : ℝ) : pow2 (-x) = (pow2 x)⁻¹ := Real.rpow_neg (by norm_num) _

lemma pow2_sub (x y : ℝ) : pow2 (x-y) = pow2 x / pow2 y := by
  rw [sub_eq_add_neg, pow2_add, pow2_neg, div_eq_mul_inv]

lemma log_pow2 (x : ℝ) : Real.log (pow2 x) = x * Real.log 2 :=
  Real.log_rpow (by norm_num) _

def scale (j : ℕ) : ℝ := 2^j * 2

lemma scale_ge_two (j : ℕ) : 2 ≤ scale j := by
  have h : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  unfold scale
  linarith

lemma scale_pos (j : ℕ) : 0 < scale j := (by norm_num : (0:ℝ)<2).trans_le (scale_ge_two j)

lemma scale_succ (j : ℕ) : scale (j+1) = 2 * scale j := by
  simp [scale, pow_succ]
  ring

lemma scale_mono : Monotone scale := by
  intro a b h
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

lemma scale_ratio {a b : ℕ} (h : a ≤ b) : scale b / scale a = 2^(b-a) := by
  apply (div_eq_iff (scale_pos a).ne').2
  rw [scale, scale, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

def weight (s : ℝ) (r : ℕ) := pow2 (-(r:ℝ)/s)

lemma weight_pos (s : ℝ) (r : ℕ) : 0 < weight s r := pow2_pos _

lemma weight_le_one {s : ℝ} (hs : 0 < s) (r : ℕ) : weight s r ≤ 1 := by
  rw [← pow2_zero]
  exact pow2_mono (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) hs.le)

lemma weight_of_sub (s : ℝ) {r h : ℕ} (hh : h ≤ r) :
    weight s (r-h) = weight s r * pow2 ((h:ℝ)/s) := by
  unfold weight
  rw [Nat.cast_sub hh, ← pow2_add]
  congr 1
  ring

lemma weight_double (s : ℝ) (r : ℕ) :
    weight (2*s) r = weight s r * pow2 ((r:ℝ)/(2*s)) := by
  unfold weight
  rw [← pow2_add]
  congr 1
  by_cases h : s = 0
  · simp [h]
  · field_simp; ring

lemma uniform_factor {s : ℝ} (hs : 2 ≤ s) (h : ℕ) :
    pow2 ((h:ℝ)/s) * pow2 (-(h:ℝ)) ≤ if h=0 then 1 else 3/4 := by
  rw [← pow2_add]
  split
  · simp_all
  · have hs' : 0 < s := by linarith
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have hdiv : (h:ℝ)/s ≤ (h:ℝ)/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    have hu : (h:ℝ)/s - (h:ℝ) ≤ -(1/2 : ℝ) := by linarith
    apply (pow2_mono (show (h:ℝ)/s + -(h:ℝ) ≤ -(1/2:ℝ) by linarith)).trans
    have he : pow2 (-(1/2 : ℝ)) * pow2 (-(1/2 : ℝ)) = 1/2 := by
      rw [← pow2_add, show -(1/2:ℝ) + -(1/2) = -(1:ℝ) by norm_num, pow2_neg]
      norm_num [pow2, Real.rpow_one]
    nlinarith [pow2_pos (-(1/2:ℝ))]

def avg {Y : Type*} [Fintype Y] (f : Y → ℝ) : ℝ :=
  (∑ y, f y) / Fintype.card Y

section Average

variable {Y : Type*} [Fintype Y]

lemma avg_mono {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h y) (by positivity)

lemma avg_add (f g : Y → ℝ) :
    avg (fun y => f y + g y) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : Y → ℝ) :
    avg (fun y => f y - g y) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_const [Nonempty Y] (c : ℝ) : avg (fun _ : Y => c) = c := by
  simp [avg, Fintype.card_ne_zero]

lemma avg_mul_const (f : Y → ℝ) (c : ℝ) :
    avg (fun y => f y * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]
  ring

lemma avg_const_mul (f : Y → ℝ) (c : ℝ) :
    avg (fun y => c * f y) = c * avg f := by
  simp [mul_comm c, avg_mul_const]

lemma avg_div (f : Y → ℝ) (c : ℝ) :
    avg (fun y => f y / c) = avg f / c := by
  simp [div_eq_mul_inv, avg_mul_const]

lemma avg_sum {I : Type*} (s : Finset I) (f : I → Y → ℝ) :
    avg (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma mean_log_change [Nonempty Y] {a : ℝ} (ha : 0 < a) {f : Y → ℝ}
    (hf : ∀ y, 0 < f y) :
    avg (fun y => Real.log (f y) - Real.log a) ≤ avg f / a - 1 := by
  calc
    _ ≤ avg (fun y => f y / a - 1) := avg_mono fun y => by
      rw [← Real.log_div (hf y).ne' ha.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hf y) ha)
    _ = _ := by rw [avg_sub, avg_const, avg_div]

lemma exists_le_of_mix [Nonempty Y] (f : Y → ℝ) (y₀ : Y) {δ c : ℝ}
    (hδ : δ ∈ Set.Icc 0 1) (h : (1-δ)*avg f + δ*f y₀ ≤ c) : ∃ y, f y ≤ c := by
  classical
  by_contra! hc
  obtain ⟨ymin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Y) f Finset.univ_nonempty
  have hmean : f ymin ≤ avg f := by
    rw [← avg_const (Y := Y) (f ymin)]
    exact avg_mono fun y => hmin y (mem_univ _)
  have hstar : f ymin ≤ (1-δ)*avg f + δ*f y₀ := by
    calc
      _ = (1-δ)*f ymin + δ*f ymin := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hδ.2))
        (mul_le_mul_of_nonneg_left (hmin _ (mem_univ _)) hδ.1)
  exact (not_le_of_gt (hc ymin)) (hstar.trans h)

end Average

end AffineSuperpolynomial
