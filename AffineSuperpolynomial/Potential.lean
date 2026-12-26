module

public import AffineSuperpolynomial.Drift

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset
open scoped BigOperators

structure Table (I : Type*) where
  live : Finset I
  rank : I → ℕ

namespace Table

variable {I : Type*}

def mass (t : Table I) (u : ℕ) : ℝ := ∑ i ∈ t.live, weight (scale u) (t.rank i)

def potential (t : Table I) (K : ℕ) : ℝ :=
  ∑ u ∈ range K, (256:ℝ)^u * (Real.log 2 + Real.log (t.mass u))

lemma mass_mono (t : Table I) : Monotone t.mass := by
  intro u v huv
  apply sum_le_sum
  intro i _
  apply pow2_mono
  have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ t.rank i by positivity)
    (scale_pos u) (scale_mono huv)
  simp only [neg_div]
  linarith

lemma mass_le_card (t : Table I) (u : ℕ) : t.mass u ≤ t.live.card := by
  calc
    _ ≤ ∑ _ ∈ t.live, (1:ℝ) := sum_le_sum fun i _ => weight_le_one (scale_pos u) _
    _ = _ := by simp

lemma potential_nonneg (t : Table I) (K : ℕ) (h : 1/2 ≤ t.mass 0) :
    0 ≤ t.potential K := by
  apply sum_nonneg
  intro u _
  have hm := h.trans (mass_mono t (Nat.zero_le u))
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hm
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hh
  exact mul_nonneg (by positivity) (by linarith)

def tail (t : Table I) (k u : ℕ) :=
  t.live.filter (fun i => 4*(k:ℝ)*scale u < t.rank i)

theorem good_scale (t : Table I) {k : ℕ} (hk : 8 ≤ k) (hm : 1/2 ≤ t.mass 0)
    (hsize : t.live.card ≤ 2^(k*k)) :
    ∃ j < k+2, (∑ i ∈ t.tail k j, weight (scale j) (t.rank i)) ≤
      pow2 (-(k:ℝ))*t.mass j := by
  classical
  by_contra! h
  have step (u : ℕ) (hu : u < k+1) : pow2 (k:ℝ)*t.mass u < t.mass (u+1) := by
    have hh := h u (by omega : u < k+2)
    have h1 := mul_lt_mul_of_pos_left hh (pow2_pos (2*(k:ℝ)))
    rw [← mul_assoc, ← pow2_add, show 2*(k:ℝ) + -(k:ℝ) = k by ring] at h1
    apply h1.trans_le
    unfold mass
    rw [mul_sum, scale_succ]
    apply (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => (weight_pos _ _).le)
    rw [weight_double, mul_comm (pow2 _)]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
    apply pow2_mono
    have hi' := (mem_filter.1 hi).2
    apply (le_div_iff₀ (by positivity [scale_pos u])).2
    linarith
  have grow : ∀ u ≤ k+1, pow2 ((k:ℝ)*u)/2 ≤ t.mass u := by
    intro u
    induction u with
    | zero => simpa using hm
    | succ u ih =>
      intro hu
      have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (pow2_pos (k:ℝ)).le
      have hg := h1.trans (step u (by omega)).le
      rw [← mul_div_assoc, ← pow2_add] at hg
      convert hg using 3
      push_cast
      ring
  have hup := (mass_le_card t (k+1)).trans (show (t.live.card:ℝ) ≤ (2:ℝ)^(k*k) by
    exact_mod_cast hsize)
  have hlow := grow (k+1) le_rfl
  rw [Nat.cast_succ, mul_add, mul_one, pow2_add, ← Nat.cast_mul, pow2_nat, pow2_nat] at hlow
  have hpow : (2:ℝ)^k ≥ 8 := by
    convert pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 3 ≤ k by omega) using 1
    norm_num
  have hp : 0 < (2:ℝ)^(k*k) := by positivity
  nlinarith

section Transition

variable {Y : Type*} [Fintype Y] [Nonempty Y] [LinearOrder I]

/-- The child table may delete rules. Rank loss is independent of the
choice of fibre, and consistency costs the corresponding power of two. -/
structure Refinement (t : Table I) (i : I) (y₀ : Y) (child : Y → Table I) where
  loss : I → ℕ
  subset_live : ∀ y, (child y).live ⊆ t.live
  rank_eq : ∀ y a, a ∈ (child y).live → (child y).rank a = t.rank a - loss a
  loss_rank : ∀ a, loss a ≤ t.rank a
  loss_query : ∀ a, loss a ≤ t.rank i
  mean_live : ∀ a ∈ t.live,
    avg (fun y => if a ∈ (child y).live then (1:ℝ) else 0) ≤ pow2 (-(loss a:ℝ))
  forced_before : ∀ a ∈ (child y₀).live, a < i

variable {t : Table I} {i : I} {y₀ : Y} {child : Y → Table I}

def Refinement.shared (T : Refinement t i y₀ child) (u : ℕ) : ℝ :=
  ∑ a ∈ t.live, if a < i ∧ 0 < T.loss a then weight (scale u) (t.rank a) else 0

omit [Nonempty Y] in
lemma Refinement.shared_nonneg (T : Refinement t i y₀ child) (u : ℕ) :
    0 ≤ T.shared u :=
  sum_nonneg fun a _ => by split <;> first | exact (weight_pos _ _).le | exact le_rfl

omit [Nonempty Y] in
lemma Refinement.child_mass (T : Refinement t i y₀ child) (y : Y) (u : ℕ) :
    (child y).mass u =
    ∑ a ∈ t.live, (if a ∈ (child y).live then (1:ℝ) else 0) *
      (weight (scale u) (t.rank a) * pow2 ((T.loss a:ℝ)/scale u)) := by
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [filter_mem_eq_inter, inter_eq_right.mpr (T.subset_live y)]
  apply sum_congr rfl
  intro a ha
  rw [T.rank_eq y a ha, weight_of_sub _ (T.loss_rank a)]

omit [Nonempty Y] in
lemma Refinement.mean (T : Refinement t i y₀ child) (u : ℕ) :
    avg (fun y => (child y).mass u) ≤ t.mass u - T.shared u / 4 := by
  classical
  simp_rw [T.child_mass, avg_sum, avg_mul_const]
  unfold mass Refinement.shared
  rw [sum_div, ← sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  have hh := mul_le_mul_of_nonneg_right (T.mean_live a ha)
    (show 0 ≤ weight (scale u) (t.rank a) * pow2 ((T.loss a:ℝ)/scale u) from
      mul_nonneg (weight_pos _ _).le (pow2_pos _).le)
  apply hh.trans
  have hu := uniform_factor (scale_ge_two u) (T.loss a)
  by_cases hl : T.loss a = 0
  · simp [hl]
  · have hpos : 0 < T.loss a := by omega
    simp only [hl, ite_false] at hu
    have h12 := mul_le_mul_of_nonneg_left hu (weight_pos (scale u) (t.rank a)).le
    split <;> nlinarith [weight_pos (scale u) (t.rank a)]

omit [Nonempty Y] in
lemma Refinement.forced (T : Refinement t i y₀ child) (u : ℕ) :
    (child y₀).mass u ≤ t.mass u +
      pow2 ((t.rank i :ℝ)/scale u)*T.shared u := by
  classical
  rw [T.child_mass]
  unfold mass Refinement.shared
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hp := (weight_pos (scale u) (t.rank a)).le
  have hm := pow2_mono (div_le_div_of_nonneg_right
    (show (T.loss a:ℝ) ≤ t.rank i by exact_mod_cast T.loss_query a) (scale_pos u).le)
  split
  · rename_i hl
    have hb := T.forced_before a hl
    by_cases h : T.loss a = 0
    · simp [h]
    · simp [hb, show 0 < T.loss a by omega]
      nlinarith [mul_le_mul_of_nonneg_left hm hp]
  · rw [zero_mul]
    split
    · exact add_nonneg hp (mul_nonneg (pow2_pos _).le hp)
    · linarith

omit [Nonempty Y] in
lemma Refinement.forced_global (T : Refinement t i y₀ child) (u : ℕ) :
    (child y₀).mass u ≤ pow2 ((t.rank i:ℝ)/scale u)*t.mass u := by
  rw [T.child_mass]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  split
  · rw [one_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (weight_pos _ _).le
    apply pow2_mono
    apply div_le_div_of_nonneg_right _ (scale_pos u).le
    exact_mod_cast T.loss_query a
  · simpa using mul_nonneg (pow2_pos _).le (weight_pos _ _).le

omit [Nonempty Y] in
lemma Refinement.forced_selected (T : Refinement t i y₀ child) {k j : ℕ}
    (hd : (t.rank i:ℝ) ≤ 4*(k:ℝ)*scale j)
    (hprefix : ∀ a ∈ t.live, a < i → a ∈ t.tail k j)
    (htail : ∑ a ∈ t.tail k j, weight (scale j) (t.rank a) ≤ pow2 (-(k:ℝ))*t.mass j) :
    (child y₀).mass j ≤ pow2 (-(k:ℝ))*t.mass j + pow2 (4*(k:ℝ))*T.shared j := by
  classical
  have hpoint : (child y₀).mass j ≤
      (∑ a ∈ t.live, if a ∈ t.tail k j then weight (scale j) (t.rank a) else 0) +
        pow2 (4*(k:ℝ))*T.shared j := by
    rw [T.child_mass]
    unfold Refinement.shared
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    split
    · rename_i hy
      have hb := T.forced_before a hy
      simp only [hprefix a ha hb, ite_true, one_mul]
      by_cases hh : T.loss a = 0
      · simp [hh]
      · simp [hb, show 0 < T.loss a by omega]
        have hle : (T.loss a:ℝ)/scale j ≤ 4*(k:ℝ) := (div_le_iff₀ (scale_pos j)).2
          ((show (T.loss a:ℝ) ≤ t.rank i by exact_mod_cast T.loss_query a).trans hd)
        nlinarith [mul_le_mul_of_nonneg_left (pow2_mono hle) (weight_pos (scale j) (t.rank a)).le,
          weight_pos (scale j) (t.rank a)]
    · simp only [zero_mul]
      apply add_nonneg
      · split <;> first | exact (weight_pos _ _).le | exact le_rfl
      · apply mul_nonneg (pow2_pos _).le
        split <;> first | exact (weight_pos _ _).le | exact le_rfl
  rw [← sum_filter] at hpoint
  have he : t.live.filter (fun a => a ∈ t.tail k j) = t.tail k j :=
    by
      ext a
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [he] at hpoint
  linarith

theorem Refinement.decrease (T : Refinement t i y₀ child) {k j : ℕ}
    (hk : 8 ≤ k) (hj : j < k+2)
    (hd : (t.rank i:ℝ) ≤ 4*(k:ℝ)*scale j)
    (hprefix : ∀ a ∈ t.live, a < i → a ∈ t.tail k j)
    (htail : ∑ a ∈ t.tail k j, weight (scale j) (t.rank a) ≤ pow2 (-(k:ℝ))*t.mass j)
    (hm : 1/2 ≤ t.mass 0)
    (hc : ∀ y, 1/2 ≤ (child y).mass 0) :
    ∃ y, (child y).potential (k+2) ≤ t.potential (k+2) - coin k*(k:ℝ)/8 := by
  let K := k+2
  let c := coin k*(k:ℝ)
  have ck : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have cp : 0 < c := mul_pos (coin_pos _) ck
  have hp (u : ℕ) : 0 < t.mass u :=
    (by norm_num : (0:ℝ)<1/2).trans_le (hm.trans (t.mass_mono (Nat.zero_le u)))
  have hq (u : ℕ) (y : Y) : 0 < (child y).mass u :=
    (by norm_num : (0:ℝ)<1/2).trans_le ((hc y).trans ((child y).mass_mono (Nat.zero_le u)))
  have grow (u : ℕ) (hh : j ≤ u) : (t.rank i:ℝ)/scale u ≤ 4*(k:ℝ) := by
    apply (div_le_iff₀ (scale_pos u)).2
    exact hd.trans (mul_le_mul_of_nonneg_left (scale_mono hh) (by positivity))
  let f u := logMix k y₀ (t.mass u) (fun y => (child y).mass u)
  have hcomb := combine_drift (K := K) hj cp f
    (fun u hu => by
      have h1 := drift_below hk (hp u) (show 0 ≤ (t.rank i:ℝ)/scale u from
        div_nonneg (by positivity) (scale_pos _).le) (hq u) y₀
        ((T.mean u).trans (by linarith [T.shared_nonneg u])) (T.forced_global u)
      have h2 : (t.rank i:ℝ)/scale u ≤ 4*(k:ℝ)*2^(j-u) := by
        have hd' := div_le_div_of_nonneg_right hd (scale_pos u).le
        rwa [mul_div_assoc, scale_ratio hu.le] at hd'
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (coin_pos k).le).trans_eq (by dsimp [c]; ring)))
    (by
      have h := drift_selected hk (hp j) (T.shared_nonneg j) (hq j) y₀ (T.mean j)
        (T.forced_selected hd hprefix htail)
        ((T.forced_global j).trans (mul_le_mul_of_nonneg_right (pow2_mono (grow j le_rfl)) (hp j).le))
      simpa only [f, c, neg_div] using h)
    (fun u hu _ => drift_nonpos hk (hp u) (T.shared_nonneg u) (grow u hu.le)
      (hq u) y₀ (T.mean u) (T.forced u))
  have hx : (1-coin k)*avg (fun y => (child y).potential K-t.potential K) +
      coin k*((child y₀).potential K-t.potential K) =
      ∑ u ∈ range K, (256:ℝ)^u * f u := by
    unfold potential
    simp only [← sum_sub_distrib, ← mul_sub, avg_sum, avg_const_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    simp only [add_sub_add_left_eq_sub, f, logMix]
    ring
  rw [← hx] at hcomb
  obtain ⟨y, hy⟩ := exists_le_of_mix _ y₀
    ⟨(coin_pos k).le, (coin_small (show 1 ≤ k by omega)).trans (by norm_num)⟩ hcomb
  exact ⟨y, by change _ ≤ _ - c/8; linarith⟩

end Transition

end Table
end AffineSuperpolynomial
