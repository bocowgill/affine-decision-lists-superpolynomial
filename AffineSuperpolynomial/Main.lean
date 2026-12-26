module

public import AffineSuperpolynomial.Slices

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset LinearMap
open scoped BigOperators

universe u v

def wordVector {ι : Type u} {E : Type*} [AddCommMonoid E] (a : ι → E) (w : List ι) : E :=
  (w.map a).sum

lemma wordVector_append {ι : Type u} {E : Type*} [AddCommMonoid E] (a : ι → E) (w z : List ι) :
    wordVector a (w++z) = wordVector a w + wordVector a z := by simp [wordVector]

namespace Problem

variable {ι : Type u} {m : ℕ} {V : Type v} [AddCommGroup V] [Module F V] [Fintype V]
variable (D : Problem ι m V)

omit [Fintype V] in
lemma lift_word {B : Finset (Literal ι)} (v : V) (w : List ι)
    (hw : wordVector (D.restrict (D.basisQuery B).ker.subtype v).rows w =
      (D.restrict (D.basisQuery B).ker.subtype v).target) :
    ∃ z : List ι, wordVector D.rows z = D.target ∧ z.length ≤ w.length + B.card := by
  let q := D.basisQuery B
  let g := D.target - wordVector D.rows w
  have hs : (wordVector D.rows w).comp q.ker.subtype =
      wordVector (D.restrict q.ker.subtype v).rows w := by
    clear hw g
    ext x
    induction w with
    | nil => rfl
    | cons a as ih =>
      simp only [wordVector, List.map_cons, List.sum_cons, restrict, LinearMap.add_apply, comp_apply] at ih ⊢
      rw [ih]
  have hz : q.ker ≤ g.ker := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (congrArg (fun f : (q.ker →ₗ[F] F) => f ⟨x,hx⟩) (hs.trans hw)).symm
  obtain ⟨s,h⟩ := ker_word (fun l : B => D.rows l.val.1) g hz
  let z := s.toList.map (fun l => l.val.1)
  have hz' : wordVector D.rows z = g := by
    rw [h]
    simp [wordVector, z, List.map_map, Finset.sum_map_toList]
  refine ⟨w++z,?_,?_⟩
  · rw [wordVector_append, hz']
    dsimp [g]
    abel
  · simpa [z] using Nat.add_le_add_left (Finset.card_le_univ s) w.length

lemma early_test {k : ℕ} (hk : 8 ≤ k) (hs : m ≤ 2^(k*k)) (hc : D.correct)
    (hp : D.target ≠ 0) :
    ∃ j < k+2, ∃ i ∈ D.active,
      (D.table.rank i:ℝ) ≤ 4*(k:ℝ)*scale j ∧
      (∀ a ∈ D.active, a < i → a ∈ D.table.tail k j) ∧
      (∑ a ∈ D.table.tail k j, weight (scale j) (D.table.rank a)) ≤
        pow2 (-(k:ℝ))*D.table.mass j := by
  classical
  have hm := D.min_mass hc hp
  have hs' : D.table.live.card ≤ 2^(k*k) := (Finset.card_le_univ _).trans (by simpa using hs)
  obtain ⟨j,hj,ht⟩ := D.table.good_scale hk hm hs'
  let s := D.active.filter (fun i => (D.table.rank i:ℝ) ≤ 4*(k:ℝ)*scale j)
  have hne : s.Nonempty := by
    by_contra hn
    have hh : D.table.tail k j = D.active := by
      ext i
      simp only [Table.tail, mem_filter]
      constructor
      · exact And.left
      · intro hi
        refine ⟨hi, lt_of_not_ge fun h => hn ⟨i,mem_filter.mpr ⟨hi,h⟩⟩⟩
    rw [hh] at ht
    change D.table.mass j ≤ _ at ht
    have hpos : 0 < D.table.mass j :=
      (by norm_num : (0:ℝ)<1/2).trans_le (hm.trans (D.table.mass_mono (Nat.zero_le j)))
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlt : pow2 (-(k:ℝ)) < 1 := by
      rw [← pow2_zero]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    nlinarith
  let i := s.min' hne
  obtain ⟨hi,hid⟩ := mem_filter.1 (min'_mem s hne)
  refine ⟨j,hj,i,hi,hid,?_ ,ht⟩
  intro a ha hlt
  apply mem_filter.2
  refine ⟨ha,lt_of_not_ge ?_⟩
  intro hg
  exact (not_le_of_gt hlt) (min'_le s a (mem_filter.2 ⟨ha,hg⟩))

lemma rank_budget {k j d : ℕ} (hk : 8 ≤ k) (hj : j < k+2)
    (hd : (d:ℝ) ≤ 4*(k:ℝ)*scale j) :
    d ≤ 2^(4*k) := by
  have hsum := (scale_mono (show j ≤ k+1 by omega))
  have hk4 : (k:ℝ) ≤ 2^k := (le_add_of_nonneg_right (by norm_num)).trans (power_growth k)
  have hsmall : (16:ℝ) ≤ 2^k := by
    calc
      (16:ℝ) = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show 4 ≤ k by omega)
  have hd' : (d:ℝ) ≤ (2:ℝ)^(4*k) := calc
    _ ≤ 4*(k:ℝ)*scale (k+1) := hd.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 16*(k:ℝ)*2^k := by simp [scale, pow_succ]; ring
    _ ≤ (2:ℝ)^k * 2^k * 2^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsmall hk4 (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast hd'

/-- The decrement proof can keep the same list length at every stage.
The table changes which tests are still proper, and each affine
restriction actually queries only a basis of one existing test. -/
theorem short_word_of_budget {k : ℕ} (hk : 8 ≤ k) (hs : m ≤ 2^(k*k)) (N : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module F V] [Fintype V]
      (D : Problem ι m V), D.correct →
        D.table.potential (k+2) < (N:ℝ)*coin k →
        ∃ w : List ι, wordVector D.rows w = D.target ∧ w.length ≤ N*2^(4*k) := by
  induction N with
  | zero =>
    intro V _ _ _ D hc hD
    by_cases hp : D.target = 0
    · exact ⟨[],by simpa [wordVector] using hp.symm, by simp⟩
    · have h := D.table.potential_nonneg (k+2) (D.min_mass hc hp)
      simp at hD
      linarith
  | succ N ih =>
    classical
    intro V _ _ _ D hc hD
    by_cases hp : D.target = 0
    · exact ⟨[],by simpa [wordVector] using hp.symm, by simp⟩
    obtain ⟨j,hj,i,hi,hd,hpre,ht⟩ := D.early_test hk hs hc hp
    obtain ⟨B,_,hB,hker⟩ := D.basis_exists i
    have hBsize := D.basis_card hB hker
    have hd' := rank_budget hk hj hd
    obtain ⟨x,hx⟩ := ((D.mem_active i).1 hi).1
    let q := D.basisQuery B
    have hsurj := eval_independent_surj (fun l : B => D.rows l.val.1) hB
    choose v hv using hsurj
    let child := D.fibreChild q v
    let := Fintype.ofFinite q.ker
    have hcc (y : B → F) : (child y).correct := D.restrict_correct _ _ hc
    suffices hstep : ∃ y, (child y).target = 0 ∨
        (child y).table.potential (k+2) ≤ D.table.potential (k+2) - coin k*(k:ℝ)/8 by
      obtain ⟨y,hy⟩ := hstep
      have hw : ∃ w : List ι, wordVector (child y).rows w = (child y).target ∧
          w.length ≤ N*2^(4*k) := by
        rcases hy with hy|hy
        · exact ⟨[],by simpa [wordVector] using hy.symm, by simp⟩
        · apply ih q.ker (child y) (hcc y)
          have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
          push_cast at hD
          nlinarith [mul_le_mul_of_nonneg_left hk' (coin_pos k).le]
      obtain ⟨w,hword,hw⟩ := hw
      obtain ⟨z,hz,hz'⟩ := D.lift_word (v y) w hword
      exact ⟨z,hz,hz'.trans (by rw [Nat.succ_mul]; exact Nat.add_le_add hw (hBsize ▸ hd'))⟩
    by_cases hall : ∃ y, (child y).target = 0
    · obtain ⟨y,hy⟩ := hall
      exact ⟨y,Or.inl hy⟩
    · push Not at hall
      let T := D.geometricRefinement q v hv hker hx
      obtain ⟨y,hy⟩ := T.decrease hk hj hd hpre ht (D.min_mass hc hp)
        (fun y => (child y).min_mass (hcc y) (hall y))
      exact ⟨y,Or.inr hy⟩

omit [Fintype V] in
lemma initial_potential {k : ℕ} (hk : 8 ≤ k) (hs : m ≤ 2^(k*k)) (hm : 1/2 ≤ D.table.mass 0) :
    D.table.potential (k+2) < (↑(2^(24*k) : ℕ) : ℝ)*coin k := by
  have h0 (u : ℕ) : 0 < D.table.mass u :=
    (by norm_num : (0:ℝ)<1/2).trans_le (hm.trans (D.table.mass_mono (Nat.zero_le u)))
  have bound (u : ℕ) : Real.log 2 + Real.log (D.table.mass u) ≤ ((1:ℝ)+(k:ℝ)^2) := by
    have hcard := (D.table.mass_le_card u).trans
      ((show (D.table.live.card:ℝ) ≤ m by exact_mod_cast
        ((Finset.card_le_univ D.table.live).trans (by simp))).trans
        (show (m:ℝ) ≤ (2:ℝ)^(k*k) by exact_mod_cast hs))
    have hlog := Real.log_le_log (h0 u) hcard
    rw [Real.log_pow, Nat.cast_mul] at hlog
    have hln : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith [sq_nonneg (k:ℝ)]
  have hpow : (256:ℝ)^(k+2) ≤ (2:ℝ)^(10*k) := by
    rw [← show (2:ℝ)^8 = 256 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hk₂ : ((k+2:ℕ):ℝ) ≤ (2:ℝ)^k := by
    have h := power_growth (k-1)
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at h
    rw [← show (k-1)+1 = k by omega,pow_succ]
    have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
    rw [show (k-1)+1 = k by omega] at *
    push_cast
    linarith
  have hpoly : (1:ℝ)+(k:ℝ)^2 ≤ (2:ℝ)^(2*k) := by
    rw [Nat.mul_comm 2 k, pow_mul]
    nlinarith [power_growth k, show (0:ℝ) ≤ k by positivity]
  have hR : (((2:ℕ)^(24*k)):ℝ)*coin k = (2:ℝ)^(16*k) := by
    change (2:ℝ)^(24*k)*coin k = _
    rw [← pow2_nat (24*k), coin, ← pow2_add, ← pow2_nat (16*k)]
    congr 1
    push_cast
    ring
  rw [Nat.cast_pow, hR]
  calc
    _ ≤ ∑ _ ∈ range (k+2), ((2:ℝ)^(10*k)*(2:ℝ)^(2*k)) := by
      apply sum_le_sum
      intro u hu
      have h := (pow_le_pow_right₀ (show (1:ℝ) ≤ 256 by norm_num)
        (show u ≤ k+2 from (mem_range.1 hu).le)).trans hpow
      exact mul_le_mul h ( (bound u).trans hpoly)
        (by have := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
              (hm.trans (D.table.mass_mono (Nat.zero_le u)))
            rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at this
            linarith)
        (by positivity)
    _ = ((k+2:ℕ):ℝ)*((2:ℝ)^(10*k)*(2:ℝ)^(2*k)) := by simp
    _ ≤ (2:ℝ)^(13*k) := by
      calc
        _ ≤ (2:ℝ)^k*((2:ℝ)^(10*k)*(2:ℝ)^(2*k)) :=
          mul_le_mul_of_nonneg_right hk₂ (by positivity)
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

theorem short_word_of_length {k : ℕ} (hk : 8 ≤ k) (hs : m ≤ 2^(k*k))
    (hc : D.correct) :
    ∃ w : List ι, wordVector D.rows w = D.target ∧ w.length ≤ 2^(28*k) := by
  by_cases hp : D.target = 0
  · exact ⟨[], by simpa [wordVector] using hp.symm, by simp⟩
  obtain ⟨w,hw,hlen⟩ := short_word_of_budget hk hs (2^(24*k)) V D hc
    (D.initial_potential hk hs (D.min_mass hc hp))
  exact ⟨w,hw,by rwa [← pow_add, show 24*k + 4*k = 28*k by omega] at hlen⟩

end Problem
end AffineSuperpolynomial
