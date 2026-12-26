module

public import AffineSuperpolynomial.Main

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset
open scoped BigOperators

universe u

abbrev Bits (n : ℕ) := Fin n → F

def pairing {n : ℕ} (a x : Bits n) : F := ∑ i, a i * x i

def asForm {n : ℕ} : Bits n →ₗ[F] (Bits n →ₗ[F] F) where
  toFun a :=
    { toFun := pairing a
      map_add' := fun x y => by simp [pairing, mul_add, sum_add_distrib]
      map_smul' := fun c x => by simp [pairing, mul_left_comm, Finset.mul_sum] }
  map_add' := fun a b => LinearMap.ext fun x => by
    simp [pairing, add_mul, sum_add_distrib]
  map_smul' := fun c a => LinearMap.ext fun x => by
    simp [pairing, mul_assoc, Finset.mul_sum]

lemma asForm_injective (n : ℕ) : Function.Injective (@asForm n) := by
  intro a b h
  funext i
  have hh := congrArg (fun f : Bits n →ₗ[F] F => f (fun j => if j=i then 1 else 0)) h
  change pairing a _ = pairing b _ at hh
  simpa [pairing, mul_ite] using hh

def xorDistance {ι : Type u} {n : ℕ} (A : ι → Bits n) (p : Bits n) : ℕ :=
  sInf {k : ℕ | ∃ w : List ι, wordVector A w = p ∧ w.length = k}

def affineProblem {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (p : Bits n) (rules : List (Rule ι)) : Problem ι rules.length (Bits n) where
  rows := fun i => asForm (A i)
  target := asForm p
  shift := 0
  offset := offset
  rules := rules.get

open Classical in
/-- The least index whose full test is satisfied. An uncovered input
gets no answer. An unconditional default is a rule with an empty test. -/
def evaluateAffinePartial {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (rules : List (Rule ι)) (x : Bits n) : Option Bool :=
  let hits := (Finset.univ : Finset (Fin rules.length)).filter fun i =>
    ∀ l ∈ (rules.get i).test, pairing (A l.1) x + offset l.1 = l.2
  firstAnswer hits (fun i => (rules.get i).label)

lemma affine_correct {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (p : Bits n) (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0))) :
    (affineProblem A offset p rules).correct := by
  intro x
  change _ = some (decide (pairing p x + 0 ≠ 0))
  rw [add_zero]
  let hits := (Finset.univ : Finset (Fin rules.length)).filter fun i =>
    ∀ l ∈ (rules.get i).test, pairing (A l.1) x + offset l.1 = l.2
  have he : (affineProblem A offset p rules).hit x = hits := by
    ext i
    simp [hits, Problem.mem_hit, Problem.holds, affineProblem, asForm]
  change firstAnswer ((affineProblem A offset p rules).hit x) (fun i => (rules.get i).label) = _
  rw [he]
  exact hc x

lemma vector_word {ι : Type u} {n : ℕ} (A : ι → Bits n) (w : List ι) :
    wordVector (fun i => asForm (A i)) w = asForm (wordVector A w) := by
  induction w with
  | nil => simp [wordVector]
  | cons i w ih =>
    simp only [wordVector, List.map_cons, List.sum_cons, map_add]
    exact congrArg (asForm (A i) + ·) ih

/-- An exact finite bound, parameterized by an integer square covering
the binary logarithm of the rule count. -/
theorem affine_short_word {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (p : Bits n) (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0)))
    (k : ℕ) (hk : 8 ≤ k) (hL : rules.length ≤ 2^(k*k)) :
    ∃ w : List ι, wordVector A w = p ∧ w.length ≤ 2^(28*k) := by
  have h := Problem.short_word_of_length (affineProblem A offset p rules) hk hL
    (affine_correct A offset p rules hc)
  obtain ⟨w,hp,hw⟩ := h
  exact ⟨w, asForm_injective n ((vector_word A w).symm.trans hp), hw⟩

lemma length_two {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (p : Bits n) (hp : p ≠ 0) (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0))) :
    2 ≤ rules.length := by
  classical
  by_contra! hL
  have : Subsingleton (Fin rules.length) := ⟨fun a b => Fin.ext (by
    have ha := a.isLt
    have hb := b.isLt
    omega)⟩
  let D := affineProblem A offset p rules
  have hC := affine_correct A offset p rules hc
  have hn (x : Bits n) : (D.hit x).Nonempty := by
    by_contra h
    have hh := hC x
    change D.answer x = _ at hh
    simp [Problem.answer,firstAnswer,h] at hh
  have hEq (x : Bits n) : D.answer x = D.answer 0 := by
    simp only [Problem.answer, firstAnswer, dite_eq_left (hn x), dite_eq_left (hn 0)]
    have he : (D.hit x).min' (hn x) = (D.hit 0).min' (hn 0) := Subsingleton.elim _ _
    rw [he]
  have hpx : ∃ x, pairing p x ≠ 0 := by
    by_contra! hh
    apply hp
    apply asForm_injective n
    apply LinearMap.ext
    intro x
    change pairing p x = pairing 0 x
    rw [hh x]
    simp [pairing]
  obtain ⟨x,hx⟩ := hpx
  have hh := hEq x
  change D.answer x = D.answer (0 : Bits n) at hh
  rw [hC x, hC 0] at hh
  change some (decide (pairing p x + 0 ≠ 0)) =
    some (decide (pairing p 0 + 0 ≠ 0)) at hh
  have h0 : pairing p 0 = 0 := by simp [pairing]
  simp [h0,hx] at hh

/-- Arbitrary affine dictionaries and signed conjunctions. The logarithms
are base two, and the final rule is included in the length. -/
theorem affine_superpolynomial_lower_bound {ι : Type u} {n : ℕ}
    (A : ι → Bits n) (offset : ι → F) (p : Bits n) (hp : p ≠ 0)
    (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0))) :
    (Real.logb 2 (2*(xorDistance A p : ℝ)))^2 ≤ 65536 * Real.logb 2 rules.length := by
  classical
  let L := rules.length
  have hL := length_two A offset p hp rules hc
  have hex : ∃ k : ℕ, 8 ≤ k ∧ L ≤ 2^(k*k) := by
    refine ⟨8+L,by omega,?_⟩
    have hl : L ≤ 2^L := Nat.lt_two_pow_self.le
    exact hl.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  let k := Nat.find hex
  have hk : 8 ≤ k ∧ L ≤ 2^(k*k) := Nat.find_spec hex
  obtain ⟨w,hw,hlen⟩ := affine_short_word A offset p rules hc k hk.1 hk.2
  let rho := xorDistance A p
  have hr : 1 ≤ rho := by
    obtain ⟨z,hz,hzlen⟩ := Nat.sInf_mem
      (s := {i : ℕ | ∃ z : List ι, wordVector A z = p ∧ z.length = i}) ⟨w.length,w,hw,rfl⟩
    change z.length = rho at hzlen
    by_contra! hzero
    have hnil : z = [] := List.length_eq_zero_iff.1 (by omega)
    exact hp (by simpa [hnil,wordVector] using hz.symm)
  have hr' : rho ≤ 2^(28*k) := (Nat.sInf_le (s := {i : ℕ | ∃ z : List ι, wordVector A z = p ∧ z.length = i})
    ⟨w,hw,rfl⟩).trans hlen
  have hρ : (1:ℝ) ≤ rho := by exact_mod_cast hr
  have hLreal : (2:ℝ) ≤ L := by exact_mod_cast hL
  have ha : 0 ≤ Real.logb 2 (2*(rho:ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlog2 : Real.logb 2 2 = 1 := by rw [Real.logb, div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  have hb : Real.logb 2 (2*(rho:ℝ)) ≤ 1+28*(k:ℝ) := by
    have hh : (2:ℝ)*(rho:ℝ) ≤ (2:ℝ)^(28*k+1) := by
      rw [pow_succ,mul_comm 2]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast hr'
    have hg := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hh
    rw [Real.logb_pow, hlog2, mul_one] at hg
    convert hg using 1
    push_cast
    ring
  change (Real.logb 2 (2*(rho:ℝ)))^2 ≤ 65536 * Real.logb 2 (L:ℝ)
  by_cases h8 : k = 8
  · have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hLreal
    rw [hlog2] at hl
    rw [h8] at hb
    norm_num at hb
    nlinarith [mul_le_mul hb hb ha (show (0:ℝ) ≤ 225 by norm_num)]
  · have h9 : 8 ≤ k-1 := by omega
    have hlt : 2^((k-1)*(k-1)) < L := by
      by_contra! h
      have h := Nat.find_min' hex ⟨h9,h⟩
      change k ≤ k-1 at h
      omega
    have hcast : (2:ℝ)^((k-1)*(k-1)) ≤ L := by exact_mod_cast hlt.le
    have hu := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcast
    rw [Real.logb_pow, hlog2, mul_one, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hu
    have hk' : (9:ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
    nlinarith [sq_nonneg ((k:ℝ)-1),
      mul_le_mul (show Real.logb 2 (2*(rho:ℝ)) ≤ 256*((k:ℝ)-1) by linarith)
        (show Real.logb 2 (2*(rho:ℝ)) ≤ 256*((k:ℝ)-1) by linarith) ha (by linarith)]

/-- Direct exponential form of the log-squared lower bound. -/
theorem affine_rule_count_lower_bound {ι : Type u} {n : ℕ}
    (A : ι → Bits n) (offset : ι → F) (p : Bits n) (hp : p ≠ 0)
    (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0))) :
    (2:ℝ)^((Real.logb 2 (2*(xorDistance A p : ℝ)))^2 / 65536) ≤ rules.length := by
  have hL := length_two A offset p hp rules hc
  have hL' : (0:ℝ) < rules.length := by exact_mod_cast (show 0 < rules.length by omega)
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hL').1
  have h := affine_superpolynomial_lower_bound A offset p hp rules hc
  linarith

end AffineSuperpolynomial
