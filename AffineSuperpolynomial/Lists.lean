module

public import AffineSuperpolynomial.Geometry
public import AffineSuperpolynomial.Potential

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset LinearMap
open scoped BigOperators

universe u v

abbrev Literal (ι : Type u) := ι × F

structure Rule (ι : Type u) where
  test : Finset (Literal ι)
  label : Bool

open Classical in
/-- Return the label of the smallest matching index, with no answer when
the set of matching indices is empty. -/
def firstAnswer {m : ℕ} (hits : Finset (Fin m)) (label : Fin m → Bool) : Option Bool :=
  if h : hits.Nonempty then some (label (hits.min' h)) else none

structure Problem (ι : Type u) (m : ℕ) (V : Type v) [AddCommGroup V] [Module F V] where
  rows : ι → V →ₗ[F] F
  offset : ι → F
  rules : Fin m → Rule ι
  target : V →ₗ[F] F
  shift : F

namespace Problem

variable {ι : Type u} {m : ℕ} {V : Type v} [AddCommGroup V] [Module F V]
variable (D : Problem ι m V)

def holds (i : Fin m) (x : V) : Prop :=
  ∀ l ∈ (D.rules i).test, D.rows l.1 x + D.offset l.1 = l.2

open Classical in
def hit (x : V) : Finset (Fin m) := univ.filter (fun i => D.holds i x)

def answer (x : V) : Option Bool :=
  firstAnswer (D.hit x) (fun i => (D.rules i).label)

def correct : Prop := ∀ x, D.answer x = some (decide (D.target x + D.shift ≠ 0))

open Classical in
def taut : Finset (Fin m) := univ.filter (fun i => ∀ x, D.holds i x)

open Classical in
def active : Finset (Fin m) :=
  univ.filter (fun i => (∃ x, D.holds i x) ∧ ∀ j ∈ D.taut, i < j)

lemma mem_hit (i : Fin m) (x : V) : i ∈ D.hit x ↔ D.holds i x := by simp [hit]

lemma mem_taut (i : Fin m) : i ∈ D.taut ↔ ∀ x, D.holds i x := by simp [taut]

lemma mem_active (i : Fin m) :
    i ∈ D.active ↔ (∃ x, D.holds i x) ∧ ∀ j ∈ D.taut, i < j := by simp [active]

open Classical in
def tailAnswer : Bool :=
  if h : D.taut.Nonempty then (D.rules (D.taut.min' h)).label else false

lemma active_covers (hc : D.correct) (x : V)
    (h : (decide (D.target x + D.shift ≠ 0)) ≠ D.tailAnswer) :
    ∃ i ∈ D.active, D.holds i x := by
  classical
  have hh : (D.hit x).Nonempty := by
    by_contra hn
    have hx := hc x
    simp [answer, firstAnswer, hn] at hx
  let i := (D.hit x).min' hh
  have hi : D.holds i x := (D.mem_hit _ _).1 (min'_mem _ _)
  refine ⟨i,(D.mem_active i).2 ⟨⟨x, hi⟩, ?_⟩,hi⟩
  intro j hj
  have hle : i ≤ j := min'_le _ _ ((D.mem_hit _ _).2 ((D.mem_taut _).1 hj x))
  by_contra! hn
  have he := le_antisymm hle hn
  have hτ : D.taut.Nonempty := ⟨j,hj⟩
  have hmin : i ≤ D.taut.min' hτ :=
    min'_le _ _ ((D.mem_hit _ _).2 ((D.mem_taut _).1 (min'_mem _ _) x))
  have hm := min'_le _ _ hj
  have hh' : D.taut.min' hτ = i := by exact le_antisymm (he ▸ hm) hmin
  apply h
  have ha := hc x
  rw [answer, firstAnswer, dite_eq_left hh, Option.some.injEq] at ha
  rw [tailAnswer, dite_eq_left hτ, hh', ← ha]

def query (i : Fin m) : V →ₗ[F] ((D.rules i).test → F) :=
  LinearMap.pi (fun l => D.rows l.val.1)

def bits (i : Fin m) : ((D.rules i).test → F) :=
  fun l => l.val.2 - D.offset l.val.1

lemma holds_iff (i : Fin m) (x : V) : D.holds i x ↔ D.query i x = D.bits i := by
  simp only [holds, query, bits, LinearMap.pi_apply, funext_iff]
  constructor
  · intro h l
    exact eq_sub_of_add_eq (h _ l.prop)
  · intro h l hl
    exact eq_sub_iff_add_eq.1 (h ⟨l,hl⟩)

def table : Table (Fin m) where
  live := D.active
  rank := fun i => rk (D.query i)

variable {W : Type*} [AddCommGroup W] [Module F W]

def restrict (e : W →ₗ[F] V) (v : V) : Problem ι m W where
  rows := fun l => (D.rows l).comp e
  offset := fun l => D.rows l v + D.offset l
  rules := D.rules
  target := D.target.comp e
  shift := D.target v + D.shift

lemma restrict_holds (e : W →ₗ[F] V) (v : V) (i : Fin m) (w : W) :
    (D.restrict e v).holds i w ↔ D.holds i (v+e w) := by
  simp only [restrict, holds, comp_apply, map_add]
  constructor <;> intro h l hl <;> specialize h l hl <;> rw [← h] <;> abel

lemma restrict_hit (e : W →ₗ[F] V) (v : V) (w : W) :
    (D.restrict e v).hit w = D.hit (v+e w) := by
  ext i
  simp only [mem_hit, restrict_holds]

lemma restrict_correct (e : W →ₗ[F] V) (v : V) (hc : D.correct) :
    (D.restrict e v).correct := by
  intro w
  have h := hc (v+e w)
  have he :
      (D.restrict e v).target w + (D.restrict e v).shift = D.target (v+e w) + D.shift := by
    simp [restrict]; abel
  rw [he]
  change firstAnswer ((D.restrict e v).hit w) (fun i => (D.rules i).label) = _
  rw [D.restrict_hit]
  exact h

lemma restrict_active (e : W →ₗ[F] V) (v : V) :
    (D.restrict e v).active ⊆ D.active := by
  intro i hi
  obtain ⟨⟨w,hw⟩,ht⟩ := ((D.restrict e v).mem_active i).1 hi
  apply (D.mem_active i).2
  refine ⟨⟨_, (D.restrict_holds e v i w).1 hw⟩,?_⟩
  intro j hj
  exact ht j (((D.restrict e v).mem_taut j).2 fun w =>
    (D.restrict_holds e v j w).2 ((D.mem_taut j).1 hj _))

lemma restrict_query (e : W →ₗ[F] V) (v : V) (i : Fin m) :
    (D.restrict e v).query i = (D.query i).comp e := rfl

variable [Fintype V]

lemma test_mass {i : Fin m} (hi : i ∈ D.active) :
    (open Classical in avg (fun x => if D.holds i x then (1:ℝ) else 0)) =
      pow2 (-(D.table.rank i:ℝ)) := by
  classical
  obtain ⟨x₀,hx₀⟩ := ((D.mem_active i).1 hi).1
  simp only [holds_iff, ← (D.holds_iff i x₀).1 hx₀]
  exact avg_fiber (D.query i) x₀

lemma min_mass (hc : D.correct) (hp : D.target ≠ 0) : 1/2 ≤ D.table.mass 0 := by
  classical
  have hy (b : F) : ∃ x, D.target x = b := by
    rcases binary b with rfl|rfl
    · exact ⟨0, by simp⟩
    · obtain ⟨x, hx⟩ : ∃ x, D.target x ≠ 0 := by
        by_contra! h
        exact hp (LinearMap.ext fun x => by simpa using h x)
      exact ⟨x, (binary _).resolve_left hx⟩
  let bit : F := if D.tailAnswer then 0 else 1
  obtain ⟨x₀,hx₀⟩ := hy (bit-D.shift)
  have he (x : V) : (decide (D.target x + D.shift ≠ 0) ≠ D.tailAnswer) ↔
      D.target x = D.target x₀ := by
    rw [hx₀, eq_sub_iff_add_eq]
    by_cases h : D.tailAnswer = true
    · simp [bit,h]
    · have hh : D.tailAnswer = false := Bool.eq_false_iff.mpr h
      simp only [hh, Bool.false_eq_true, ite_false, ne_eq, Bool.not_eq_false, decide_eq_true_eq, bit]
      exact ⟨fun h => (binary _).resolve_left h, fun h => h ▸ one_ne_zero⟩
  have hm : avg (fun x => if D.target x = D.target x₀ then (1:ℝ) else 0) = 1/2 := by
    rw [avg_fiber]
    have hr : rk D.target = 1 := by
      unfold rk
      rw [LinearMap.range_eq_top.mpr (show Function.Surjective D.target from hy), finrank_top,
        Module.finrank_self]
    rw [hr, Nat.cast_one, pow2_neg]
    simp [pow2, Real.rpow_one]
  rw [← hm]
  calc
    _ ≤ avg (fun x => ∑ i ∈ D.active, if D.holds i x then (1:ℝ) else 0) := by
      apply avg_mono
      intro x
      split
      · rename_i hx
        obtain ⟨i,hi,hi'⟩ := D.active_covers hc x ((he x).2 hx)
        have hsum := single_le_sum (f := fun i => if D.holds i x then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) hi
        simpa only [ite_eq_left hi'] using hsum
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ = ∑ i ∈ D.active, pow2 (-(D.table.rank i:ℝ)) := by
      rw [avg_sum]
      exact sum_congr rfl fun i hi => D.test_mass hi
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold weight
      apply pow2_mono
      have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ D.table.rank i by positivity)
        (show 0 < (1:ℝ) by norm_num) (show 1 ≤ scale 0 by norm_num [scale])
      simpa only [div_one, neg_div, neg_le_neg_iff] using h

end Problem
end AffineSuperpolynomial
