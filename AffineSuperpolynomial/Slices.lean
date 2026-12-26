module

public import AffineSuperpolynomial.Lists

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset LinearMap
open scoped BigOperators

namespace Problem

variable {ι : Type*} {m : ℕ} {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
variable (D : Problem ι m V)

local instance : Module.Finite F V := finiteDimensional_of_finite V

def basisQuery (B : Finset (Literal ι)) : V →ₗ[F] (B → F) :=
  LinearMap.pi (fun l => D.rows l.val.1)

omit [Fintype V] in
lemma basis_exists (i : Fin m) :
    ∃ B : Finset (Literal ι), B ⊆ (D.rules i).test ∧
      LinearIndependent F (fun l : B => D.rows l.val.1) ∧
      (D.basisQuery B).ker = (D.query i).ker := by
  classical
  let a (l : Literal ι) := D.rows l.1
  have h0 : LinearIndepOn F a (∅ : Set (Literal ι)) := linearIndepOn_empty _ _
  obtain ⟨s,hst,_,hs,hli⟩ :=
    exists_linearIndepOn_extension h0 (Set.empty_subset ((D.rules i).test : Set (Literal ι)))
  let B := ((D.rules i).test).filter (fun l => l ∈ s)
  have he : (B : Set (Literal ι)) = s := by
    ext l
    simp only [B, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨And.right, fun h => ⟨hst h,h⟩⟩
  have hl : LinearIndepOn F a (B : Set (Literal ι)) := he ▸ hli
  refine ⟨B,filter_subset _ _,hl,?_⟩
  ext x
  simp only [mem_ker, basisQuery, query, LinearMap.pi_apply, funext_iff, Pi.zero_apply]
  constructor
  · intro h l
    have hzero (b : V →ₗ[F] F) (hb : b ∈ Submodule.span F (a '' s)) : b x = 0 := by
      induction hb using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨l', hl', rfl⟩ := ha
        exact h ⟨l',by change l' ∈ (B : Set (Literal ι)); rwa [he]⟩
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul _ _ _ h₁ => simp [h₁]
    exact hzero _ (hs (Set.mem_image_of_mem a l.prop))
  · intro h l
    exact h ⟨l.val,filter_subset _ _ l.prop⟩

lemma basis_card {B : Finset (Literal ι)} {i : Fin m}
    (hB : LinearIndependent F (fun l : B => D.rows l.val.1))
    (hker : (D.basisQuery B).ker = (D.query i).ker) : B.card = D.table.rank i := by
  have hs : Function.Surjective (D.basisQuery B) :=
    eval_independent_surj (fun l : B => D.rows l.val.1) hB
  have hd := (D.basisQuery B).finrank_range_add_finrank_ker
  have he := (D.query i).finrank_range_add_finrank_ker
  rw [hker, range_eq_top.mpr hs, finrank_top, Module.finrank_pi,
    Fintype.card_coe] at hd
  change B.card = rk (D.query i)
  unfold rk
  omega

/-- All fibres of an onto query are translated copies of its kernel. -/
def fibreChild {Y : Type*} [AddCommGroup Y] [Module F Y]
    (q : V →ₗ[F] Y) (v : Y → V) (y : Y) : Problem ι m q.ker :=
  D.restrict q.ker.subtype (v y)

omit [Fintype V] in
lemma child_exists_iff {Y : Type*} [AddCommGroup Y] [Module F Y]
    (q : V →ₗ[F] Y) (v : Y → V) (hv : ∀ y, q (v y)=y) (a : Fin m) (y : Y) :
    (∃ w, (D.fibreChild q v y).holds a w) ↔ ∃ x, D.holds a x ∧ q x = y := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨v y+w.val, (D.restrict_holds _ _ _ _).1 hw,
      by simp [hv, show q w.val = 0 from w.prop]⟩
  · rintro ⟨x,hx,hq⟩
    let w : q.ker := ⟨x-v y,by simp [mem_ker,hq,hv]⟩
    refine ⟨w,(D.restrict_holds _ _ _ _).2 ?_⟩
    simpa [w, add_comm (v y), sub_add_cancel] using hx

omit [Fintype V] in
lemma child_taut {Y : Type*} [AddCommGroup Y] [Module F Y]
    (q : V →ₗ[F] Y) (v : Y → V) (hv : ∀ y, q (v y)=y) {i : Fin m}
    (hker : q.ker = (D.query i).ker) {x : V} (hx : D.holds i x) :
    i ∈ (D.fibreChild q v (q x)).taut := by
  apply ((D.fibreChild q v (q x)).mem_taut i).2
  intro w
  apply (D.restrict_holds _ _ _ _).2
  rw [D.holds_iff, ← (D.holds_iff i x).1 hx]
  have hq : v (q x) + w.val - x ∈ q.ker := by
    simp [mem_ker, hv, show q w.val = 0 from w.prop]
  have hmem := (show q.ker ≤ (D.query i).ker from hker.le) hq
  have he := (mem_ker.1 hmem)
  rw [map_sub, sub_eq_zero] at he
  exact he

open Classical in
def geometricRefinement {Y : Type*} [AddCommGroup Y] [Module F Y] [Fintype Y]
    (q : V →ₗ[F] Y) (v : Y → V) (hv : ∀ y, q (v y)=y) {i : Fin m}
    (hker : q.ker = (D.query i).ker) {x : V} (hx : D.holds i x) :
    Table.Refinement D.table i (q x) (fun y => (D.fibreChild q v y).table) := by
  have hq : rk q = D.table.rank i := by
    have h1 := q.finrank_range_add_finrank_ker
    have h2 := (D.query i).finrank_range_add_finrank_ker
    rw [hker] at h1
    change rk q = rk (D.query i)
    unfold rk
    omega
  have hqd : rk q = Module.finrank F Y := by
    unfold rk
    rw [range_eq_top.mpr (fun y => ⟨v y,hv y⟩), finrank_top]
  let ell (a : Fin m) := rk q - rk (q.comp (D.query a).ker.subtype)
  refine
    { loss := ell
      subset_live := fun y => D.restrict_active _ (v y)
      rank_eq := ?_
      loss_rank := ?_
      loss_query := ?_
      mean_live := ?_
      forced_before := ?_ }
  · intro y a _
    change rk ((D.query a).comp q.ker.subtype) = rk (D.query a) - ell a
    have h1 := rank_drop (D.query a) q
    have h2 := restricted_rank_le q (D.query a)
    unfold ell
    omega
  · intro a
    have h1 := rank_drop (D.query a) q
    change ell a ≤ rk (D.query a)
    unfold ell
    omega
  · intro a
    simp only [ell, ← hq, Nat.sub_le]
  · intro a ha
    obtain ⟨z,hz⟩ := ((D.mem_active a).1 ha).1
    have hiff (y : Y) : (∃ b : (D.query a).ker, y = q z + (q.comp (D.query a).ker.subtype) b) ↔
        ∃ z', D.holds a z' ∧ q z' = y := by
      constructor
      · rintro ⟨b,rfl⟩
        refine ⟨z+b.val,?_,by simp⟩
        rw [D.holds_iff, map_add, show D.query a b.val = 0 from b.prop, add_zero]
        exact (D.holds_iff _ _).1 hz
      · rintro ⟨z',hz',rfl⟩
        have hh : z'-z ∈ (D.query a).ker := by
          simp [mem_ker,(D.holds_iff _ _).1 hz',(D.holds_iff _ _).1 hz]
        exact ⟨⟨z'-z,hh⟩, by simp [add_comm (q z)]⟩
    calc
      _ ≤ avg (fun y => if ∃ b : (D.query a).ker,
          y = q z + (q.comp (D.query a).ker.subtype) b then (1:ℝ) else 0) := by
        apply avg_mono
        intro y
        split
        · rename_i hy
          have hn := (((D.fibreChild q v y).mem_active a).1 hy).1
          rw [ite_eq_left ((hiff y).2 ((D.child_exists_iff q v hv a y).1 hn))]
        · split <;> norm_num
      _ = _ := by
        have he := card_translated_range (q.comp (D.query a).ker.subtype) (q z)
        rw [← hqd, ← Nat.cast_sub (restricted_rank_le q (D.query a))] at he
        convert he using 1
        congr 1
        funext y
        by_cases h : ∃ b : (D.query a).ker, y = q z + (q.comp (D.query a).ker.subtype) b <;> simp_all
  · intro a ha
    exact (((D.fibreChild q v (q x)).mem_active a).1 ha).2 i
      (D.child_taut q v hv hker hx)

end Problem
end AffineSuperpolynomial
