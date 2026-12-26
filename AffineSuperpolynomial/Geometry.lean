module

public import AffineSuperpolynomial.Weights

@[expose] public noncomputable section

namespace AffineSuperpolynomial

open Finset LinearMap
open scoped BigOperators

abbrev F := ZMod 2

lemma binary (x : F) : x = 0 ∨ x = 1 := (by decide : ∀ x : F, x = 0 ∨ x = 1) x

section Linear

variable {V W U : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W]
  [AddCommGroup U] [Module F U] [Finite U]

def rk (f : V →ₗ[F] W) := Module.finrank F (LinearMap.range f)

lemma finiteDimensional_of_finite (V : Type*) [AddCommGroup V] [Module F V] [Finite V] :
    Module.Finite F V :=
  Module.Finite.of_fg_top ⟨(Set.toFinite Set.univ).toFinset, by simp⟩

local instance finiteModule (V : Type*) [AddCommGroup V] [Module F V] [Finite V] :
    Module.Finite F V := finiteDimensional_of_finite V

lemma card_binary (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank F V := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

def ker_comp_subtype_comm (f : V →ₗ[F] W) (g : V →ₗ[F] U) :
    LinearMap.ker (f.comp g.ker.subtype) ≃ₗ[F] LinearMap.ker (g.comp f.ker.subtype) where
  toFun x := ⟨⟨x.val.val, x.prop⟩, x.val.prop⟩
  invFun x := ⟨⟨x.val.val, x.prop⟩, x.val.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite W] [Finite U] in
lemma rank_drop (f : V →ₗ[F] W) (g : V →ₗ[F] U) :
    rk (f.comp g.ker.subtype) + rk g = rk f + rk (g.comp f.ker.subtype) := by
  have hdim := (ker_comp_subtype_comm f g).finrank_eq
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := g.finrank_range_add_finrank_ker
  have h3 := (f.comp g.ker.subtype).finrank_range_add_finrank_ker
  have h4 := (g.comp f.ker.subtype).finrank_range_add_finrank_ker
  unfold rk
  omega

omit [Finite V] [Finite U] in
lemma restricted_rank_le (f : V →ₗ[F] W) (g : V →ₗ[F] U) :
    rk (f.comp g.ker.subtype) ≤ rk f := by
  unfold rk
  apply Submodule.finrank_mono
  rintro y ⟨x, rfl⟩
  exact ⟨x.val, rfl⟩

omit [Finite V] in
lemma rank_le_dim (f : V →ₗ[F] W) : rk f ≤ Module.finrank F W :=
  Submodule.finrank_le _

def fiberEquiv (f : V →ₗ[F] W) (x : V) :
    {v : V // f v = f x} ≃ f.ker where
  toFun y := ⟨y.val-x, by simp [LinearMap.mem_ker, y.prop]⟩
  invFun y := ⟨y.val+x, by simp [show f y.val = 0 from y.prop]⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

def translatedRange (f : V →ₗ[F] W) (x : W) :
    f.range ≃ {y : W // ∃ v : V, y = x + f v} where
  toFun z := ⟨x+z.val, by obtain ⟨v,hv⟩ := z.prop; exact ⟨v, congrArg (x+·) hv.symm⟩⟩
  invFun y := ⟨y.val-x, by
    obtain ⟨v,hv⟩ := y.prop
    exact ⟨v, by rw [hv, add_comm, add_sub_cancel_right]⟩⟩
  left_inv y := Subtype.ext (by simp [add_comm x])
  right_inv y := Subtype.ext (by change x+(y.val-x)=y.val; abel)

omit [Finite W] in
lemma avg_fiber [Fintype V] [DecidableEq W] (f : V →ₗ[F] W) (x : V) :
    avg (fun y : V => if f y = f x then (1:ℝ) else 0) = pow2 (-(rk f : ℝ)) := by
  classical
  let := Fintype.ofFinite f.ker
  let := Fintype.ofFinite {v : V // f v = f x}
  have hcard := Fintype.card_congr (fiberEquiv f x)
  have hsum : ∑ y : V, (if f y = f x then (1:ℝ) else 0) =
      Fintype.card {v : V // f v = f x} := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Fintype.card_of_subtype _ (fun _ => by simp)).symm
  rw [avg, hsum, hcard, card_binary f.ker, card_binary V, Nat.cast_pow, Nat.cast_pow]
  change (2:ℝ)^_ / (2:ℝ)^_ = _
  rw [← f.finrank_range_add_finrank_ker, pow_add, pow2_neg, pow2_nat]
  unfold rk
  field_simp

omit [Finite V] in
open Classical in
lemma card_translated_range [Fintype W] (f : V →ₗ[F] W) (x : W) :
    avg (fun y : W => if ∃ v : V, y = x+f v then (1:ℝ) else 0) =
      pow2 (-((Module.finrank F W : ℝ) - rk f)) := by
  classical
  let := Fintype.ofFinite f.range
  let := Fintype.ofFinite {y : W // ∃ v : V, y = x+f v}
  have hcard := (Fintype.card_congr (translatedRange f x))
  have hsum : ∑ y : W, (if ∃ v : V, y = x+f v then (1:ℝ) else 0) =
      Fintype.card {y : W // ∃ v : V, y = x+f v} := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Fintype.card_of_subtype _ (fun _ => by simp)).symm
  rw [avg, hsum, ← hcard, card_binary f.range, card_binary W, Nat.cast_pow, Nat.cast_pow]
  rw [neg_sub, pow2_sub, pow2_nat, pow2_nat]
  rfl

end Linear

section Forms

variable {V : Type*} [AddCommGroup V] [Module F V] [Finite V]

local instance : Module.Finite F V := finiteDimensional_of_finite V

/-- Evaluation on independent linear functionals is onto. -/
lemma eval_independent_surj {I : Type*} [Fintype I]
    (a : I → V →ₗ[F] F) (ha : LinearIndependent F a) :
    Function.Surjective (LinearMap.pi a) := by
  classical
  let B := Module.finBasis F V
  let M : Matrix I (Fin (Module.finrank F V)) F := fun i j => a i (B j)
  have hlin : LinearIndependent F M := by
    let e : (V →ₗ[F] F) ≃ₗ[F] (Fin (Module.finrank F V) → F) :=
      (B.constr F : (Fin (Module.finrank F V) → F) ≃ₗ[F] (V →ₗ[F] F)).symm
    have he : (fun i => e (a i)) = M := by
      funext i j
      exact B.constr_symm_apply F (a i) j
    rw [← he]
    exact ha.map' e.toLinearMap (LinearEquiv.ker e)
  intro y
  obtain ⟨xs, hx⟩ := LinearIndependent.mulVec_surjective hlin y
  refine ⟨∑ j, xs j • B j, ?_⟩
  ext i
  have hh := congrFun hx i
  simpa [LinearMap.pi_apply, Matrix.mulVec, dotProduct, M, mul_comm] using hh

omit [Finite V] in
lemma sum_filter_binary {E : Type*} [Fintype E] (a : E → V →ₗ[F] F)
    (c : E → F) :
    ∑ i, c i • a i = ∑ i ∈ Finset.univ.filter (fun i => c i = 1), a i := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases binary (c i) with h | h <;> simp [h]

omit [Finite V] in
/-- A linear functional zero on the queried kernel is a sum of at most
one copy of each queried label. -/
lemma ker_word {I : Type*} [Fintype I] (a : I → V →ₗ[F] F)
    (q : V →ₗ[F] F) (h : (LinearMap.pi a).ker ≤ q.ker) :
    ∃ s : Finset I, q = ∑ i ∈ s, a i := by
  classical
  rw [LinearMap.ker_pi] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
    (mem_span_of_iInf_ker_le_ker h)
  exact ⟨_, hc.symm.trans (sum_filter_binary a c)⟩

end Forms

end AffineSuperpolynomial
