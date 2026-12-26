module

public import Mathlib

@[expose] public noncomputable section

/-! An unconditional superpolynomial lower bound on the number of rules
needed to compute parity from arbitrary affine summaries. -/

namespace AffineSuperpolynomial

open Finset
open scoped BigOperators

universe u

/-- The binary field. -/
abbrev F := ZMod 2

/-- A literal specifies the desired binary value of an actual label. -/
abbrev Literal (ι : Type u) := ι × F

/-- A single conjunction test with a constant Boolean answer. -/
structure Rule (ι : Type u) where
  test : Finset (Literal ι)
  label : Bool

open Classical in
/-- Return the label of the smallest matching index, with no answer when
the set of matching indices is empty. -/
def firstAnswer {m : ℕ} (hits : Finset (Fin m)) (label : Fin m → Bool) : Option Bool :=
  if h : hits.Nonempty then some (label (hits.min' h)) else none

/-- The full binary input cube or its coefficient vectors. -/
abbrev Bits (n : ℕ) := Fin n → F

/-- The binary dot product, which evaluates a parity. -/
def pairing {n : ℕ} (a x : Bits n) : F := ∑ i, a i * x i

/-- The sum of the actual dictionary rows indexed by a word. -/
def wordVector {ι : Type u} {E : Type*} [AddCommMonoid E] (a : ι → E) (w : List ι) : E :=
  (w.map a).sum

/-- The least length of an actual-label word representing the target.
The covering-list hypothesis ensures the minimum is attained. -/
def xorDistance {ι : Type u} {n : ℕ} (A : ι → Bits n) (p : Bits n) : ℕ :=
  sInf {k : ℕ | ∃ w : List ι, wordVector A w = p ∧ w.length = k}

open Classical in
/-- The least index whose full test is satisfied. An uncovered input
gets no answer. An unconditional default is a rule with an empty test. -/
def evaluateAffinePartial {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (rules : List (Rule ι)) (x : Bits n) : Option Bool :=
  let hits := (Finset.univ : Finset (Fin rules.length)).filter fun i =>
    ∀ l ∈ (rules.get i).test, pairing (A l.1) x + offset l.1 = l.2
  firstAnswer hits (fun i => (rules.get i).label)

/-- An exact finite bound, parameterized by an integer square covering
the binary logarithm of the rule count. -/
theorem affine_short_word {ι : Type u} {n : ℕ} (A : ι → Bits n) (offset : ι → F)
    (p : Bits n) (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0)))
    (k : ℕ) (hk : 8 ≤ k) (hL : rules.length ≤ 2^(k*k)) :
    ∃ w : List ι, wordVector A w = p ∧ w.length ≤ 2^(28*k) := by
  sorry

/-- Arbitrary affine dictionaries and signed conjunctions. The logarithms
are base two, and the final rule is included in the length. -/
theorem affine_superpolynomial_lower_bound {ι : Type u} {n : ℕ}
    (A : ι → Bits n) (offset : ι → F) (p : Bits n) (hp : p ≠ 0)
    (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0))) :
    (Real.logb 2 (2*(xorDistance A p : ℝ)))^2 ≤ 65536 * Real.logb 2 rules.length := by
  sorry

/-- Direct exponential form of the log-squared lower bound. -/
theorem affine_rule_count_lower_bound {ι : Type u} {n : ℕ}
    (A : ι → Bits n) (offset : ι → F) (p : Bits n) (hp : p ≠ 0)
    (rules : List (Rule ι))
    (hc : ∀ x, evaluateAffinePartial A offset rules x = some (decide (pairing p x ≠ 0))) :
    (2:ℝ)^((Real.logb 2 (2*(xorDistance A p : ℝ)))^2 / 65536) ≤ rules.length := by
  sorry

end AffineSuperpolynomial
