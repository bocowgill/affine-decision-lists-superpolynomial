module

public import Solution

namespace AffineSuperpolynomial

open Finset

noncomputable section

private def duplicateRows : Fin 2 → Bits 1 := fun _ _ => 1

private def oppositeOffsets : Fin 2 → F := fun i => if i = 0 then 1 else 0

private def bit (b : F) : Bits 1 := fun _ => b

-- The first test is inconsistent. The second mentions two different
-- labels of the same linear row. Its affine offsets are opposite.
private abbrev exampleRules : List (Rule (Fin 2)) :=
  [⟨{(0,0),(1,0)},true⟩, ⟨{(0,1),(1,0)},false⟩, ⟨∅,true⟩]

private theorem fixture_answers :
    evaluateAffinePartial duplicateRows oppositeOffsets exampleRules (bit 0) = some false ∧
    evaluateAffinePartial duplicateRows oppositeOffsets exampleRules (bit 1) = some true := by
  classical
  let h0 := (Finset.univ : Finset (Fin exampleRules.length)).filter (fun i =>
    ∀ l ∈ (exampleRules.get i).test, pairing (duplicateRows l.1) (bit 0) + oppositeOffsets l.1 = l.2)
  let h1 := (Finset.univ : Finset (Fin exampleRules.length)).filter (fun i =>
    ∀ l ∈ (exampleRules.get i).test, pairing (duplicateRows l.1) (bit 1) + oppositeOffsets l.1 = l.2)
  have he0 : h0 = {1, 2} := by
    ext i
    simp only [h0, mem_filter, mem_univ, true_and]
    fin_cases i <;> decide
  have he1 : h1 = {2} := by
    ext i
    simp only [h1, mem_filter, mem_univ, true_and]
    fin_cases i <;> decide
  change firstAnswer h0 (fun i => (exampleRules.get i).label) = some false ∧
    firstAnswer h1 (fun i => (exampleRules.get i).label) = some true
  rw [he0,he1]
  constructor
  · have hx : (1 : Fin exampleRules.length) ∈ ({1, 2} : Finset (Fin exampleRules.length)) :=
      mem_insert_self _ _
    rw [firstAnswer, dite_eq_left ⟨1,hx⟩]
    have hm : min' ({1,2} : Finset (Fin exampleRules.length)) ⟨1,hx⟩ = 1 := by
      apply le_antisymm (min'_le _ _ hx)
      have hh := min'_mem ({1,2} : Finset (Fin exampleRules.length)) ⟨1,hx⟩
      simp only [mem_insert, mem_singleton] at hh
      rcases hh with h|h
      · rw [h]
      · rw [h]
        decide
    rw [hm]
    rfl
  · simp [firstAnswer, exampleRules]

example (x : Bits 1) : evaluateAffinePartial duplicateRows oppositeOffsets [] x = none := by
  simp [evaluateAffinePartial, firstAnswer]

example :
    ∃ w : List (Fin 2), wordVector duplicateRows w = bit 1 ∧ w.length ≤ 2^(28*8) := by
  refine affine_short_word duplicateRows oppositeOffsets (bit 1) exampleRules ?_ 8 (by decide) ?_
  · intro x
    have he : x = bit (x 0) := by
      funext i
      fin_cases i
      rfl
    rcases binary (x 0) with h|h
    · rw [he,h,fixture_answers.1]
      simp [bit,pairing]
    · rw [he,h,fixture_answers.2]
      simp [bit,pairing]
  · decide

end
end AffineSuperpolynomial
