import Tanglegrams.SplitTree
import Tanglegrams.Reroot

/-! Contiguity of a clade in any admissible order and its two boundaries. -/

namespace Tanglegrams
namespace PlaneTree

/-- In every admissible order, a clade occupies one contiguous interval. -/
theorem clade_is_interval {tree : PlaneTree} {C : Finset Nat} {order : List Nat}
    (hC : C ∈ tree.clades) (ho : order ∈ tree.frontiers) :
    ∃ pre middle post : List Nat, order = pre ++ middle ++ post ∧ middle.toFinset = C := by
  induction tree generalizing order with
  | leaf a =>
      have hCeq : C = {a} := by simpa [clades] using hC
      have hoeq : order = [a] := by simpa [frontiers] using ho
      exact ⟨[], [a], [], by simp [hoeq], by simp [hCeq]⟩
  | fork left right hleft hright =>
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact ⟨[], order, [], by simp,
          List.toFinset_eq_of_perm _ _ (mem_frontiers_perm ho)⟩
      obtain ⟨l, hl, r, hr, horder⟩ := mem_frontiers_fork.mp ho
      rcases Finset.mem_union.mp hC with hC | hC
      · obtain ⟨pre, middle, post, hsplit, hmiddle⟩ := hleft hC hl
        rcases horder with horder | horder
        · exact ⟨pre, middle, post ++ r, by simp [← horder, hsplit, List.append_assoc], hmiddle⟩
        · exact ⟨r ++ pre, middle, post, by simp [← horder, hsplit, List.append_assoc], hmiddle⟩
      · obtain ⟨pre, middle, post, hsplit, hmiddle⟩ := hright hC hr
        rcases horder with horder | horder
        · exact ⟨l ++ pre, middle, post, by simp [← horder, hsplit, List.append_assoc], hmiddle⟩
        · exact ⟨pre, middle, post ++ l, by simp [← horder, hsplit, List.append_assoc], hmiddle⟩

end PlaneTree

/-- If an interval contains the middle element but excludes both immediate
neighbours in a cycle, that middle element is its only element. This list
form isolates the part of the interval between the two neighbours. -/
theorem slice_between_neighbours {Port : Type}
    {before after middle : List Port} {b e a : Port}
    (h : before ++ b :: e :: a :: after =
      (before ++ [b]) ++ middle ++ (a :: after)) :
    middle = [e] := by
  have hprefix : (before ++ [b]) ++ ([e] ++ (a :: after)) =
      (before ++ [b]) ++ (middle ++ (a :: after)) := by
    simpa [List.append_assoc] using h
  have hsuffix := List.append_inj_right hprefix rfl
  simpa using List.append_inj_left' hsuffix.symm rfl

end Tanglegrams
