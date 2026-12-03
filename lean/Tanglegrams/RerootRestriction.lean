import Tanglegrams.Restriction
import Tanglegrams.Reroot

/-! Compatibility survives restricting and then changing the root leaf. -/

namespace Tanglegrams
namespace PlaneTree

theorem prune_congr_on_leaves (tree : PlaneTree) {S T : Finset Nat}
    (h : ∀ a ∈ tree.leafOrder, a ∈ S ↔ a ∈ T) : tree.prune S = tree.prune T := by
  induction tree with
  | leaf a =>
      have ha := h a (by simp [leafOrder])
      by_cases hS : a ∈ S
      · simp [prune, hS, ha.mp hS]
      · have hT : a ∉ T := fun ht => hS (ha.mpr ht)
        simp [prune, hS, hT]
  | fork left right ihl ihr =>
      simp only [prune]
      rw [ihl (fun a ha => h a (List.mem_append_left _ ha)),
        ihr (fun a ha => h a (List.mem_append_right _ ha))]

theorem prune_fromSpine_of_mem {S : Finset Nat} {anchor : Nat} (ha : anchor ∈ S)
    (spine : List PlaneTree) :
    (fromSpine anchor spine).prune S =
      some (fromSpine anchor (spine.filterMap (fun sibling => sibling.prune S))) := by
  induction spine with
  | nil => simp [fromSpine, prune, ha]
  | cons sibling inner ih =>
      simp only [fromSpine, prune, ih, List.filterMap_cons]
      cases sibling.prune S <;> rfl

theorem anchor_mem_fromSpine (anchor : Nat) (spine : List PlaneTree) :
    anchor ∈ (fromSpine anchor spine).leafOrder := by
  induction spine with
  | nil => simp [fromSpine, leafOrder]
  | cons sibling inner ih => exact List.mem_append_right _ ih

theorem mem_fromSpine_of_sibling {anchor a : Nat} {spine : List PlaneTree}
    {sibling : PlaneTree} (hs : sibling ∈ spine) (ha : a ∈ sibling.leafOrder) :
    a ∈ (fromSpine anchor spine).leafOrder := by
  induction spine with
  | nil => simp at hs
  | cons x xs ih =>
      rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (ih hs)

theorem anchor_notMem_sibling {anchor : Nat} {spine : List PlaneTree}
    (hn : (fromSpine anchor spine).leafOrder.Nodup)
    {sibling : PlaneTree} (hs : sibling ∈ spine) : anchor ∉ sibling.leafOrder := by
  induction spine with
  | nil => simp at hs
  | cons x xs ih =>
      obtain ⟨_, hInner, hdisj⟩ := List.nodup_append.mp hn
      rcases List.mem_cons.mp hs with rfl | hs
      · intro ha
        exact hdisj anchor ha anchor (anchor_mem_fromSpine anchor xs) rfl
      · exact ih hInner hs

private theorem filterMap_eq_of_pointwise {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filterMap_cons, h x List.mem_cons_self,
        ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem filterMap_prune_eq_on_reroot {anchor oldRoot : Nat}
    (spine : List PlaneTree) (S : Finset Nat)
    (hn : (fromSpine anchor spine).leafOrder.Nodup)
    (hfresh : oldRoot ∉ (fromSpine anchor spine).leafOrder) :
    spine.filterMap (fun t => t.prune (insert oldRoot (S.erase anchor))) =
      spine.filterMap (fun t => t.prune S) := by
  apply filterMap_eq_of_pointwise
  intro t ht
  apply prune_congr_on_leaves
  intro a ha
  have hna : a ≠ anchor := fun he => anchor_notMem_sibling hn ht (he ▸ ha)
  have hno : a ≠ oldRoot := fun he => hfresh (mem_fromSpine_of_sibling ht (he ▸ ha))
  simp [hna, hno]

/-- In the reference model, projection of a common order commutes with moving
the root to a retained leaf. The old root can be retained as a fresh label. -/
theorem reroot_restriction_nonempty {anchor oldRoot : Nat}
    (left right : List PlaneTree) (S : Finset Nat) (ha : anchor ∈ S)
    (hnLeft : (fromSpine anchor left).leafOrder.Nodup)
    (hnRight : (fromSpine anchor right).leafOrder.Nodup)
    (hoLeft : oldRoot ∉ (fromSpine anchor left).leafOrder)
    (hoRight : oldRoot ∉ (fromSpine anchor right).leafOrder)
    (hp : ((fromSpine anchor left).restrictedFrontiers S ∩
      (fromSpine anchor right).restrictedFrontiers S).Nonempty) :
    ((fromSpine oldRoot left.reverse).restrictedFrontiers (insert oldRoot (S.erase anchor)) ∩
      (fromSpine oldRoot right.reverse).restrictedFrontiers (insert oldRoot (S.erase anchor))).Nonempty := by
  obtain ⟨order, horder⟩ := hp
  obtain ⟨hl, hr⟩ := Finset.mem_inter.mp horder
  obtain ⟨unfiltered, hu, heq⟩ := Finset.mem_image.mp hl
  have hn : order.Nodup := by
    rw [← heq]
    exact ((mem_frontiers_perm hu).nodup_iff.mpr hnLeft).filter _
  rw [restrictedFrontiers_eq_prune, prune_fromSpine_of_mem ha] at hl hr
  change order ∈ (fromSpine anchor (left.filterMap fun t => t.prune S)).frontiers at hl
  change order ∈ (fromSpine anchor (right.filterMap fun t => t.prune S)).frontiers at hr
  obtain ⟨pre, post, _, rfl⟩ := (mem_fromSpine_frontiers _ _ _).mp hl
  have hs : ∀ ss : List PlaneTree, HasSpine (fromSpine anchor ss) anchor ss := by
    intro ss
    induction ss with
    | nil => exact .leaf _
    | cons hd _ ih => exact .right ih
  refine ⟨post ++ oldRoot :: pre, ?_⟩
  rw [restrictedFrontiers_eq_prune, restrictedFrontiers_eq_prune,
    prune_fromSpine_of_mem (Finset.mem_insert_self _ _),
    prune_fromSpine_of_mem (Finset.mem_insert_self _ _), List.filterMap_reverse,
    List.filterMap_reverse, filterMap_prune_eq_on_reroot left S hnLeft hoLeft,
    filterMap_prune_eq_on_reroot right S hnRight hoRight]
  exact common_frontier_reroot (hs _) (hs _) hn hl hr

end PlaneTree
end Tanglegrams
