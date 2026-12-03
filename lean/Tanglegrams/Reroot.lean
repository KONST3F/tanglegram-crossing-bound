import Tanglegrams.Model

/-!
# Rerooting the cyclic leaf order

Attaching a leaf at the old root and moving the root to another leaf reverses
the list of sibling subtrees along their path. The allowed orders then change
by cutting the same cyclic order at the new root.
-/

namespace Tanglegrams
namespace PlaneTree

theorem mem_frontiers_fork {left right : PlaneTree} {order : List Nat} :
    order ∈ (PlaneTree.fork left right).frontiers ↔
      ∃ l ∈ left.frontiers, ∃ r ∈ right.frontiers,
        l ++ r = order ∨ r ++ l = order := by
  change order ∈ (left.frontiers ×ˢ right.frontiers).image (fun p => p.1 ++ p.2) ∪
    (left.frontiers ×ˢ right.frontiers).image (fun p => p.2 ++ p.1) ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro (⟨a, b, ⟨ha, hb⟩, h⟩ | ⟨a, b, ⟨ha, hb⟩, h⟩)
    · exact ⟨a, ha, b, hb, Or.inl h⟩
    · exact ⟨a, ha, b, hb, Or.inr h⟩
  · rintro ⟨a, ha, b, hb, h | h⟩
    · exact Or.inl ⟨a, b, ⟨ha, hb⟩, h⟩
    · exact Or.inr ⟨a, b, ⟨ha, hb⟩, h⟩

/-- The anchor leaf at the end of a path with sibling subtrees listed outside-in. -/
def fromSpine (anchor : Nat) : List PlaneTree → PlaneTree
  | [] => .leaf anchor
  | sibling :: inner => .fork sibling (fromSpine anchor inner)

/-- A placement of the siblings on either side of the anchor. -/
inductive SpinePlacement : List PlaneTree → List Nat → List Nat → Prop
  | nil : SpinePlacement [] [] []
  | before {sibling inner order before after}
      (hw : order ∈ sibling.frontiers) (h : SpinePlacement inner before after) :
      SpinePlacement (sibling :: inner) (order ++ before) after
  | after {sibling inner order before after}
      (hw : order ∈ sibling.frontiers) (h : SpinePlacement inner before after) :
      SpinePlacement (sibling :: inner) before (after ++ order)

namespace SpinePlacement

theorem append {outer inner : List PlaneTree} {a b c d : List Nat}
    (ho : SpinePlacement outer a b) (hi : SpinePlacement inner c d) :
    SpinePlacement (outer ++ inner) (a ++ c) (d ++ b) := by
  induction ho with
  | nil => simpa using hi
  | before hw _ ih =>
      simpa only [List.cons_append, List.append_assoc] using SpinePlacement.before hw ih
  | after hw _ ih =>
      simpa only [List.cons_append, List.append_assoc] using SpinePlacement.after hw ih

theorem reverse {spine : List PlaneTree} {before after : List Nat}
    (h : SpinePlacement spine before after) :
    SpinePlacement spine.reverse after before := by
  induction h with
  | nil => exact .nil
  | before hw _ ih =>
      simpa using ih.append (SpinePlacement.after hw SpinePlacement.nil)
  | after hw _ ih =>
      simpa using ih.append (SpinePlacement.before hw SpinePlacement.nil)

end SpinePlacement

theorem mem_fromSpine_frontiers (anchor : Nat) (spine : List PlaneTree) (order : List Nat) :
    order ∈ (fromSpine anchor spine).frontiers ↔
      ∃ before after, SpinePlacement spine before after ∧ order = before ++ anchor :: after := by
  induction spine generalizing order with
  | nil =>
      constructor
      · intro h
        exact ⟨[], [], .nil, by simpa [fromSpine, frontiers] using h⟩
      · rintro ⟨_, _, h, rfl⟩
        cases h
        simp [fromSpine, frontiers]
  | cons sibling inner ih =>
      rw [fromSpine, mem_frontiers_fork]
      constructor
      · rintro ⟨a, ha, b, hb, heq | heq⟩
        · obtain ⟨pre, post, h, rfl⟩ := (ih b).mp hb
          exact ⟨a ++ pre, post, .before ha h, by simp [← heq, List.append_assoc]⟩
        · obtain ⟨pre, post, h, rfl⟩ := (ih b).mp hb
          exact ⟨pre, post ++ a, .after ha h, by simp [← heq, List.append_assoc]⟩
      · rintro ⟨pre, post, h, rfl⟩
        cases h with
        | before hw h =>
            exact ⟨_, hw, _, (ih _).mpr ⟨_, _, h, rfl⟩,
              Or.inl (by simp [List.append_assoc])⟩
        | after hw h =>
            exact ⟨_, hw, _, (ih _).mpr ⟨_, _, h, rfl⟩,
              Or.inr (by simp [List.append_assoc])⟩

/-- A root-to-leaf path, ignoring the reference orientation at its forks. -/
inductive HasSpine : PlaneTree → Nat → List PlaneTree → Prop
  | leaf (a) : HasSpine (.leaf a) a []
  | left {l r : PlaneTree} {a spine} (h : HasSpine l a spine) :
      HasSpine (.fork l r) a (r :: spine)
  | right {l r : PlaneTree} {a spine} (h : HasSpine r a spine) :
      HasSpine (.fork l r) a (l :: spine)

theorem exists_hasSpine (tree : PlaneTree) {a : Nat} (h : a ∈ tree.leafOrder) :
    ∃ spine, HasSpine tree a spine := by
  induction tree with
  | leaf b =>
      have : a = b := by simpa [leafOrder] using h
      subst b
      exact ⟨[], .leaf a⟩
  | fork left right ihl ihr =>
      rw [leafOrder, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨spine, hs⟩ := ihl h
        exact ⟨right :: spine, .left hs⟩
      · obtain ⟨spine, hs⟩ := ihr h
        exact ⟨left :: spine, .right hs⟩

theorem HasSpine.frontiers_eq {tree : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine tree a spine) : tree.frontiers = (fromSpine a spine).frontiers := by
  induction h with
  | leaf a => rfl
  | left _ ih =>
      ext order
      rw [fromSpine, mem_frontiers_fork, mem_frontiers_fork, ih]
      constructor
      · rintro ⟨l, hl, r, hr, hp⟩
        exact ⟨r, hr, l, hl, hp.symm⟩
      · rintro ⟨r, hr, l, hl, hp⟩
        exact ⟨l, hl, r, hr, hp.symm⟩
  | right _ ih =>
      ext order
      rw [fromSpine, mem_frontiers_fork, mem_frontiers_fork, ih]

/-- The orders on opposite cuts of one unrooted tree. -/
theorem reroot_compatible_orders (oldRoot anchor : Nat) (spine : List PlaneTree)
    (before after : List Nat) (h : SpinePlacement spine before after) :
    (before ++ anchor :: after) ∈ (fromSpine anchor spine).frontiers ∧
      (after ++ oldRoot :: before) ∈ (fromSpine oldRoot spine.reverse).frontiers :=
  ⟨(mem_fromSpine_frontiers _ _ _).mpr ⟨before, after, h, rfl⟩,
    (mem_fromSpine_frontiers _ _ _).mpr ⟨after, before, h.reverse, rfl⟩⟩

/-- Cutting a common layout at a leaf preserves compatibility on the rerooted trees. -/
theorem HasSpine.frontier_reroot {tree : PlaneTree} {anchor oldRoot : Nat}
    {spine : List PlaneTree} {pre post : List Nat} (hs : HasSpine tree anchor spine)
    (hn : (pre ++ anchor :: post).Nodup) (h : pre ++ anchor :: post ∈ tree.frontiers) :
    post ++ oldRoot :: pre ∈ (fromSpine oldRoot spine.reverse).frontiers := by
  have hpre : anchor ∉ pre := fun ha =>
    (List.nodup_append.mp hn).2.2 anchor ha anchor (List.mem_cons_self ..) rfl
  have hpost : anchor ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [hs.frontiers_eq] at h
  obtain ⟨a, b, hab, hsplits⟩ := (mem_fromSpine_frontiers _ _ _).mp h
  obtain ⟨rfl, _, rfl⟩ := (List.append_cons_inj_of_notMem hpre hpost).mp hsplits
  exact (reroot_compatible_orders oldRoot anchor spine pre post hab).2

theorem common_frontier_reroot {left right : PlaneTree} {anchor oldRoot : Nat}
    {leftSpine rightSpine : List PlaneTree} {pre post : List Nat}
    (hl : HasSpine left anchor leftSpine) (hr : HasSpine right anchor rightSpine)
    (hn : (pre ++ anchor :: post).Nodup)
    (hleft : pre ++ anchor :: post ∈ left.frontiers)
    (hright : pre ++ anchor :: post ∈ right.frontiers) :
    post ++ oldRoot :: pre ∈ (fromSpine oldRoot leftSpine.reverse).frontiers ∩
      (fromSpine oldRoot rightSpine.reverse).frontiers :=
  Finset.mem_inter.mpr ⟨hl.frontier_reroot hn hleft, hr.frontier_reroot hn hright⟩

end PlaneTree
end Tanglegrams
