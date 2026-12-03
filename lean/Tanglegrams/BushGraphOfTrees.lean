import Tanglegrams.BushProjection
import Tanglegrams.GapAssignments

/-! The matching graph of decorated trees, and its maps upon forgetting protection. -/

namespace Tanglegrams
namespace ProtectedTree

theorem bush_address_eq_of_shared_label {tree : ProtectedTree} {p q : AttachmentAddress}
    {a b : PlaneTree} {x : Nat} (hn : tree.tree.leafOrder.Nodup)
    (hp : tree.bushAt p = some a) (hq : tree.bushAt q = some b)
    (hxa : x ∈ a.leafOrder) (hxb : x ∈ b.leafOrder) : p = q := by
  induction tree generalizing p q with
  | leaf label => simp [bushAt] at hp
  | branch left right hl hr =>
      obtain ⟨hlN, hrN, hneq⟩ := List.nodup_append.mp hn
      cases p with
      | nil => simp [bushAt] at hp
      | cons s p =>
          cases q with
          | nil => simp [bushAt] at hq
          | cons t q =>
              cases s <;> cases t
              · exact congrArg (false :: ·) (hl hlN hp hq)
              · exact (hneq x (bush_labels_subset_tree (original := left) hp x hxa)
                  x (bush_labels_subset_tree (original := right) hq x hxb) rfl).elim
              · exact (hneq x (bush_labels_subset_tree (original := left) hq x hxb)
                  x (bush_labels_subset_tree (original := right) hp x hxa) rfl).elim
              · exact congrArg (true :: ·) (hr hrN hp hq)
  | attach before stored main ih =>
      have hjoin : (stored.leafOrder ++ main.tree.leafOrder).Nodup := by
        cases before
        · exact List.nodup_append_comm.mp hn
        · exact hn
      obtain ⟨_, hmN, hneq⟩ := List.nodup_append.mp hjoin
      cases p with
      | nil =>
          cases q with
          | nil => rfl
          | cons t q =>
              cases t
              · have eqa : stored = a := Option.some.inj hp
                exact (hneq x (eqa ▸ hxa) x
                  (bush_labels_subset_tree (original := main) hq x hxb) rfl).elim
              · simp [bushAt] at hq
      | cons s p =>
          cases s
          · cases q with
            | nil =>
                have eqb : stored = b := Option.some.inj hq
                exact (hneq x (eqb ▸ hxb) x
                  (bush_labels_subset_tree (original := main) hp x hxa) rfl).elim
            | cons t q =>
                cases t
                · exact congrArg (false :: ·) (ih hmN hp hq)
                · simp [bushAt] at hq
          · simp [bushAt] at hp

/-- An address known to hold a bush. -/
abbrev BushAddress (tree : ProtectedTree) := {path : AttachmentAddress // ∃ bush, tree.bushAt path = some bush}

noncomputable def BushAddress.bush {tree : ProtectedTree} (address : tree.BushAddress) : PlaneTree :=
  Classical.choose address.property

theorem BushAddress.found {tree : ProtectedTree} (address : tree.BushAddress) :
    tree.bushAt address.val = some address.bush := Classical.choose_spec address.property

theorem exists_bush_address {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    {x : Nat} (hx : x ∈ tree.tree.leafOrder) (hkept : x ∉ kept) :
    ∃ a : tree.BushAddress, x ∈ a.bush.leafOrder := by
  obtain ⟨path, bush, cluster, found, hMem⟩ := exists_attachment_of_unkept valid hx hkept
  let a : tree.BushAddress := ⟨path, bush, bushAt_of_attachmentAt found⟩
  have heq : a.bush = bush :=
    Option.some.inj (a.found.symm.trans (bushAt_of_attachmentAt found))
  exact ⟨a, heq ▸ hMem⟩

theorem exists_projected_bush_address {old new : ProtectedTree} {kept retained : Finset Nat}
    (valid : old.Valid kept) (hsub : retained ⊆ kept)
    (projection : old.tree.protect retained = some new) (a : old.BushAddress) :
    ∃ b : new.BushAddress, ∀ x ∈ a.bush.leafOrder, x ∈ b.bush.leafOrder := by
  obtain ⟨path, bush, found, hMem⟩ := bush_exists_after_projection valid hsub projection a.found
  let b : new.BushAddress := ⟨path, bush, found⟩
  have heq : b.bush = bush := Option.some.inj (b.found.symm.trans found)
  exact ⟨b, fun x hx => heq ▸ hMem x hx⟩

end ProtectedTree

/-- The two protected-tree annotations realized by a tanglegram. -/
structure ProtectedPair (T : Tanglegram) (kept : Finset Nat) where
  left : ProtectedTree
  right : ProtectedTree
  leftProtect : T.left.protect kept = some left
  rightProtect : T.right.protect kept = some right

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

theorem left_spec : pair.left.tree = T.left ∧ pair.left.Valid kept := by
  have h := T.left.protect_spec kept
  rw [pair.leftProtect] at h
  exact ⟨h.1, h.2.2⟩

theorem right_spec : pair.right.tree = T.right ∧ pair.right.Valid kept := by
  have h := T.right.protect_spec kept
  rw [pair.rightProtect] at h
  exact ⟨h.1, h.2.2⟩

abbrev Unprotected (T : Tanglegram) (kept : Finset Nat) :=
  {a : Nat // a ∈ T.labels ∧ a ∉ kept}

private theorem left_address (x : Unprotected T kept) :
    ∃ a : pair.left.BushAddress, x.val ∈ a.bush.leafOrder :=
  ProtectedTree.exists_bush_address pair.left_spec.2
    (by simpa only [pair.left_spec.1] using List.mem_toFinset.mp x.property.1) x.property.2

private theorem right_address (x : Unprotected T kept) :
    ∃ a : pair.right.BushAddress, x.val ∈ a.bush.leafOrder :=
  ProtectedTree.exists_bush_address pair.right_spec.2
    (by simpa only [pair.right_spec.1] using
      List.mem_toFinset.mp (T.sameLabels ▸ x.property.1)) x.property.2

/-- The actual graph of matched bushes, not an arbitrary abstract graph. -/
noncomputable def graph :
    BushGraph (Unprotected T kept) pair.left.BushAddress pair.right.BushAddress where
  left := fun x => Classical.choose (pair.left_address x)
  right := fun x => Classical.choose (pair.right_address x)

theorem graph_left_mem (x : Unprotected T kept) : x.val ∈ (pair.graph.left x).bush.leafOrder :=
  Classical.choose_spec (pair.left_address x)

theorem graph_right_mem (x : Unprotected T kept) : x.val ∈ (pair.graph.right x).bush.leafOrder :=
  Classical.choose_spec (pair.right_address x)

/-- Incidence-preserving map obtained by choosing fewer protected labels. -/
noncomputable def graph_projection {retained : Finset Nat}
    (reduced : ProtectedPair T retained) (hsub : retained ⊆ kept) :
    pair.graph.Hom reduced.graph := by
  let projectLeft := ProtectedTree.exists_projected_bush_address pair.left_spec.2 hsub
    (by simpa only [pair.left_spec.1] using reduced.leftProtect)
  let projectRight := ProtectedTree.exists_projected_bush_address pair.right_spec.2 hsub
    (by simpa only [pair.right_spec.1] using reduced.rightProtect)
  refine ⟨fun x => ⟨x.val, x.property.1, fun h => x.property.2 (hsub h)⟩,
    fun a => Classical.choose (projectLeft a), fun a => Classical.choose (projectRight a), ?_, ?_⟩
  · intro x
    let y : Unprotected T retained := ⟨x.val, x.property.1, fun h => x.property.2 (hsub h)⟩
    let image := Classical.choose (projectLeft (pair.graph.left x))
    let actual := reduced.graph.left y
    change image = actual
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label (x := x.val)
      (by simpa only [reduced.left_spec.1] using T.leftNodup) image.found actual.found
      (Classical.choose_spec (projectLeft (pair.graph.left x)) _ (pair.graph_left_mem x))
      (reduced.graph_left_mem y)
  · intro x
    let y : Unprotected T retained := ⟨x.val, x.property.1, fun h => x.property.2 (hsub h)⟩
    let image := Classical.choose (projectRight (pair.graph.right x))
    let actual := reduced.graph.right y
    change image = actual
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label (x := x.val)
      (by simpa only [reduced.right_spec.1] using T.rightNodup) image.found actual.found
      (Classical.choose_spec (projectRight (pair.graph.right x)) _ (pair.graph_right_mem x))
      (reduced.graph_right_mem y)

end ProtectedPair
end Tanglegrams
