import Tanglegrams.Bushes

/-! Shrinking the protected set only merges existing hanging subtrees. -/

namespace Tanglegrams

theorem PlaneTree.protect_none_of_no_kept {tree : PlaneTree} {kept : Finset Nat}
    (h : ∀ a ∈ tree.leafOrder, a ∉ kept) : tree.protect kept = none := by
  induction tree with
  | leaf a => simp [PlaneTree.protect, h a (by simp [PlaneTree.leafOrder])]
  | fork left right ihl ihr =>
      simp [PlaneTree.protect,
        ihl (fun a ha => h a (List.mem_append_left _ ha)),
        ihr (fun a ha => h a (List.mem_append_right _ ha))]

namespace ProtectedTree

theorem bush_labels_subset_tree {original : ProtectedTree} {address : AttachmentAddress}
    {bush : PlaneTree} (found : original.bushAt address = some bush) :
    ∀ a ∈ bush.leafOrder, a ∈ original.tree.leafOrder := by
  induction original generalizing address with
  | leaf label => simp [bushAt] at found
  | branch left right hl hr =>
      cases address with
      | nil => simp [bushAt] at found
      | cons direction tail =>
          cases direction
          · intro a ha
            exact List.mem_append_left _ (hl (by simpa [bushAt] using found) a ha)
          · intro a ha
            exact List.mem_append_right _ (hr (by simpa [bushAt] using found) a ha)
  | attach before stored main ih =>
      cases address with
      | nil =>
          have eq : stored = bush := by simpa [bushAt] using found
          subst bush
          cases before <;> simp [tree, PlaneTree.leafOrder] <;> grind
      | cons direction tail =>
          cases direction
          · intro a ha
            have hm := ih (by simpa [bushAt] using found) a ha
            cases before <;> simp [tree, PlaneTree.leafOrder, hm]
          · simp [bushAt] at found

/-- Every old bush is contained in some new bush after removing protection
from an arbitrary subset of labels. -/
theorem bush_exists_after_projection {original new : ProtectedTree}
    {kept retained : Finset Nat} (valid : original.Valid kept) (hsub : retained ⊆ kept)
    (projection : original.tree.protect retained = some new)
    {path : AttachmentAddress} {bush : PlaneTree} (found : original.bushAt path = some bush) :
    ∃ newPath next, new.bushAt newPath = some next ∧
      ∀ a ∈ bush.leafOrder, a ∈ next.leafOrder := by
  induction original generalizing new path with
  | leaf a => simp [bushAt] at found
  | branch left right hl hr =>
      cases pL : left.tree.protect retained with
      | none =>
          cases pR : right.tree.protect retained with
          | none => simp [tree, PlaneTree.protect, pL, pR] at projection
          | some rightNew =>
              have heq : new = .attach true left.tree rightNew := by
                simpa [tree, PlaneTree.protect, pL, pR] using projection.symm
              subst new
              cases path with
              | nil => simp [bushAt] at found
              | cons direction tail =>
                  cases direction
                  · exact ⟨[], left.tree, rfl,
                      bush_labels_subset_tree (original := left) (by simpa [bushAt] using found)⟩
                  · obtain ⟨p, next, hp, hnext⟩ :=
                      hr valid.2 pR (by simpa [bushAt] using found)
                    exact ⟨false :: p, next, hp, hnext⟩
      | some leftNew =>
          cases pR : right.tree.protect retained with
          | none =>
              have heq : new = .attach false right.tree leftNew := by
                simpa [tree, PlaneTree.protect, pL, pR] using projection.symm
              subst new
              cases path with
              | nil => simp [bushAt] at found
              | cons direction tail =>
                  cases direction
                  · obtain ⟨p, next, hp, hnext⟩ :=
                      hl valid.1 pL (by simpa [bushAt] using found)
                    exact ⟨false :: p, next, hp, hnext⟩
                  · exact ⟨[], right.tree, rfl,
                      bush_labels_subset_tree (original := right) (by simpa [bushAt] using found)⟩
          | some rightNew =>
              have heq : new = .branch leftNew rightNew := by
                simpa [tree, PlaneTree.protect, pL, pR] using projection.symm
              subst new
              cases path with
              | nil => simp [bushAt] at found
              | cons direction tail =>
                  cases direction
                  · obtain ⟨p, next, hp, hnext⟩ :=
                      hl valid.1 pL (by simpa [bushAt] using found)
                    exact ⟨false :: p, next, hp, hnext⟩
                  · obtain ⟨p, next, hp, hnext⟩ :=
                      hr valid.2 pR (by simpa [bushAt] using found)
                    exact ⟨true :: p, next, hp, hnext⟩
  | attach before stored main ih =>
      have noneStored : stored.protect retained = none :=
        PlaneTree.protect_none_of_no_kept (fun a ha hr => valid.1 a ha (hsub hr))
      cases pm : main.tree.protect retained with
      | none => cases before <;> simp [tree, PlaneTree.protect, noneStored, pm] at projection
      | some mainNew =>
          have heq : new = .attach before stored mainNew := by
            cases before <;> simpa [tree, PlaneTree.protect, noneStored, pm] using projection.symm
          subst new
          cases path with
          | nil => exact ⟨[], bush, found, fun _a ha => ha⟩
          | cons direction tail =>
              cases direction
              · obtain ⟨p, next, hp, hnext⟩ := ih valid.2 pm (by simpa [bushAt] using found)
                exact ⟨false :: p, next, hp, hnext⟩
              · simp [bushAt] at found

end ProtectedTree
end Tanglegrams
