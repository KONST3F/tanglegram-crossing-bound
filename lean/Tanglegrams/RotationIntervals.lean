import Tanglegrams.LocalRotationAssembly
import Tanglegrams.RotationIntervalSupport

/-! Nested intervals, and the actual order within them, in a frontier
assembled from arbitrary choices of the local common rotations. -/

namespace Tanglegrams
namespace Tanglegram

variable (T : Tanglegram)

def ValidLocalOrders (selected : Finset Nat → List Nat) : Prop :=
  ∀ C ∈ T.commonClades, 1 < C.card →
    selected C ∈ T.left.restrictedFrontiers (T.localPorts C) ∧
      selected C ∈ T.right.restrictedFrontiers (T.localPorts C)

private theorem restricted_order_labels {t : PlaneTree} {S : Finset Nat} {o : List Nat}
    (h : o ∈ t.restrictedFrontiers S) : o.toFinset = t.leafLabels ∩ S := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
  have perm := PlaneTree.mem_frontiers_perm hp
  ext a
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    PlaneTree.leafLabels, Finset.mem_inter]
  rw [perm.mem_iff]

theorem assembledOrder_labels (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {C : Finset Nat} (hC : C ∈ T.commonClades) :
    (T.assembledOrder selected C).toFinset = C := by
  rw [restricted_order_labels (T.assembledOrder_mem_restrictions selected valid hC).1]
  exact Finset.inter_eq_right.mpr
    (PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hC).1)

private theorem selected_order_labels (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {B : Finset Nat}
    (hB : B ∈ T.commonClades) (hlarge : 1 < B.card) :
    (selected B).toFinset = T.localPorts B := by
  rw [restricted_order_labels (valid B hB hlarge).1]
  exact Finset.inter_eq_right.mpr (localPorts_subset.trans
    (PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hB).1))

/-- In the assembled word for a common clade, restricting to any smaller
common clade gives exactly that smaller clade's assembled word. -/
theorem assembledOrder_filter_common (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {C B : Finset Nat}
    (hC : C ∈ T.commonClades) (hB : B ∈ T.commonClades) (hsub : C ⊆ B) :
    (T.assembledOrder selected B).filter (fun a => decide (a ∈ C)) =
      T.assembledOrder selected C := by
  by_cases eq : C = B
  · subst B
    apply List.filter_eq_self.mpr
    intro a ha
    have hmem : a ∈ C := by
      rw [← T.assembledOrder_labels selected valid hC]
      exact List.mem_toFinset.mpr ha
    simp [hmem]
  · have hstrict : C ⊂ B := hsub.ssubset_of_ne eq
    have hlarge : 1 < B.card :=
      lt_of_le_of_lt (Finset.card_pos.mpr
        (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp hC).1)) (Finset.card_lt_card hstrict)
    obtain ⟨D, ⟨hD, hCD⟩, _⟩ := exists_unique_localChild_contains hC hB hstrict
    let words : T.LocalChild B → List Nat := fun E => T.assembledOrder selected E.val
    have portLabels := T.selected_order_labels selected valid hB hlarge
    have hrep : portRepresentative D ∈ selected B := List.mem_toFinset.mp (by
      rw [portLabels]
      exact Finset.mem_image_of_mem _ hD)
    have hnd := PlaneTree.nodup_of_mem_restrictedFrontiers T.leftNodup (valid B hB hlarge).1
    have hOthers : ∀ p ∈ selected B, p ≠ portRepresentative D →
        (T.wordAtPort B words p).filter (fun a => decide (a ∈ C)) = [] := by
      intro p hp hne
      have hPort : p ∈ T.localPorts B := by
        rw [← portLabels]
        exact List.mem_toFinset.mpr hp
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hPort
      have hED : E ≠ D := fun h => hne (congrArg portRepresentative h)
      rw [T.wordAtPort_representative words ⟨E, hE⟩]
      apply RotationIntervals.filter_eq_nil_of_disjoint
      change Disjoint (T.assembledOrder selected E).toFinset C
      rw [T.assembledOrder_labels selected valid (mem_localChildren.mp hE).1]
      exact (localChildren_disjoint hE hD hED).mono_right hCD
    rw [T.assembledOrder_eq_flatMap selected hlarge]
    change ((selected B).flatMap (T.wordAtPort B words)).filter _ = _
    rw [RotationIntervals.filter_flatMap_eq_only_block hnd hrep hOthers,
      T.wordAtPort_representative words ⟨D, hD⟩]
    exact assembledOrder_filter_common selected valid hC (mem_localChildren.mp hD).1 hCD
termination_by B.card
decreasing_by exact Finset.card_lt_card (mem_localChildren.mp hD).2.1

/-- The lists before and after a child block are the expansions of the
lists before and after its port in the selected local order. -/
theorem assembledOrder_child_interval (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {B D : Finset Nat}
    (hB : B ∈ T.commonClades) (hlarge : 1 < B.card)
    (hD : D ∈ T.localChildren B) :
    ∃ pre post : List Nat, selected B = pre ++ portRepresentative D :: post ∧
      T.assembledOrder selected B =
        pre.flatMap (T.wordAtPort B (fun E => T.assembledOrder selected E.val)) ++
        T.assembledOrder selected D ++
        post.flatMap (T.wordAtPort B (fun E => T.assembledOrder selected E.val)) := by
  have hrep : portRepresentative D ∈ selected B := List.mem_toFinset.mp (by
    rw [T.selected_order_labels selected valid hB hlarge]
    exact Finset.mem_image_of_mem _ hD)
  obtain ⟨pre, post, hports⟩ := List.append_of_mem hrep
  refine ⟨pre, post, hports, ?_⟩
  rw [T.assembledOrder_eq_flatMap selected hlarge, hports, List.flatMap_append, List.flatMap_cons,
    T.wordAtPort_representative (fun E => T.assembledOrder selected E.val) ⟨D, hD⟩]
  simp [List.append_assoc]

/-- The assembled word of any common subclade appears contiguously, in its
assembled order, in the word of every containing common clade. -/
theorem assembledOrder_interval_common (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {C B : Finset Nat}
    (hC : C ∈ T.commonClades) (hB : B ∈ T.commonClades) (hsub : C ⊆ B) :
    ∃ pre post : List Nat,
      T.assembledOrder selected B = pre ++ T.assembledOrder selected C ++ post := by
  by_cases eq : C = B
  · exact ⟨[], [], by simp [eq]⟩
  · have hstrict : C ⊂ B := hsub.ssubset_of_ne eq
    have hlarge : 1 < B.card :=
      lt_of_le_of_lt (Finset.card_pos.mpr
        (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp hC).1)) (Finset.card_lt_card hstrict)
    obtain ⟨D, ⟨hD, hCD⟩, _⟩ := exists_unique_localChild_contains hC hB hstrict
    obtain ⟨leftPorts, rightPorts, _, hBWord⟩ :=
      T.assembledOrder_child_interval selected valid hB hlarge hD
    obtain ⟨pre, post, hDWord⟩ :=
      assembledOrder_interval_common selected valid hC (mem_localChildren.mp hD).1 hCD
    let words : T.LocalChild B → List Nat := fun E => T.assembledOrder selected E.val
    refine ⟨leftPorts.flatMap (T.wordAtPort B words) ++ pre,
      post ++ rightPorts.flatMap (T.wordAtPort B words), ?_⟩
    rw [hBWord, hDWord]
    simp [words, List.append_assoc]
termination_by B.card
decreasing_by exact Finset.card_lt_card (mem_localChildren.mp hD).2.1

/-- The absolute offset of a common cluster in the assembled global order. -/
noncomputable def assembledOffset (selected : Finset Nat → List Nat) (C : Finset Nat) : Nat :=
  (T.assembledOrder selected T.labels).idxOf ((T.assembledOrder selected C).headD 0)

theorem assembledOffset_eq_prefix_length (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {C : Finset Nat} (hC : C ∈ T.commonClades)
    {pre post : List Nat}
    (hOrder : T.assembledOrder selected T.labels =
      pre ++ T.assembledOrder selected C ++ post) :
    T.assembledOffset selected C = pre.length := by
  have rootFront := (Finset.mem_inter.mp (T.assembledOrder_common selected valid)).1
  have rootN := (PlaneTree.mem_frontiers_perm rootFront).nodup_iff.mpr T.leftNodup
  have hnonempty : T.assembledOrder selected C ≠ [] := by
    intro heq
    have hlabels := T.assembledOrder_labels selected valid hC
    rw [heq, List.toFinset_nil] at hlabels
    exact (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp hC).1).ne_empty hlabels.symm
  cases hChild : T.assembledOrder selected C with
  | nil => exact (hnonempty hChild).elim
  | cons a rest =>
      have hRoot : T.assembledOrder selected T.labels = pre ++ (a :: (rest ++ post)) := by
        simpa [hChild, List.append_assoc] using hOrder
      have hn : (pre ++ (a :: (rest ++ post))).Nodup := hRoot ▸ rootN
      have hnot : a ∉ pre := fun ha =>
        (List.nodup_append.mp hn).2.2 _ ha _ List.mem_cons_self rfl
      simp [assembledOffset, hRoot, hChild, List.idxOf_append_of_notMem hnot]

/-- Composing a child interval with its parent's global interval adds
exactly the number of leaves grafted before that child's port. -/
theorem assembledOffset_child (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) {B D : Finset Nat}
    (hB : B ∈ T.commonClades) (hlarge : 1 < B.card)
    (hD : D ∈ T.localChildren B) :
    ∃ pre post : List Nat, selected B = pre ++ portRepresentative D :: post ∧
      T.assembledOffset selected D = T.assembledOffset selected B +
        (pre.flatMap (T.wordAtPort B (fun E => T.assembledOrder selected E.val))).length := by
  obtain ⟨pre, post, hPorts, hBWord⟩ := T.assembledOrder_child_interval selected valid hB hlarge hD
  obtain ⟨preRoot, postRoot, hRootWord⟩ :=
    T.assembledOrder_interval_common selected valid hB T.labels_mem_commonClades
      (PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hB).1)
  let words : T.LocalChild B → List Nat := fun E => T.assembledOrder selected E.val
  have hRootD : T.assembledOrder selected T.labels =
      (preRoot ++ pre.flatMap (T.wordAtPort B words)) ++ T.assembledOrder selected D ++
        (post.flatMap (T.wordAtPort B words) ++ postRoot) := by
    rw [hRootWord, hBWord]
    simp [words, List.append_assoc]
  refine ⟨pre, post, hPorts, ?_⟩
  rw [T.assembledOffset_eq_prefix_length selected valid (mem_localChildren.mp hD).1 hRootD,
    T.assembledOffset_eq_prefix_length selected valid hB hRootWord, List.length_append]

end Tanglegram
end Tanglegrams
