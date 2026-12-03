import Tanglegrams.LocalCladeGeometry
import Tanglegrams.BushGraphOfTrees

/-! Actual pruning preserves incidences of the old bush graph when all of
its matching labels are retained. The protected set may shrink independently. -/

namespace Tanglegrams

/-- Every nonempty induced restriction is again a labelled tanglegram. -/
theorem Tanglegram.exists_induced (T : Tanglegram) (S : Finset Nat)
    (hn : (T.labels ∩ S).Nonempty) :
    ∃ Q : Tanglegram, T.left.prune S = some Q.left ∧
      T.right.prune S = some Q.right ∧ Q.labels = T.labels ∩ S := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨haT, haS⟩ := Finset.mem_inter.mp ha
  have haR : a ∈ T.right.leafLabels := by
    change a ∈ T.right.leafOrder.toFinset
    rw [← T.sameLabels]
    exact haT
  cases hl : T.left.prune S with
  | none => exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp hl) haT haS).elim
  | some l =>
      cases hr : T.right.prune S with
      | none => exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp hr) haR haS).elim
      | some r =>
          have hlabelsL : l.leafOrder.toFinset = T.labels ∩ S :=
            PlaneTree.leafLabels_prune_some hl
          have hlabelsR : r.leafOrder.toFinset = T.labels ∩ S := by
            change r.leafLabels = T.labels ∩ S
            rw [PlaneTree.leafLabels_prune_some hr]
            change T.right.leafOrder.toFinset ∩ S = T.left.leafOrder.toFinset ∩ S
            rw [T.sameLabels]
          exact ⟨⟨l, r, PlaneTree.prune_leafOrder_nodup hl T.leftNodup,
            PlaneTree.prune_leafOrder_nodup hr T.rightNodup,
            hlabelsL.trans hlabelsR.symm⟩, rfl, rfl, hlabelsL⟩

namespace ProtectedTree

theorem bush_has_graftContext {old : ProtectedTree} {path : AttachmentAddress}
    {bush : PlaneTree} (h : old.bushAt path = some bush) :
    ∃ c : PlaneTree.GraftContext, old.tree = c.fill bush := by
  induction old generalizing path with
  | leaf a => simp [bushAt] at h
  | branch left right hl hr =>
      cases path with
      | nil => simp [bushAt] at h
      | cons direction tail =>
          cases direction
          · obtain ⟨c, hc⟩ := hl h
            exact ⟨.left c right.tree, congrArg (fun t => PlaneTree.fork t right.tree) hc⟩
          · obtain ⟨c, hc⟩ := hr h
            exact ⟨.right left.tree c, congrArg (PlaneTree.fork left.tree) hc⟩
  | attach before stored main ih =>
      cases path with
      | nil =>
          have heq : stored = bush := Option.some.inj h
          cases before
          · exact ⟨.right main.tree .hole, congrArg (PlaneTree.fork main.tree) heq⟩
          · exact ⟨.left .hole main.tree, congrArg (fun t => PlaneTree.fork t main.tree) heq⟩
      | cons direction tail =>
          cases direction
          · obtain ⟨c, hc⟩ := ih h
            cases before
            · exact ⟨.left c stored, congrArg (fun t => PlaneTree.fork t stored) hc⟩
            · exact ⟨.right stored c, congrArg (PlaneTree.fork stored) hc⟩
          · simp [bushAt] at h

theorem bush_clade_survives_prune {old : ProtectedTree} {path : AttachmentAddress}
    {bush p : PlaneTree} {S : Finset Nat} (h : old.bushAt path = some bush)
    (hretains : bush.leafLabels ⊆ S) (hpr : old.tree.prune S = some p) :
    bush.leafLabels ∈ p.clades := by
  obtain ⟨c, hc⟩ := bush_has_graftContext h
  apply (PlaneTree.mem_clades_prune_iff hpr).mpr
  refine ⟨bush.leafLabels, ?_, (Finset.inter_eq_left.mpr hretains).symm,
    bush.leafLabels_nonempty⟩
  rw [hc]
  exact c.leafLabels_mem_clades bush

theorem exists_kept_leaf {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) : ∃ a ∈ tree.tree.leafLabels, a ∈ kept := by
  induction tree with
  | leaf a => exact ⟨a, by simp [tree, PlaneTree.leafLabels, PlaneTree.leafOrder], valid⟩
  | branch left right hl _ =>
      obtain ⟨a, ha, hak⟩ := hl valid.1
      exact ⟨a, by simp [tree, ha], hak⟩
  | attach before bush main ih =>
      obtain ⟨a, ha, hak⟩ := ih valid.2
      exact ⟨a, by cases before <;> simp [tree, ha], hak⟩

private theorem root_not_unprotected {tree : ProtectedTree} {kept C : Finset Nat}
    (hvalid : tree.Valid kept) (hU : Disjoint C kept) : C ≠ tree.tree.leafLabels := by
  intro heq
  obtain ⟨a, ha, haK⟩ := exists_kept_leaf hvalid
  exact Finset.disjoint_left.mp hU (heq ▸ ha) haK

/-- Every clade disjoint from the protected set is contained in an actual bush. -/
theorem unprotected_clade_in_bush {tree : ProtectedTree} {kept C : Finset Nat}
    (valid : tree.Valid kept) (hC : C ∈ tree.tree.clades) (hU : Disjoint C kept) :
    ∃ a : tree.BushAddress, C ⊆ a.bush.leafLabels := by
  induction tree with
  | leaf a =>
      have heq : C = ({a} : Finset Nat) := by simpa [tree, PlaneTree.clades] using hC
      exact (root_not_unprotected valid hU
        (by simpa [tree, PlaneTree.leafLabels, PlaneTree.leafOrder] using heq)).elim
  | branch left right hl hr =>
      change C ∈ (PlaneTree.fork left.tree right.tree).clades at hC
      rcases Finset.mem_insert.mp hC with heq | hC
      · exact (root_not_unprotected valid hU heq).elim
      · rcases Finset.mem_union.mp hC with hC | hC
        · obtain ⟨a, ha⟩ := hl valid.1 hC
          let b : (ProtectedTree.branch left right).BushAddress :=
            ⟨false :: a.val, a.bush, a.found⟩
          have heq : b.bush = a.bush := Option.some.inj (b.found.symm.trans a.found)
          exact ⟨b, heq ▸ ha⟩
        · obtain ⟨a, ha⟩ := hr valid.2 hC
          let b : (ProtectedTree.branch left right).BushAddress :=
            ⟨true :: a.val, a.bush, a.found⟩
          have heq : b.bush = a.bush := Option.some.inj (b.found.symm.trans a.found)
          exact ⟨b, heq ▸ ha⟩
  | attach before stored main ih =>
      have hroot := root_not_unprotected valid hU
      have hC' : C ∈ stored.clades ∨ C ∈ main.tree.clades := by
        cases before
        · change C ∈ (PlaneTree.fork main.tree stored).clades at hC
          exact (Finset.mem_union.mp ((Finset.mem_insert.mp hC).resolve_left hroot)).symm
        · change C ∈ (PlaneTree.fork stored main.tree).clades at hC
          exact Finset.mem_union.mp ((Finset.mem_insert.mp hC).resolve_left hroot)
      rcases hC' with hC' | hC'
      · let b : (ProtectedTree.attach before stored main).BushAddress := ⟨[], stored, rfl⟩
        have heq : b.bush = stored := Option.some.inj b.found.symm
        refine ⟨b, ?_⟩
        rw [heq]
        exact PlaneTree.subset_leafOrder_of_mem_clades hC'
      · obtain ⟨a, ha⟩ := ih valid.2 hC'
        let b : (ProtectedTree.attach before stored main).BushAddress :=
          ⟨false :: a.val, a.bush, a.found⟩
        have heq : b.bush = a.bush := Option.some.inj (b.found.symm.trans a.found)
        exact ⟨b, heq ▸ ha⟩

/-- The projected image of a bush can be chosen to contain its full leaf set. -/
theorem exists_bush_address_after_prune {old new : ProtectedTree}
    {kept retained S : Finset Nat} (oldValid : old.Valid kept)
    (newValid : new.Valid retained) (hsub : retained ⊆ kept)
    (hpr : old.tree.prune S = some new.tree) (a : old.BushAddress)
    (hretains : a.bush.leafLabels ⊆ S) :
    ∃ b : new.BushAddress, a.bush.leafLabels ⊆ b.bush.leafLabels := by
  apply unprotected_clade_in_bush newValid (bush_clade_survives_prune a.found hretains hpr)
  exact Finset.disjoint_left.mpr (fun x hx hy =>
    bushAt_not_kept oldValid a.found x (List.mem_toFinset.mp hx) (hsub hy))

end ProtectedTree

namespace ProtectedPair

variable {T Q : Tanglegram} {kept retained : Finset Nat}

/-- The two concrete annotations exist as soon as one label is protected. -/
theorem exists_of_nonempty (T : Tanglegram) {kept : Finset Nat}
    (hn : (T.labels ∩ kept).Nonempty) : Nonempty (ProtectedPair T kept) := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨haT, haK⟩ := Finset.mem_inter.mp ha
  have haR : a ∈ T.right.leafLabels := by
    change a ∈ T.right.leafOrder.toFinset
    rw [← T.sameLabels]
    exact haT
  have hl := T.left.protect_spec kept
  have hr := T.right.protect_spec kept
  cases hpL : T.left.protect kept with
  | none =>
      rw [hpL] at hl
      exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp hl) haT haK).elim
  | some l =>
      cases hpR : T.right.protect kept with
      | none =>
          rw [hpR] at hr
          exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp hr) haR haK).elim
      | some r => exact ⟨⟨l, r, hpL, hpR⟩⟩

/-- Unprotected labels in one of the left clades have the same left bush
whenever that entire clade is unprotected. -/
theorem left_endpoints_eq_of_unprotected_clade (pair : ProtectedPair T kept)
    {C : Finset Nat} (hC : C ∈ T.left.clades) (hU : Disjoint C kept)
    {x y : Unprotected T kept} (hx : x.val ∈ C) (hy : y.val ∈ C) :
    pair.graph.left x = pair.graph.left y := by
  obtain ⟨b, hb⟩ := ProtectedTree.unprotected_clade_in_bush pair.left_spec.2
    (by simpa only [pair.left_spec.1] using hC) hU
  have hN : pair.left.tree.leafOrder.Nodup := by simpa only [pair.left_spec.1] using T.leftNodup
  have hx' : pair.graph.left x = b := by
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label hN (pair.graph.left x).found
      b.found (pair.graph_left_mem x) (List.mem_toFinset.mp (hb hx))
  have hy' : pair.graph.left y = b := by
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label hN (pair.graph.left y).found
      b.found (pair.graph_left_mem y) (List.mem_toFinset.mp (hb hy))
  exact hx'.trans hy'.symm

/-- Unprotected labels in one of the right clades have the same right bush
whenever that entire clade is unprotected. -/
theorem right_endpoints_eq_of_unprotected_clade (pair : ProtectedPair T kept)
    {C : Finset Nat} (hC : C ∈ T.right.clades) (hU : Disjoint C kept)
    {x y : Unprotected T kept} (hx : x.val ∈ C) (hy : y.val ∈ C) :
    pair.graph.right x = pair.graph.right y := by
  obtain ⟨b, hb⟩ := ProtectedTree.unprotected_clade_in_bush pair.right_spec.2
    (by simpa only [pair.right_spec.1] using hC) hU
  have hN : pair.right.tree.leafOrder.Nodup := by simpa only [pair.right_spec.1] using T.rightNodup
  have hx' : pair.graph.right x = b := by
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label hN (pair.graph.right x).found
      b.found (pair.graph_right_mem x) (List.mem_toFinset.mp (hb hx))
  have hy' : pair.graph.right y = b := by
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label hN (pair.graph.right y).found
      b.found (pair.graph_right_mem y) (List.mem_toFinset.mp (hb hy))
  exact hx'.trans hy'.symm

/-- A physical restriction of the decorated trees, retaining the old bush labels. -/
structure PhysicalProjection (pair : ProtectedPair T kept) (reduced : ProtectedPair Q retained) where
  hom : pair.graph.Hom reduced.graph
  left_subset : ∀ a : pair.left.BushAddress,
    a.bush.leafLabels ⊆ (hom.left a).bush.leafLabels
  right_subset : ∀ a : pair.right.BushAddress,
    a.bush.leafLabels ⊆ (hom.right a).bush.leafLabels

/-- Choices of target bushes induce a graph homomorphism when they contain
the original leaves and the matching labels keep the same names. -/
noncomputable def PhysicalProjection.of_containments (pair : ProtectedPair T kept)
    (reduced : ProtectedPair Q retained)
    (labelMap : Unprotected T kept → Unprotected Q retained) (label_eq : ∀ x, (labelMap x).val = x.val)
    (projectLeft : ∀ a : pair.left.BushAddress,
      ∃ b : reduced.left.BushAddress, a.bush.leafLabels ⊆ b.bush.leafLabels)
    (projectRight : ∀ a : pair.right.BushAddress,
      ∃ b : reduced.right.BushAddress, a.bush.leafLabels ⊆ b.bush.leafLabels) :
    PhysicalProjection pair reduced := by
  let leftMap := fun a => Classical.choose (projectLeft a)
  let rightMap := fun a => Classical.choose (projectRight a)
  have leftMem : ∀ a : pair.left.BushAddress, a.bush.leafLabels ⊆ (leftMap a).bush.leafLabels :=
    fun a => Classical.choose_spec (projectLeft a)
  have rightMem : ∀ a : pair.right.BushAddress, a.bush.leafLabels ⊆ (rightMap a).bush.leafLabels :=
    fun a => Classical.choose_spec (projectRight a)
  refine ⟨⟨labelMap, leftMap, rightMap, ?_, ?_⟩, leftMem, rightMem⟩
  · intro x
    let b := leftMap (pair.graph.left x)
    let c := reduced.graph.left (labelMap x)
    change b = c
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label (x := x.val)
      (by simpa only [reduced.left_spec.1] using Q.leftNodup) b.found c.found
      (List.mem_toFinset.mp (leftMem _ (List.mem_toFinset.mpr (pair.graph_left_mem x))))
      (by simpa only [label_eq] using reduced.graph_left_mem (labelMap x))
  · intro x
    let b := rightMap (pair.graph.right x)
    let c := reduced.graph.right (labelMap x)
    change b = c
    apply Subtype.ext
    exact ProtectedTree.bush_address_eq_of_shared_label (x := x.val)
      (by simpa only [reduced.right_spec.1] using Q.rightNodup) b.found c.found
      (List.mem_toFinset.mp (rightMem _ (List.mem_toFinset.mpr (pair.graph_right_mem x))))
      (by simpa only [label_eq] using reduced.graph_right_mem (labelMap x))

/-- The incidence-preserving map for a physical restriction. In contrast with
`graph_projection`, the target tanglegram itself has fewer leaves. -/
noncomputable def graph_restriction (pair : ProtectedPair T kept)
    (reduced : ProtectedPair Q retained) {S : Finset Nat}
    (hL : T.left.prune S = some Q.left) (hR : T.right.prune S = some Q.right)
    (hsub : retained ⊆ kept) (hstay : ∀ a ∈ T.labels, a ∉ kept → a ∈ S) :
    PhysicalProjection pair reduced := by
  have hl : pair.left.tree.prune S = some reduced.left.tree := by
    rw [pair.left_spec.1, reduced.left_spec.1]
    exact hL
  have hr : pair.right.tree.prune S = some reduced.right.tree := by
    rw [pair.right_spec.1, reduced.right_spec.1]
    exact hR
  have hlabels : Q.labels = T.labels ∩ S := PlaneTree.leafLabels_prune_some hL
  let projectLeft (a : pair.left.BushAddress) :=
    ProtectedTree.exists_bush_address_after_prune pair.left_spec.2 reduced.left_spec.2 hsub hl a
      (by intro x hx
          have hx' := ProtectedTree.bush_labels_subset_tree a.found x (List.mem_toFinset.mp hx)
          rw [pair.left_spec.1] at hx'
          exact hstay x (List.mem_toFinset.mpr hx')
            (ProtectedTree.bushAt_not_kept pair.left_spec.2 a.found x (List.mem_toFinset.mp hx)))
  let projectRight (a : pair.right.BushAddress) :=
    ProtectedTree.exists_bush_address_after_prune pair.right_spec.2 reduced.right_spec.2 hsub hr a
      (by intro x hx
          have hx' := ProtectedTree.bush_labels_subset_tree a.found x (List.mem_toFinset.mp hx)
          rw [pair.right_spec.1] at hx'
          have hmem : x ∈ T.labels := by
            change x ∈ T.left.leafOrder.toFinset
            rw [T.sameLabels]
            exact List.mem_toFinset.mpr hx'
          exact hstay x hmem
            (ProtectedTree.bushAt_not_kept pair.right_spec.2 a.found x (List.mem_toFinset.mp hx)))
  let labelMap (x : Unprotected T kept) : Unprotected Q retained := by
    refine ⟨x.val, ?_, fun h => x.property.2 (hsub h)⟩
    rw [hlabels]
    exact Finset.mem_inter.mpr ⟨x.property.1, hstay x.val x.property.1 x.property.2⟩
  exact .of_containments pair reduced labelMap (fun _ => rfl) projectLeft projectRight

end ProtectedPair
end Tanglegrams
