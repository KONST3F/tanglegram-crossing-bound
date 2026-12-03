import Tanglegrams.AttachmentPortProjection
import Tanglegrams.ProjectedConflict
import Tanglegrams.RerootBushProjection
import Tanglegrams.KuratowskiInsertion

/-!
# Physical four-port projection

The virtual old root is represented by none. A physical side is a clade
or its complement in the augmented cyclic tree. Only membership of the
four selected terminals on that side is recorded.
-/

namespace Tanglegrams
namespace FourPort

/-- The four ports of the local configuration. The terminal b becomes
the new root, while a becomes the unprotected matching label. -/
structure Representatives where
  a : Option Nat
  b : Option Nat
  c : Option Nat
  d : Option Nat
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

def Representatives.ports (r : Representatives) : Finset (Option Nat) :=
  {r.a, r.b, r.c, r.d}

@[simp] theorem Representatives.a_mem (r : Representatives) : r.a ∈ r.ports := by
  simp [Representatives.ports]

@[simp] theorem Representatives.b_mem (r : Representatives) : r.b ∈ r.ports := by
  simp [Representatives.ports]

@[simp] theorem Representatives.c_mem (r : Representatives) : r.c ∈ r.ports := by
  simp [Representatives.ports]

@[simp] theorem Representatives.d_mem (r : Representatives) : r.d ∈ r.ports := by
  simp [Representatives.ports]

/-- Replace the virtual old root by its fresh matching label. -/
def name (oldRoot : Nat) (port : Option Nat) : Nat := port.getD oldRoot

/-- A set of original leaves is supported on one side of a physical edge,
and among the designated terminals that side meets exactly the selected set. -/
def PhysicalSide (tree : PlaneTree) (carried : Finset Nat)
    (ports selected : Finset (Option Nat)) : Prop :=
  ∃ H ∈ tree.clades,
    (carried ⊆ H ∧ H.image some ∩ ports = selected) ∨
      (Disjoint carried H ∧ ports \ H.image some = selected)

/-- The marked old bush lies on the pendant of a single selected terminal. -/
def PendantWitness {T : Tanglegram} {kept : Finset Nat} (source : ProtectedPair T kept)
    (v : source.BushVertex) (ports : Finset (Option Nat)) (z : Option Nat) : Prop :=
  PhysicalSide (source.treeOf v).tree (source.bushOf v).leafLabels ports {z}

/-- The left tree realizes the side containing c and d of the four-port split. -/
def StemWitness (T : Tanglegram) (ports : Finset (Option Nat)) (c d : Option Nat) : Prop :=
  PhysicalSide T.left ∅ ports {c, d}

theorem stemWitness_of_clade {T : Tanglegram} {H : Finset Nat} (clade : H ∈ T.left.clades)
    {ports : Finset (Option Nat)} {c d : Option Nat}
    (side : H.image some ∩ ports = {c, d} ∨ ports \ H.image some = {c, d}) :
    StemWitness T ports c d := by
  exact ⟨H, clade, side.imp (fun h => ⟨Finset.empty_subset _, h⟩) (fun h => ⟨by simp, h⟩)⟩

/-- A transported side is an actual clade in the rooted result. -/
def RootedSide (tree : PlaneTree) (carried : Finset Nat)
    (ports selected : Finset (Option Nat)) (removed : Option Nat) (oldRoot : Nat) : Prop :=
  ∃ H ∈ tree.clades, carried ⊆ H ∧
    ∀ p ∈ ports, p ≠ removed → (name oldRoot p ∈ H ↔ p ∈ selected)

theorem PhysicalSide.at_old_root {tree : PlaneTree} {carried : Finset Nat}
    {ports selected : Finset (Option Nat)} (side : PhysicalSide tree carried ports selected)
    (rootMem : none ∈ ports) (rootNot : none ∉ selected) (oldRoot : Nat) :
    RootedSide tree carried ports selected none oldRoot := by
  obtain ⟨H, hH, forward | backward⟩ := side
  · refine ⟨H, hH, forward.1, ?_⟩
    intro p hp notRoot
    cases p with
    | none => exact (notRoot rfl).elim
    | some x =>
        rw [← forward.2]
        simp [name, hp]
  · apply (rootNot ?_).elim
    rw [← backward.2]
    exact Finset.mem_sdiff.mpr ⟨rootMem, by simp⟩

/-- Cutting at a real terminal turns the designated side into a rooted
clade that carries all of its old bush labels. -/
theorem PhysicalSide.at_new_root {tree : PlaneTree} {carried : Finset Nat}
    {ports selected : Finset (Option Nat)} {b oldRoot : Nat} {spine : List PlaneTree}
    (side : PhysicalSide tree carried ports selected)
    (shape : tree.HasSpine b spine) (unique : tree.leafOrder.Nodup)
    (fresh : oldRoot ∉ tree.leafLabels) (within : carried ⊆ tree.leafLabels)
    (representatives : ∀ p ∈ ports, ∀ x, p = some x → x ∈ tree.leafLabels)
    (rootMem : some b ∈ ports) (rootNot : some b ∉ selected) :
    RootedSide (PlaneTree.fromSpine oldRoot spine.reverse) carried
      ports selected (some b) oldRoot := by
  obtain ⟨H, hH, forward | backward⟩ := side
  · have notB : b ∉ H := fun h =>
      rootNot (forward.2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h, rootMem⟩)
    refine ⟨H, shape.reroot_preserves_clade oldRoot hH notB, forward.1, ?_⟩
    intro p hp _
    rw [← forward.2]
    cases p with
    | none =>
        have hOld : oldRoot ∉ H := fun h => fresh (PlaneTree.subset_leafOrder_of_mem_clades hH h)
        simp [name, hOld]
    | some x => simp [name, hp]
  · have bH : b ∈ H := by
      by_contra hb
      apply rootNot
      rw [← backward.2]
      exact Finset.mem_sdiff.mpr ⟨rootMem, by simpa using hb⟩
    let K := insert oldRoot (tree.leafLabels \ H)
    refine ⟨K, shape.reroot_complement_clade unique oldRoot hH bH, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨within hx, fun h => Finset.disjoint_left.mp backward.1 hx h⟩)
    · intro p hp _
      rw [← backward.2]
      cases p with
      | none => simp [name, K, hp]
      | some x =>
          have present := representatives (some x) hp x rfl
          have neq : x ≠ oldRoot := fun e => fresh (e ▸ present)
          simp [name, K, hp, present, neq]

private theorem tree_valid {T : Tanglegram} {kept : Finset Nat} (P : ProtectedPair T kept)
    (v : P.BushVertex) : (P.treeOf v).Valid kept := by
  cases v
  · exact P.left_spec.2
  · exact P.right_spec.2

private theorem tree_unique {T : Tanglegram} {kept : Finset Nat} (P : ProtectedPair T kept)
    (v : P.BushVertex) : (P.treeOf v).tree.leafOrder.Nodup := by
  cases v
  · simpa only [ProtectedPair.treeOf, P.left_spec.1] using T.leftNodup
  · simpa only [ProtectedPair.treeOf, P.right_spec.1] using T.rightNodup

private theorem tree_labels {T : Tanglegram} {kept : Finset Nat} (P : ProtectedPair T kept)
    (v : P.BushVertex) : (P.treeOf v).tree.leafLabels = T.labels := by
  cases v
  · exact congrArg PlaneTree.leafLabels P.left_spec.1
  · rw [ProtectedPair.treeOf, P.right_spec.1, PlaneTree.leafLabels, ← T.sameLabels]
    rfl

private theorem prune_skeleton {T : Tanglegram} {kept : Finset Nat} (P : ProtectedPair T kept)
    (v : P.BushVertex) : (P.treeOf v).tree.prune kept = some ((P.treeOf v).skeleton) := by
  cases v with
  | inl v =>
      have h := T.left.protect_spec kept
      rw [P.leftProtect] at h
      simpa only [ProtectedPair.treeOf, P.left_spec.1] using h.2.1
  | inr v =>
      have h := T.right.protect_spec kept
      rw [P.rightProtect] at h
      simpa only [ProtectedPair.treeOf, P.right_spec.1] using h.2.1

private theorem cluster_subset_kept {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (v : P.BushVertex) :
    (P.clusterOf v).leafLabels ⊆ kept := by
  intro x hx
  have inSkel : x ∈ (P.treeOf v).skeleton.leafLabels :=
    List.mem_toFinset.mpr (ProtectedTree.cluster_label_mem_skeleton (P.vertex_attachment v)
      (List.mem_toFinset.mp hx))
  rw [ProtectedTree.valid_skeleton_leafLabels (tree_valid P v)] at inSkel
  exact (Finset.mem_inter.mp inSkel).2

private theorem physical_name_inter {H E kept : Finset Nat} {ports : Finset (Option Nat)}
    (labels : H ∩ kept = E) (included : ∀ a, some a ∈ ports → a ∈ kept) :
    H.image some ∩ ports = E.image some ∩ ports := by
  ext p
  cases p with
  | none => simp
  | some a =>
      by_cases hp : some a ∈ ports
      · have hk := included a hp
        have h : a ∈ H ↔ a ∈ E := by rw [← labels]; simp [hk]
        simp [hp, h]
      · simp [hp]

private theorem physical_name_compl {H E kept : Finset Nat} {ports : Finset (Option Nat)}
    (labels : H ∩ kept = E) (included : ∀ a, some a ∈ ports → a ∈ kept) :
    ports \ H.image some = ports \ E.image some := by
  ext p
  by_cases hp : p ∈ ports
  · have h := Finset.ext_iff.mp (physical_name_inter labels included) p
    simpa [hp] using h.not
  · simp [hp]

/-- Realize a pendant using the attachment split itself. -/
theorem pendantWitness_of_attachment {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (v : P.BushVertex)
    {ports : Finset (Option Nat)} {z : Option Nat}
    (included : ∀ a, some a ∈ ports → a ∈ kept)
    (endSide : (P.clusterOf v).leafLabels.image some ∩ ports = {z} ∨
      ports \ (P.clusterOf v).leafLabels.image some = {z}) :
    PendantWitness P v ports z := by
  rcases endSide with forward | backward
  · obtain ⟨H, hH, carries, labels⟩ :=
      ProtectedTree.clade_covering_attachment (tree_valid P v) (P.vertex_attachment v)
    exact ⟨H, hH, Or.inl ⟨carries, (physical_name_inter labels included).trans forward⟩⟩
  · obtain ⟨H, hH, apart, labels⟩ :=
      ProtectedTree.clade_beside_attachment (tree_valid P v) (tree_unique P v) (P.vertex_attachment v)
    exact ⟨H, hH, Or.inr ⟨apart.symm, (physical_name_compl labels included).trans backward⟩⟩

/-- A bush at or below a clade of the protected skeleton projects to the
pendant obtained by keeping one terminal on that side. -/
theorem pendantWitness_of_below {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (v : P.BushVertex)
    {E : Finset Nat} (clade : E ∈ (P.treeOf v).skeleton.clades)
    (below : (P.clusterOf v).leafLabels ⊆ E)
    {ports : Finset (Option Nat)} {z : Option Nat}
    (included : ∀ a, some a ∈ ports → a ∈ kept)
    (endSide : E.image some ∩ ports = {z}) : PendantWitness P v ports z := by
  by_cases eq : (P.clusterOf v).leafLabels = E
  · exact pendantWitness_of_attachment P v included (Or.inl (eq.symm ▸ endSide))
  obtain ⟨parent, hParent, bushInParent, parentLabels⟩ :=
    ProtectedTree.clade_covering_attachment (tree_valid P v) (P.vertex_attachment v)
  obtain ⟨H, hH, hE⟩ := PlaneTree.clade_lifts_of_prune (prune_skeleton P v) clade
  have hin : parent ⊆ H := by
    rcases PlaneTree.clades_laminar (tree_unique P v) hParent hH with h | h | apart
    · exact h
    · exact (eq (Finset.Subset.antisymm below (by
        rw [hE, ← parentLabels]
        exact Finset.inter_subset_inter h (fun _ hx => hx)))).elim
    · obtain ⟨a, ha⟩ := (P.clusterOf v).leafLabels_nonempty
      have parentProtected : a ∈ parent ∩ kept := parentLabels.symm ▸ ha
      have hProtect : a ∈ H ∩ kept := hE ▸ below ha
      exact (Finset.disjoint_left.mp apart (Finset.mem_inter.mp parentProtected).1
        (Finset.mem_inter.mp hProtect).1).elim
  exact ⟨H, hH, Or.inl ⟨bushInParent.trans hin, (physical_name_inter hE.symm included).trans endSide⟩⟩

/-- The complementary direction of a protected clade contains a bush
whose cluster is disjoint from that clade or contains it. -/
theorem pendantWitness_of_outside {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (v : P.BushVertex)
    {E : Finset Nat} (clade : E ∈ (P.treeOf v).skeleton.clades)
    (outside : Disjoint (P.clusterOf v).leafLabels E ∨ E ⊆ (P.clusterOf v).leafLabels)
    {ports : Finset (Option Nat)} {z : Option Nat}
    (included : ∀ a, some a ∈ ports → a ∈ kept)
    (endSide : ports \ E.image some = {z}) : PendantWitness P v ports z := by
  by_cases eq : (P.clusterOf v).leafLabels = E
  · exact pendantWitness_of_attachment P v included (Or.inr (eq.symm ▸ endSide))
  obtain ⟨H, hH, hE⟩ := PlaneTree.clade_lifts_of_prune (prune_skeleton P v) clade
  have apart : Disjoint (P.bushOf v).leafLabels H := by
    apply Finset.disjoint_left.mpr
    intro x hx hxH
    obtain ⟨y, hy⟩ := PlaneTree.nonempty_of_mem_clades clade
    have hKeep : y ∈ H ∩ kept := hE ▸ hy
    have hCluster : (P.clusterOf v).leafLabels ⊆ H :=
      ProtectedTree.attachment_cluster_subset_of_clade (tree_valid P v) (tree_unique P v)
        (P.vertex_attachment v) hH hx hxH (Finset.mem_inter.mp hKeep).1 (Finset.mem_inter.mp hKeep).2
    have incl : (P.clusterOf v).leafLabels ⊆ E := by
      intro a ha
      rw [hE]
      exact Finset.mem_inter.mpr ⟨hCluster ha, cluster_subset_kept P v ha⟩
    rcases outside with disjoint | larger
    · obtain ⟨a, ha⟩ := (P.clusterOf v).leafLabels_nonempty
      exact Finset.disjoint_left.mp disjoint ha (incl ha)
    · exact eq (Finset.Subset.antisymm incl larger)
  exact ⟨H, hH, Or.inr ⟨apart, (physical_name_compl hE.symm included).trans endSide⟩⟩

/-- A clade of the protected left skeleton realizes either side of the
common four-port split. -/
theorem stemWitness_of_skeleton_clade {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) {E : Finset Nat} (hE : E ∈ P.left.skeleton.clades)
    {ports : Finset (Option Nat)} {c d : Option Nat}
    (included : ∀ a, some a ∈ ports → a ∈ kept)
    (endSide : E.image some ∩ ports = {c, d} ∨ ports \ E.image some = {c, d}) :
    StemWitness T ports c d := by
  have h := T.left.protect_spec kept
  rw [P.leftProtect] at h
  obtain ⟨H, hH, labels⟩ := PlaneTree.clade_lifts_of_prune h.2.1 hE
  exact stemWitness_of_clade hH (endSide.imp
    (fun hc => (physical_name_inter labels.symm included).trans hc)
    (fun hc => (physical_name_compl labels.symm included).trans hc))

private theorem old_bush_inside_tree {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (v : P.BushVertex) :
    (P.bushOf v).leafLabels ⊆ (P.treeOf v).tree.leafLabels := by
  intro x hx
  exact List.mem_toFinset.mpr (ProtectedTree.bush_labels_subset_tree
    (P.vertex_bushAt v) x (List.mem_toFinset.mp hx))

private theorem image_contains_old_bush {T R : Tanglegram} {kept retained : Finset Nat}
    (P : ProtectedPair T kept) (Q : ProtectedPair R retained)
    (project : ProtectedPair.PhysicalProjection P Q) (v : P.BushVertex) :
    (P.bushOf v).leafLabels ⊆ (Q.bushOf (project.hom.bush v)).leafLabels := by
  cases v with
  | inl a => exact project.left_subset a
  | inr a => exact project.right_subset a

/-- On removing protection from the distinguished terminal, the whole
pendant clade goes into the same actual bush as that terminal. -/
private theorem image_meets_bridge {T R : Tanglegram} {kept retained : Finset Nat}
    (P : ProtectedPair T kept) (Q : ProtectedPair R retained)
    (project : ProtectedPair.PhysicalProjection P Q)
    (bridge : ProtectedPair.Unprotected R retained) (v : P.BushVertex)
    {H : Finset Nat} (clade : H ∈ (Q.treeOf (project.hom.bush v)).tree.clades)
    (carry : (P.bushOf v).leafLabels ⊆ H) (bridgeHere : bridge.val ∈ H)
    (noProtected : Disjoint H retained) :
    SplitAssembly.atLabel Q.graph bridge (project.hom.bush v) := by
  obtain ⟨x, hx⟩ := (P.bushOf v).leafLabels_nonempty
  have hxImage := image_contains_old_bush P Q project v hx
  have hxH := carry hx
  cases v with
  | inl old =>
      let actual : Q.left.BushAddress := project.hom.left old
      have hC : H ∈ Q.left.tree.clades := clade
      obtain ⟨whole, includes⟩ :=
        ProtectedTree.unprotected_clade_in_bush Q.left_spec.2 hC noProtected
      have unique : Q.left.tree.leafOrder.Nodup := by
        simpa only [Q.left_spec.1] using R.leftNodup
      have e1 : actual = whole := by
        apply Subtype.ext
        exact ProtectedTree.bush_address_eq_of_shared_label unique actual.found whole.found
          (List.mem_toFinset.mp hxImage) (List.mem_toFinset.mp (includes hxH))
      have e2 : whole = Q.graph.left bridge := by
        apply Subtype.ext
        exact ProtectedTree.bush_address_eq_of_shared_label unique whole.found
          (Q.graph.left bridge).found (List.mem_toFinset.mp (includes bridgeHere))
          (Q.graph_left_mem bridge)
      exact Or.inl (congrArg Sum.inl (e1.trans e2))
  | inr old =>
      let actual : Q.right.BushAddress := project.hom.right old
      have hC : H ∈ Q.right.tree.clades := clade
      obtain ⟨whole, includes⟩ :=
        ProtectedTree.unprotected_clade_in_bush Q.right_spec.2 hC noProtected
      have unique : Q.right.tree.leafOrder.Nodup := by
        simpa only [Q.right_spec.1] using R.rightNodup
      have e1 : actual = whole := by
        apply Subtype.ext
        exact ProtectedTree.bush_address_eq_of_shared_label unique actual.found whole.found
          (List.mem_toFinset.mp hxImage) (List.mem_toFinset.mp (includes hxH))
      have e2 : whole = Q.graph.right bridge := by
        apply Subtype.ext
        exact ProtectedTree.bush_address_eq_of_shared_label unique whole.found
          (Q.graph.right bridge).found (List.mem_toFinset.mp (includes bridgeHere))
          (Q.graph_right_mem bridge)
      exact Or.inr (congrArg Sum.inr (e1.trans e2))

private theorem image_singleton_track {T R : Tanglegram} {kept retained : Finset Nat}
    (P : ProtectedPair T kept) (Q : ProtectedPair R retained)
    (project : ProtectedPair.PhysicalProjection P Q) (v : P.BushVertex)
    {H : Finset Nat} {z : Nat} (clade : H ∈ (Q.treeOf (project.hom.bush v)).tree.clades)
    (carry : (P.bushOf v).leafLabels ⊆ H) (terminal : H ∩ retained = {z}) :
    (Q.clusterOf (project.hom.bush v)).leafLabels = {z} := by
  let mark := project.hom.bush v
  obtain ⟨x, hx⟩ := (P.bushOf v).leafLabels_nonempty
  exact ProtectedTree.attachment_singleton_of_clade (tree_valid Q mark) (tree_unique Q mark)
    (Q.vertex_attachment mark) clade (image_contains_old_bush P Q project v hx) (carry hx) terminal

private theorem bridge_stem_track {R : Tanglegram} {retained : Finset Nat}
    (Q : ProtectedPair R retained) (bridge : ProtectedPair.Unprotected R retained)
    {H : Finset Nat} (clade : H ∈ R.left.clades)
    (outside : bridge.val ∉ H) (inside : retained ⊆ H) :
    (Q.clusterOf (.inl (Q.graph.left bridge))).leafLabels = retained := by
  let v : Q.BushVertex := .inl (Q.graph.left bridge)
  have hC : H ∈ (Q.treeOf v).tree.clades := by
    simpa only [v, ProtectedPair.treeOf, Q.left_spec.1] using clade
  exact ProtectedTree.attachment_full_of_outside_clade (tree_valid Q v) (tree_unique Q v)
    (Q.vertex_attachment v) hC (List.mem_toFinset.mpr (Q.graph_left_mem bridge)) outside inside

private theorem names_injective_on_ports {T : Tanglegram} {kept : Finset Nat}
    {ports : Finset (Option Nat)} {oldRoot : Nat}
    (inside : kept ⊆ T.labels) (included : ∀ a, some a ∈ ports → a ∈ kept)
    (fresh : oldRoot ∉ T.labels) :
    ∀ x ∈ ports, ∀ y ∈ ports, name oldRoot x = name oldRoot y → x = y := by
  intro x hx y hy same
  cases x <;> cases y <;> simp [name] at same ⊢
  · exact (fresh (same ▸ inside (included _ hy))).elim
  · exact (fresh (same ▸ inside (included _ hx))).elim
  · exact same

private theorem real_name_under_unmoved_root {T : Tanglegram} {kept : Finset Nat}
    {ports : Finset (Option Nat)} (inside : kept ⊆ T.labels)
    (included : ∀ a, some a ∈ ports → a ∈ kept) (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (oldRoot : Nat) (p : Option Nat) (hp : p ∈ ports) (neq : p ≠ none) :
    name oldRoot p ∈ kept ∧ name oldRoot p ∈ T.labels ∧ name oldRoot p ∉ T.dirtyLabels := by
  cases p with
  | none => exact (neq rfl).elim
  | some a =>
      have h := included a hp
      exact ⟨h, inside h, clean a h⟩

private theorem real_name_under_reroot {T : Tanglegram} {kept : Finset Nat}
    {ports : Finset (Option Nat)} {oldRoot b : Nat}
    (inside : kept ⊆ T.labels) (included : ∀ a, some a ∈ ports → a ∈ kept)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (move : T.RootChange b oldRoot)
    (anchor : b ∈ kept) (p : Option Nat) (hp : p ∈ ports) (neq : p ≠ some b) :
    name oldRoot p ∈ insert oldRoot kept ∧
      name oldRoot p ∈ move.result.labels ∧ name oldRoot p ∉ move.result.dirtyLabels := by
  cases p with
  | none =>
      refine ⟨by simp [name], by simp [name, move.result_labels], ?_⟩
      exact move.clean_in_result quartetCriterion (clean b anchor)
        (fun h => move.fresh (T.dirtyLabels_subset h))
  | some a =>
      have h := included a hp
      refine ⟨Finset.mem_insert_of_mem h, ?_,
        move.clean_in_result quartetCriterion (clean b anchor) (clean a h)⟩
      rw [move.result_labels]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun eq => neq (congrArg some eq), inside h⟩)

private structure MovedCut {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (r : Representatives) (oldRoot : Nat) where
  result : Tanglegram
  reduced : ProtectedPair result {name oldRoot r.c, name oldRoot r.d}
  projection : ProtectedPair.PhysicalProjection P reduced
  bridge_present : name oldRoot r.a ∈ result.labels
  inside : ({name oldRoot r.c, name oldRoot r.d} : Finset Nat) ⊆ result.labels
  clean : ∀ a ∈ ({name oldRoot r.c, name oldRoot r.d} : Finset Nat), a ∉ result.dirtyLabels
  move_left : ∀ selected : Finset (Option Nat), r.b ∉ selected →
    PhysicalSide T.left ∅ r.ports selected →
      RootedSide result.left ∅ r.ports selected r.b oldRoot
  move_bush : ∀ (v : P.BushVertex) (selected : Finset (Option Nat)), r.b ∉ selected →
    PhysicalSide (P.treeOf v).tree (P.bushOf v).leafLabels r.ports selected →
      RootedSide (reduced.treeOf (projection.hom.bush v)).tree
        (P.bushOf v).leafLabels r.ports selected r.b oldRoot

private noncomputable def prepare_cut {T : Tanglegram} {kept : Finset Nat}
    (P : ProtectedPair T kept) (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (r : Representatives) (included : ∀ a, some a ∈ r.ports → a ∈ kept)
    (oldRoot : Nat) (fresh : oldRoot ∉ T.labels) : MovedCut P r oldRoot := by
  let ca := name oldRoot r.c
  let da := name oldRoot r.d
  let retained : Finset Nat := {ca, da}
  cases hb : r.b with
  | none =>
      have an := real_name_under_unmoved_root inside included clean oldRoot r.a r.a_mem
        (by simpa only [hb] using r.ab)
      have cn := real_name_under_unmoved_root inside included clean oldRoot r.c r.c_mem
        (by simpa only [hb] using r.bc.symm)
      have dn := real_name_under_unmoved_root inside included clean oldRoot r.d r.d_mem
        (by simpa only [hb] using r.bd.symm)
      have hsub : retained ⊆ kept :=
        Finset.insert_subset_iff.mpr ⟨cn.1, Finset.singleton_subset_iff.mpr dn.1⟩
      let Q := Classical.choice (ProtectedPair.exists_of_nonempty T
        (kept := retained) ⟨ca, Finset.mem_inter.mpr ⟨cn.2.1, by simp [retained]⟩⟩)
      let proj : ProtectedPair.PhysicalProjection P Q :=
        ⟨P.graph_projection Q hsub, fun a => P.graph_projection_bushOf_subset Q hsub (.inl a),
          fun a => P.graph_projection_bushOf_subset Q hsub (.inr a)⟩
      refine ⟨T, Q, proj, an.2.1, hsub.trans inside, fun a ha => clean a (hsub ha), ?_, ?_⟩
      · intro selected excludes side
        rw [hb] at excludes ⊢
        exact side.at_old_root (hb ▸ r.b_mem) excludes oldRoot
      · intro v selected excludes side
        rw [hb] at excludes ⊢
        have same := P.graph_projection_tree_eq Q hsub v
        rw [← same]
        exact side.at_old_root (hb ▸ r.b_mem) excludes oldRoot
  | some b =>
      have bPresent : some b ∈ r.ports := hb ▸ r.b_mem
      have bKept := included b bPresent
      let move := Classical.choice (T.exists_rootChange (inside bKept) fresh)
      have an := real_name_under_reroot inside included clean move bKept r.a r.a_mem
        (by simpa only [hb] using r.ab)
      have cn := real_name_under_reroot inside included clean move bKept r.c r.c_mem
        (by simpa only [hb] using r.bc.symm)
      have dn := real_name_under_reroot inside included clean move bKept r.d r.d_mem
        (by simpa only [hb] using r.bd.symm)
      have hsub : retained ⊆ insert oldRoot kept :=
        Finset.insert_subset_iff.mpr ⟨cn.1, Finset.singleton_subset_iff.mpr dn.1⟩
      have insideNew : retained ⊆ move.result.labels :=
        Finset.insert_subset_iff.mpr ⟨cn.2.1, Finset.singleton_subset_iff.mpr dn.2.1⟩
      let Q := Classical.choice (ProtectedPair.exists_of_nonempty move.result
        (kept := retained) ⟨ca, Finset.mem_inter.mpr ⟨cn.2.1, by simp [retained]⟩⟩)
      let proj := P.graph_reroot move Q bKept hsub
      refine ⟨move.result, Q, proj, an.2.1, insideNew, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with eq | eq
        · exact eq ▸ cn.2.2
        · exact Finset.mem_singleton.mp eq ▸ dn.2.2
      · intro selected excludes side
        rw [hb] at excludes ⊢
        exact side.at_new_root move.leftSpine T.leftNodup fresh (by simp)
          (fun p hp x eq => inside (included x (eq ▸ hp))) bPresent excludes
      · intro v selected excludes side
        rw [hb] at excludes ⊢
        have carry := old_bush_inside_tree P v
        have legit : ∀ p ∈ r.ports, ∀ x, p = some x → x ∈ (P.treeOf v).tree.leafLabels := by
          rw [tree_labels]
          exact fun p hp x eq => inside (included x (eq ▸ hp))
        have freshHere : oldRoot ∉ (P.treeOf v).tree.leafLabels := by
          simpa only [tree_labels] using fresh
        cases v with
        | inl v =>
            have shape : P.left.tree.HasSpine b move.left := by
              rw [P.left_spec.1]
              exact move.leftSpine
            have h := side.at_new_root shape (tree_unique P (.inl v)) freshHere carry legit
              bPresent excludes
            change RootedSide Q.left.tree v.bush.leafLabels _ _ _ _
            rw [Q.left_spec.1]
            exact h
        | inr v =>
            have shape : P.right.tree.HasSpine b move.right := by
              rw [P.right_spec.1]
              exact move.rightSpine
            have h := side.at_new_root shape (tree_unique P (.inr v)) freshHere carry legit
              bPresent excludes
            change RootedSide Q.right.tree v.bush.leafLabels _ _ _ _
            rw [Q.right_spec.1]
            exact h

/-- The four pendant witnesses and one split witness produce the actual
three-track obstruction after cutting at b and making a unprotected. -/
theorem conflictProjection_of_four_pendants {T : Tanglegram} {kept : Finset Nat}
    (source : ProtectedPair T kept) (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (r : Representatives) (included : ∀ a, some a ∈ r.ports → a ∈ kept)
    (oldRoot : Nat) (fresh : oldRoot ∉ T.labels)
    {j k jAnchor kAnchor jTrack kTrack : source.BushVertex}
    (jAnchorLinked : source.graph.Linked j jAnchor) (kAnchorLinked : source.graph.Linked k kAnchor)
    (jTrackLinked : source.graph.Linked j jTrack) (kTrackLinked : source.graph.Linked k kTrack)
    (jAnchorSide : PendantWitness source jAnchor r.ports r.a)
    (kAnchorSide : PendantWitness source kAnchor r.ports r.a)
    (jTrackSide : PendantWitness source jTrack r.ports r.c)
    (kTrackSide : PendantWitness source kTrack r.ports r.d)
    (stem : StemWitness T r.ports r.c r.d) :
    Nonempty (SplitAssembly.ConflictProjection source.graph j k) := by
  let aa := name oldRoot r.a
  let cc := name oldRoot r.c
  let dd := name oldRoot r.d
  let retained : Finset Nat := {cc, dd}
  let moved := prepare_cut source inside clean r included oldRoot fresh
  let reduced : ProtectedPair moved.result retained := moved.reduced
  have injective := names_injective_on_ports inside included fresh
  have ac : aa ≠ cc := fun h => r.ac (injective r.a r.a_mem r.c r.c_mem h)
  have ad : aa ≠ dd := fun h => r.ad (injective r.a r.a_mem r.d r.d_mem h)
  have cd : cc ≠ dd := fun h => r.cd (injective r.c r.c_mem r.d r.d_mem h)
  let bridge : ProtectedPair.Unprotected moved.result retained :=
    ⟨aa, moved.bridge_present, by simp [retained, ac, ad]⟩
  have anchor {v : source.BushVertex} (side : PendantWitness source v r.ports r.a) :
      SplitAssembly.atLabel reduced.graph bridge (moved.projection.hom.bush v) := by
    obtain ⟨H, clade, carries, terminal⟩ := moved.move_bush v {r.a} (by simp [r.ab.symm]) side
    have aH : aa ∈ H := (terminal r.a r.a_mem r.ab).mpr (by simp)
    have noC : cc ∉ H := fun h => r.ac.symm (by
      simpa using (terminal r.c r.c_mem r.bc.symm).mp h)
    have noD : dd ∉ H := fun h => r.ad.symm (by
      simpa using (terminal r.d r.d_mem r.bd.symm).mp h)
    have disjoint : Disjoint H retained := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      simp only [retained, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact noC ha
      · exact noD ha
    exact image_meets_bridge source reduced moved.projection bridge v clade carries aH disjoint
  have cTrack : (reduced.clusterOf (moved.projection.hom.bush jTrack)).leafLabels = {cc} := by
    obtain ⟨H, clade, carries, terminal⟩ :=
      moved.move_bush jTrack {r.c} (by simp [r.bc]) jTrackSide
    have cH : cc ∈ H := (terminal r.c r.c_mem r.bc.symm).mpr (by simp)
    have noD : dd ∉ H := fun h => r.cd.symm (by
      simpa using (terminal r.d r.d_mem r.bd.symm).mp h)
    have one : H ∩ retained = {cc} := by
      ext a
      simp only [retained, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨ha, atPort⟩ => atPort.resolve_right (fun eq => noD (eq ▸ ha)), ?_⟩
      rintro rfl
      exact ⟨cH, Or.inl rfl⟩
    exact image_singleton_track source reduced moved.projection jTrack clade carries one
  have dTrack : (reduced.clusterOf (moved.projection.hom.bush kTrack)).leafLabels = {dd} := by
    obtain ⟨H, clade, carries, terminal⟩ :=
      moved.move_bush kTrack {r.d} (by simp [r.bd]) kTrackSide
    have dH : dd ∈ H := (terminal r.d r.d_mem r.bd.symm).mpr (by simp)
    have noC : cc ∉ H := fun h => r.cd (by
      simpa using (terminal r.c r.c_mem r.bc.symm).mp h)
    have one : H ∩ retained = {dd} := by
      ext a
      simp only [retained, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨ha, atPort⟩ => atPort.resolve_left (fun eq => noC (eq ▸ ha)), ?_⟩
      rintro rfl
      exact ⟨dH, Or.inr rfl⟩
    exact image_singleton_track source reduced moved.projection kTrack clade carries one
  have bTrack : (reduced.clusterOf (.inl (reduced.graph.left bridge))).leafLabels = retained := by
    obtain ⟨H, clade, _, terminal⟩ := moved.move_left {r.c, r.d} (by simp [r.bc, r.bd]) stem
    have aOutside : aa ∉ H := by
      intro h
      have bad := (terminal r.a r.a_mem r.ab).mp h
      simp [r.ac, r.ad] at bad
    have cH : cc ∈ H := (terminal r.c r.c_mem r.bc.symm).mpr (by simp)
    have dH : dd ∈ H := (terminal r.d r.d_mem r.bd.symm).mpr (by simp)
    have inSide : retained ⊆ H :=
      Finset.insert_subset_iff.mpr ⟨cH, Finset.singleton_subset_iff.mpr dH⟩
    exact bridge_stem_track reduced bridge clade aOutside inSide
  exact SplitAssembly.conflictProjection_of_two_clean source reduced moved.inside cd moved.clean
    moved.projection.hom bridge jAnchorLinked kAnchorLinked jTrackLinked kTrackLinked
    (anchor jAnchorSide) (anchor kAnchorSide) bTrack cTrack dTrack

end FourPort
end Tanglegrams
