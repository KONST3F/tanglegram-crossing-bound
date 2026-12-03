import Tanglegrams.SubdividedSplitTree
import Tanglegrams.CommonSplitPorts
import Tanglegrams.LocalComponentTracks
import Tanglegrams.RotationIntervals

namespace Tanglegrams

namespace Tanglegram

variable (S : Tanglegram)

theorem parent_subset_iff_of_ne (D E : S.CommonClade) (notRoot : D ≠ S.cladeRoot) (different : D ≠ E) :
    (S.commonSplitTree.parent D).val ⊆ E.val ↔ D.val ⊆ E.val := by
  constructor
  · exact (S.common_parent_proper D notRoot).le.trans
  · intro sub
    have strict := sub.ssubset_of_ne (fun h => different (Subtype.ext h))
    change (if h : D = S.cladeRoot then S.cladeRoot else Classical.choose (S.exists_least_superclade D h)).val ⊆ E.val
    rw [dite_eq_right notRoot]
    exact (Classical.choose_spec (S.exists_least_superclade D notRoot)).2 E strict

/-- Which side of the common edge has been retained. Setting `strictMidpoint`
moves the cut across the midpoint itself, towards the lower clade vertex. -/
def inCommonBranch (E : S.CommonClade) (strictMidpoint : Bool) : S.SplitPosition → Prop
  | .inl none => False
  | .inl (some D) => D.val ⊆ E.val
  | .inr edge => match edge.val with
      | none => False
      | some D => D.val ⊆ E.val ∧ (strictMidpoint = false ∨ D ≠ E)

theorem placement_in_common_branch_iff {D : Finset Nat} (place : S.CladePlacement D) (E : S.CommonClade) :
    S.inCommonBranch E false place.position ↔ D ⊆ E.val := by
  cases place with
  | virtualRoot equal => simp [CladePlacement.position, inCommonBranch, equal, cladeRoot]
  | commonEdge child equal _ => simp [CladePlacement.position, inCommonBranch, equal]
  | privateSplit cover _ _ _ _ =>
    exact ⟨cover.contains.trans, fun h => cover.least E.val E.property h⟩

theorem placement_in_strict_branch_of_ssubset {D : Finset Nat} (place : S.CladePlacement D)
    (E : S.CommonClade) (proper : D ⊂ E.val) : S.inCommonBranch E true place.position := by
  cases place with
  | virtualRoot equal =>
    have he := S.clade_subset_root E
    rw [equal] at proper
    exact ((not_lt_of_ge (Finset.card_le_card he)) (Finset.card_lt_card proper)).elim
  | commonEdge child equal _ =>
    rw [equal] at proper
    exact ⟨proper.le, Or.inr (fun eq => proper.ne (congrArg Subtype.val eq))⟩
  | privateSplit cover _ _ _ _ => exact cover.least E.val E.property proper.le

def lowerMidpoint (C : S.CommonClade) : S.SplitPosition :=
  .inr ⟨some C, by simp [ParentTree.withOuterRoot]⟩

private theorem subdivided_parent_real (D : S.CommonClade) :
    S.commonSplitTree.withOuterRoot.subdivide.parent (.inl (some D)) = S.lowerMidpoint D := by
  classical
  simp [ParentTree.subdivide, ParentTree.withOuterRoot, lowerMidpoint]

private theorem subdivided_parent_mid (D : S.CommonClade) :
    S.commonSplitTree.withOuterRoot.subdivide.parent (S.lowerMidpoint D) =
      .inl (if D = S.cladeRoot then none else some (S.commonSplitTree.parent D)) := by
  classical
  simp only [ParentTree.subdivide, ParentTree.withOuterRoot, lowerMidpoint]
  rfl

noncomputable def branchBarrier (E : S.CommonClade) (strictMidpoint : Bool) : S.SplitPosition :=
  if strictMidpoint then .inl (some E) else S.commonSplitTree.withOuterRoot.subdivide.parent (S.lowerMidpoint E)

private theorem branch_kept_across_parent (E : S.CommonClade) (strict : Bool)
    (x : S.SplitPosition) (nonroot : x ≠ S.commonSplitTree.withOuterRoot.subdivide.root)
    (away : x ≠ S.branchBarrier E strict)
    (parentAway : S.commonSplitTree.withOuterRoot.subdivide.parent x ≠ S.branchBarrier E strict) :
    S.inCommonBranch E strict x ↔ S.inCommonBranch E strict (S.commonSplitTree.withOuterRoot.subdivide.parent x) := by
  classical
  cases x with
  | inl v =>
    cases v with
    | none => exact (nonroot rfl).elim
    | some D =>
      rw [S.subdivided_parent_real]
      change D.val ⊆ E.val ↔ D.val ⊆ E.val ∧ (strict = false ∨ D ≠ E)
      cases strict
      · simp
      · have different : D ≠ E := by
          intro eq
          subst D
          exact away rfl
        simp [different]
  | inr edge =>
    obtain ⟨value, nonrootOfEdge⟩ := edge
    cases value with
    | none => exact (nonrootOfEdge rfl).elim
    | some D =>
      change S.inCommonBranch E strict (S.lowerMidpoint D) ↔
        S.inCommonBranch E strict (S.commonSplitTree.withOuterRoot.subdivide.parent (S.lowerMidpoint D))
      by_cases same : D = E
      · subst D
        cases strict
        · exact (parentAway rfl).elim
        · rw [S.subdivided_parent_mid]
          simp only [inCommonBranch, lowerMidpoint, Bool.true_eq_false, false_or, ne_eq, not_true_eq_false, and_false]
          by_cases root : E = S.cladeRoot
          · simp [root]
          · rw [ite_eq_right root]
            exact iff_false_intro (not_le_of_gt (S.common_parent_proper E root)) |>.symm
      · rw [S.subdivided_parent_mid]
        by_cases root : D = S.cladeRoot
        · rw [ite_eq_left root]
          have no : ¬ D.val ⊆ E.val := fun h => same (Subtype.ext (Finset.Subset.antisymm h (root.symm ▸ S.clade_subset_root E)))
          simp [inCommonBranch, lowerMidpoint, no]
        · rw [ite_eq_right root]
          simpa [inCommonBranch, lowerMidpoint, same] using (S.parent_subset_iff_of_ne D E root same).symm

theorem inCommonBranch_along_avoiding_walk (E : S.CommonClade) (strict : Bool)
    {u v : S.SplitPosition} (walk : S.subdividedSplitGraph.Walk u v)
    (avoids : S.branchBarrier E strict ∉ walk.support) :
    S.inCommonBranch E strict u ↔ S.inCommonBranch E strict v := by
  induction walk with
  | nil => exact Iff.rfl
  | @cons u w v edge tail ih =>
    have avoidU : u ≠ S.branchBarrier E strict := fun eq => avoids (eq ▸ List.mem_cons_self ..)
    have avoidTail : S.branchBarrier E strict ∉ tail.support := fun h => avoids (List.mem_cons_of_mem _ h)
    have avoidW : w ≠ S.branchBarrier E strict := fun eq => avoidTail (eq ▸ tail.start_mem_support)
    have step : S.inCommonBranch E strict u ↔ S.inCommonBranch E strict w := by
      rcases edge with ⟨nonroot, eq⟩ | ⟨nonroot, eq⟩
      · have kept := S.branch_kept_across_parent E strict w nonroot avoidW (by simpa only [eq] using avoidU)
        rw [eq] at kept
        exact kept.symm
      · simpa only [eq] using
          S.branch_kept_across_parent E strict u nonroot avoidU (by simpa only [eq] using avoidW)
    exact step.trans (ih avoidTail)

theorem attachment_below_of_walk_from_midpoint (E : S.CommonClade) {D : Finset Nat}
    (place : S.CladePlacement D) (p : S.subdividedSplitGraph.Walk (S.lowerMidpoint E) place.position)
    (avoids : S.branchBarrier E false ∉ p.support) : D ⊆ E.val := by
  apply (S.placement_in_common_branch_iff place E).mp
  exact (S.inCommonBranch_along_avoiding_walk E false p avoids).mp ⟨Finset.Subset.rfl, Or.inl rfl⟩

theorem attachment_outside_of_walk_from_midpoint (E : S.CommonClade) {D : Finset Nat}
    {t : PlaneTree} (side : t = S.left ∨ t = S.right) (hD : D ∈ t.clades)
    (place : S.CladePlacement D) (p : S.subdividedSplitGraph.Walk (S.lowerMidpoint E) place.position)
    (avoids : S.branchBarrier E true ∉ p.support) : Disjoint D E.val ∨ E.val ⊆ D := by
  have hE : E.val ∈ t.clades := by
    rcases side with rfl | rfl
    · exact (Finset.mem_inter.mp E.property).1
    · exact (Finset.mem_inter.mp E.property).2
  have unique : t.leafOrder.Nodup := by
    rcases side with rfl | rfl
    · exact S.leftNodup
    · exact S.rightNodup
  rcases PlaneTree.clades_laminar unique hD hE with under | covers | disj
  · by_cases eq : D = E.val
    · exact Or.inr (eq ▸ Finset.Subset.rfl)
    · have h := S.placement_in_strict_branch_of_ssubset place E (under.ssubset_of_ne eq)
      have impossible := (S.inCommonBranch_along_avoiding_walk E true p avoids).mpr h
      simp [inCommonBranch, lowerMidpoint] at impossible
  · exact Or.inr covers
  · exact Or.inl disj

theorem child_of_parent_eq (D C : S.CommonClade) (notRoot : D ≠ S.cladeRoot)
    (parent : S.commonSplitTree.parent D = C) : D.val ∈ S.localChildren C.val := by
  refine Tanglegram.mem_localChildren.mpr ⟨D.property, parent ▸ S.common_parent_proper D notRoot, ?_⟩
  intro E inE lower upper
  let E' : S.CommonClade := ⟨E, inE⟩
  have different : D ≠ E' := fun eq => lower.ne (congrArg Subtype.val eq)
  have subset := (S.parent_subset_iff_of_ne D E' notRoot different).mpr lower.le
  rw [parent] at subset
  exact upper.ne (Finset.Subset.antisymm upper.le subset)

theorem real_neighbour (C : S.CommonClade) (w : S.SplitPosition)
    (adjacent : S.subdividedSplitGraph.Adj (.inl (some C)) w) :
    w = S.lowerMidpoint C ∨ ∃ D : S.CommonClade, D.val ∈ S.localChildren C.val ∧ w = S.lowerMidpoint D := by
  classical
  rcases adjacent with ⟨nonroot, parent⟩ | ⟨_, parent⟩
  · cases w with
    | inl v =>
      cases v with
      | none => exact (nonroot rfl).elim
      | some D =>
        rw [S.subdivided_parent_real D] at parent
        cases parent
    | inr e =>
      obtain ⟨value, neverRoot⟩ := e
      cases value with
      | none => exact (neverRoot rfl).elim
      | some D =>
        change S.commonSplitTree.withOuterRoot.subdivide.parent (S.lowerMidpoint D) = .inl (some C) at parent
        rw [S.subdivided_parent_mid] at parent
        by_cases root : D = S.cladeRoot
        · simp [root] at parent
        · rw [ite_eq_right root] at parent
          have eq := Option.some.inj (Sum.inl.inj parent)
          exact Or.inr ⟨D, S.child_of_parent_eq D C root eq, rfl⟩
  · left
    rwa [S.subdivided_parent_real, eq_comm] at parent

theorem virtual_root_neighbour (w : S.SplitPosition)
    (adjacent : S.subdividedSplitGraph.Adj (.inl none) w) : w = S.lowerMidpoint S.cladeRoot := by
  classical
  rcases adjacent with ⟨nonroot, parent⟩ | ⟨nonroot, _⟩
  · cases w with
    | inl x =>
      cases x with
      | none => exact (nonroot rfl).elim
      | some D =>
        rw [S.subdivided_parent_real D] at parent
        cases parent
    | inr e =>
      obtain ⟨x, nonrootEdge⟩ := e
      cases x with
      | none => exact (nonrootEdge rfl).elim
      | some D =>
        change S.commonSplitTree.withOuterRoot.subdivide.parent (S.lowerMidpoint D) = .inl none at parent
        rw [S.subdivided_parent_mid] at parent
        by_cases root : D = S.cladeRoot
        · subst D
          rfl
        · simp [root] at parent
  · exact (nonroot rfl).elim

theorem lower_branch_barrier (C D : S.CommonClade) (child : D.val ∈ S.localChildren C.val) :
    S.branchBarrier D false = .inl (some C) := by
  have proper := (Tanglegram.mem_localChildren.mp child).2.1
  have notRoot : D ≠ S.cladeRoot := by
    intro eq
    rw [eq] at proper
    exact (not_lt_of_ge (Finset.card_le_card (S.clade_subset_root C))) (Finset.card_lt_card proper)
  change S.commonSplitTree.withOuterRoot.subdivide.parent (S.lowerMidpoint D) = _
  rw [S.subdivided_parent_mid, ite_eq_right notRoot, S.commonSplitTree_parent_of_child C D child]

def PortAt (C : S.CommonClade) (w : S.SplitPosition) : Option Nat → Prop
  | none => w = S.lowerMidpoint C
  | some p => ∃ D : S.CommonClade, D.val ∈ S.localChildren C.val ∧
      Tanglegram.portRepresentative D.val = p ∧ w = S.lowerMidpoint D

theorem PortAt.unique_vertex (C : S.CommonClade) {v w : S.SplitPosition} {tag : Option Nat}
    (hv : S.PortAt C v tag) (hw : S.PortAt C w tag) : v = w := by
  cases tag with
  | none => exact hv.trans hw.symm
  | some p =>
    obtain ⟨A, a, ra, va⟩ := hv
    obtain ⟨B, b, rb, wb⟩ := hw
    have eq : A = B := Subtype.ext (localPort_representatives_injective a b (ra.trans rb.symm))
    exact va.trans ((congrArg S.lowerMidpoint eq).trans wb.symm)

theorem PortAt.adjacent (C : S.CommonClade) {w : S.SplitPosition} {tag : Option Nat}
    (port : S.PortAt C w tag) : S.subdividedSplitGraph.Adj (.inl (some C)) w := by
  cases tag with
  | none =>
    change w = S.lowerMidpoint C at port
    subst w
    exact Or.inr ⟨by simp [ParentTree.subdivide, ParentTree.withOuterRoot], S.subdivided_parent_real C⟩
  | some p =>
    obtain ⟨D, child, _, rfl⟩ := port
    exact Or.inl ⟨by simp [lowerMidpoint, ParentTree.subdivide], S.lower_branch_barrier C D child⟩

end Tanglegram

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

theorem component_neighbours_in_corner (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (selected : Finset Nat → List Nat)
    (valid : (pair.skeletonPair inside).ValidLocalOrders selected) (a : pair.BushVertex)
    (C : (pair.skeletonPair inside).CommonClade) (large : 1 < C.val.card) :
    ∃ gap, gap ≤ (selected C.val).length ∧ (∀ w ∈ UnbranchedPaths.pathSpan (pair.skeletonPair inside).subdividedSplitGraph
      (pair.componentPositions inside a),
      (pair.skeletonPair inside).subdividedSplitGraph.Adj (.inl (some C)) w →
      ∃ tag, (pair.skeletonPair inside).PortAt C w tag ∧ PortAngles.Incident (selected C.val) gap tag) ∧
      (∀ b, pair.graph.Linked a b →
        ((pair.clusterOf b).leafLabels ∩ (pair.skeletonPair inside).localPorts C.val).Nonempty →
        PortAngles.CrossesAt ((pair.clusterOf b).leafLabels ∩ (pair.skeletonPair inside).localPorts C.val)
          (selected C.val) gap) := by
  let S := pair.skeletonPair inside
  obtain ⟨gap, bound, children, up, privateSplits⟩ := pair.local_component_corner inside clean C.property large
    (valid C.val C.property large).1 (valid C.val C.property large).2 a
  refine ⟨gap, bound, fun w occupies adjacent => ?_, privateSplits⟩
  obtain ⟨x, ⟨b, linked, rfl⟩, route, _, avoids⟩ :=
    UnbranchedPaths.marked_in_direction adjacent occupies
  rcases S.real_neighbour C w adjacent with rfl | ⟨D, child, rfl⟩
  · have clade := ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment b)
    have outside : Disjoint (pair.clusterOf b).leafLabels C.val ∨ C.val ⊆ (pair.clusterOf b).leafLabels := by
      cases b with
      | inl address =>
        exact S.attachment_outside_of_walk_from_midpoint C (Or.inl rfl) clade
          (pair.bushPlacement inside (.inl address)) route avoids
      | inr address =>
        exact S.attachment_outside_of_walk_from_midpoint C (Or.inr rfl) clade
          (pair.bushPlacement inside (.inr address)) route avoids
    exact ⟨none, rfl, up b linked outside⟩
  · have noBarrier : S.branchBarrier D false ∉ route.support := by
      rwa [S.lower_branch_barrier C D child]
    have down := S.attachment_below_of_walk_from_midpoint D (pair.bushPlacement inside b) route noBarrier
    exact ⟨some (Tanglegram.portRepresentative D.val), ⟨D, child, rfl, rfl⟩, children b linked D.val child down⟩

/-- Clean-leaf components have unbranched support in the subdivided tree of
common clades. In particular every component has an actual split path. -/
theorem clean_component_positions_lie_on_path (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (selected : Finset Nat → List Nat)
    (valid : (pair.skeletonPair inside).ValidLocalOrders selected) (a : pair.BushVertex) :
    ∃ u v, ∃ p : (pair.skeletonPair inside).subdividedSplitGraph.Walk u v, p.IsPath ∧
      ∀ w ∈ pair.componentPositions inside a, w ∈ p.support := by
  classical
  let S := pair.skeletonPair inside
  let _ : Fintype S.CommonClade := Fintype.ofFinset S.commonClades (fun _ => Iff.rfl)
  have nonempty : (pair.componentPositions inside a).Nonempty :=
    ⟨pair.bushPosition inside a, a, .refl a, rfl⟩
  apply UnbranchedPaths.exists_path_covering_marks S.subdividedSplitGraph_isTree.connected nonempty
  intro v x y z _ hx hy hz ex ey ez
  cases v with
  | inl v =>
    cases v with
    | none => exact Or.inl ((S.virtual_root_neighbour x ex).trans (S.virtual_root_neighbour y ey).symm)
    | some C =>
      by_cases large : 1 < C.val.card
      · obtain ⟨gap, _, neighbors, _⟩ := pair.component_neighbours_in_corner inside clean selected valid a C large
        obtain ⟨tx, px, ix⟩ := neighbors x hx ex
        obtain ⟨ty, py, iy⟩ := neighbors y hy ey
        obtain ⟨tz, pz, iz⟩ := neighbors z hz ez
        rcases PortAngles.incident_three_repeats ix iy iz with eq | eq | eq
        · exact Or.inl (Tanglegram.PortAt.unique_vertex S C px (eq.symm ▸ py))
        · exact Or.inr (Or.inl (Tanglegram.PortAt.unique_vertex S C px (eq.symm ▸ pz)))
        · exact Or.inr (Or.inr (Tanglegram.PortAt.unique_vertex S C py (eq.symm ▸ pz)))
      · have onlyUp {w} (edge : S.subdividedSplitGraph.Adj (.inl (some C)) w) : w = S.lowerMidpoint C := by
          rcases S.real_neighbour C w edge with eq | ⟨D, child, _⟩
          · exact eq
          · have proper := (Tanglegram.mem_localChildren.mp child).2.1
            have positive := Finset.card_pos.mpr (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp D.property).1)
            have less := Finset.card_lt_card proper
            omega
        exact Or.inl ((onlyUp ex).trans (onlyUp ey).symm)
  | inr e =>
    have nx := S.commonSplitTree.withOuterRoot.midpoint_neighbour e x ex
    have ny := S.commonSplitTree.withOuterRoot.midpoint_neighbour e y ey
    have nz := S.commonSplitTree.withOuterRoot.midpoint_neighbour e z ez
    rcases nx with rfl | rfl <;> rcases ny with rfl | rfl <;> rcases nz with rfl | rfl <;> simp

theorem exists_valid_local_orders_of_clean (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) :
    ∃ selected : Finset Nat → List Nat, (pair.skeletonPair inside).ValidLocalOrders selected := by
  have planar := quartetCriterion T kept inside (by
    intro Q bad contained
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [((T.mem_badQuartets Q).mp bad).2.1]; decide)
    exact clean a (contained ha) (Tanglegram.badQuartet_subset_dirtyLabels bad ha))
  have left := T.left.protect_spec kept
  have right := T.right.protect_spec kept
  rw [pair.leftProtect] at left
  rw [pair.rightProtect] at right
  rw [Tanglegram.planarOn, PlaneTree.restrictedFrontiers_eq_prune, PlaneTree.restrictedFrontiers_eq_prune,
    left.2.1, right.2.1] at planar
  obtain ⟨order, both⟩ := planar
  let S := pair.skeletonPair inside
  refine ⟨fun C => order.filter (fun a => decide (a ∈ S.localPorts C)), fun C _ _ => ?_⟩
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp both).1,
    Finset.mem_image_of_mem _ (Finset.mem_inter.mp both).2⟩

theorem clean_component_has_split_path (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (a : pair.BushVertex) :
    ∃ u v, ∃ p : (pair.skeletonPair inside).subdividedSplitGraph.Walk u v, p.IsPath ∧
      ∀ w ∈ pair.componentPositions inside a, w ∈ p.support := by
  obtain ⟨selected, valid⟩ := pair.exists_valid_local_orders_of_clean inside clean
  exact pair.clean_component_positions_lie_on_path inside clean selected valid a

end ProtectedPair
end Tanglegrams
