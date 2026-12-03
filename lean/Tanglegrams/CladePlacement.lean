import Tanglegrams.LocalCladeGeometry

/-! Locate a clade relative to the tree of common clades, and identify the
private split of the local ports when the clade lies inside a local expansion. -/

namespace Tanglegrams
namespace Tanglegram

/-- The least common clade that contains a specified clade. -/
structure CommonCover (T : Tanglegram) (D : Finset Nat) where
  clade : T.CommonClade
  contains : D ⊆ clade.val
  least : ∀ E ∈ T.commonClades, D ⊆ E → clade.val ⊆ E

private theorem nodup_of_side {T : Tanglegram} {t : PlaneTree}
    (hside : t = T.left ∨ t = T.right) : t.leafOrder.Nodup := by
  rcases hside with rfl | rfl
  · exact T.leftNodup
  · exact T.rightNodup

private theorem common_clade_in_side {T : Tanglegram} {t : PlaneTree}
    (hside : t = T.left ∨ t = T.right) {C : Finset Nat} (hC : C ∈ T.commonClades) :
    C ∈ t.clades := by
  rcases hside with rfl | rfl
  · exact (Finset.mem_inter.mp hC).1
  · exact (Finset.mem_inter.mp hC).2

theorem exists_least_common_cover {T : Tanglegram} {t : PlaneTree} {D : Finset Nat}
    (hside : t = T.left ∨ t = T.right) (hD : D ∈ t.clades) :
    Nonempty (T.CommonCover D) := by
  classical
  let candidates := T.commonClades.filter (fun E => D ⊆ E)
  have rootContains : D ⊆ T.labels := by
    rcases hside with rfl | rfl
    · exact PlaneTree.subset_leafOrder_of_mem_clades hD
    · change D ⊆ T.left.leafOrder.toFinset
      rw [T.sameLabels]
      exact PlaneTree.subset_leafOrder_of_mem_clades hD
  have hroot : T.labels ∈ candidates :=
    Finset.mem_filter.mpr ⟨T.labels_mem_commonClades, rootContains⟩
  let sizes := candidates.image Finset.card
  have hSizes : sizes.Nonempty := ⟨T.labels.card, Finset.mem_image_of_mem _ hroot⟩
  obtain ⟨C, hC, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem sizes hSizes)
  obtain ⟨hcommon, hcontains⟩ := Finset.mem_filter.mp hC
  refine ⟨⟨⟨C, hcommon⟩, hcontains, ?_⟩⟩
  intro E hE hDE
  obtain ⟨x, hx⟩ := PlaneTree.nonempty_of_mem_clades hD
  have sizeLe : C.card ≤ E.card :=
    hmin ▸ Finset.min'_le sizes _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE, hDE⟩))
  rcases PlaneTree.clades_laminar T.leftNodup (Finset.mem_inter.mp hcommon).1
    (Finset.mem_inter.mp hE).1 with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h sizeLe).ge
  · exact (Finset.disjoint_left.mp h (hcontains hx) (hDE hx)).elim

private theorem child_meets_clade_subset {T : Tanglegram} {t : PlaneTree}
    {D B : Finset Nat} (side : t = T.left ∨ t = T.right) (hD : D ∈ t.clades)
    (cover : T.CommonCover D) (hB : B ∈ T.localChildren cover.clade.val)
    (hmeet : ∃ a, a ∈ D ∧ a ∈ B) :
    B ⊆ D := by
  obtain ⟨hc, hproper, _⟩ := mem_localChildren.mp hB
  rcases PlaneTree.clades_laminar (nodup_of_side side) hD
    (common_clade_in_side side hc) with hDB | hBD | disj
  · exact (hproper.ne (Finset.Subset.antisymm hproper.le (cover.least B hc hDB))).elim
  · exact hBD
  · obtain ⟨a, haD, haB⟩ := hmeet
    exact (Finset.disjoint_left.mp disj haD haB).elim

/-- A private clade meets a nontrivial, proper interval of the ports of its
least common cover. It is the union of exactly the children it meets. -/
theorem private_clade_at_cover {T : Tanglegram} {t : PlaneTree} {D : Finset Nat}
    (side : t = T.left ∨ t = T.right) (hD : D ∈ t.clades)
    (hprivate : D ∉ T.commonClades) (cover : T.CommonCover D) :
    1 < cover.clade.val.card ∧
      1 < (D ∩ T.localPorts cover.clade.val).card ∧
      D ∩ T.localPorts cover.clade.val ⊂ T.localPorts cover.clade.val ∧
      D = T.expandPorts cover.clade.val (D ∩ T.localPorts cover.clade.val) := by
  have hDC : D ≠ cover.clade.val := fun h => hprivate (h ▸ cover.clade.property)
  have hN := PlaneTree.nonempty_of_mem_clades hD
  have hstrict : D ⊂ cover.clade.val := cover.contains.ssubset_of_ne hDC
  have hsize : 1 < cover.clade.val.card :=
    lt_of_le_of_lt (Finset.card_pos.mpr hN) (Finset.card_lt_card hstrict)
  have reps_mem (B : Finset Nat) (hB : B ∈ T.localChildren cover.clade.val)
      (ha : ∃ a, a ∈ D ∧ a ∈ B) :
      portRepresentative B ∈ D ∩ T.localPorts cover.clade.val :=
    Finset.mem_inter.mpr
      ⟨child_meets_clade_subset side hD cover hB ha (portRepresentative_mem_of_localChild hB),
        Finset.mem_image_of_mem _ hB⟩
  have hports : 1 < (D ∩ T.localPorts cover.clade.val).card := by
    obtain ⟨a, ha⟩ := hN
    obtain ⟨B, hB, haB⟩ := localChildren_cover cover.clade.property hsize (cover.contains ha)
    have hBD := child_meets_clade_subset side hD cover hB ⟨a, ha, haB⟩
    have hnot : ¬ D ⊆ B := fun h =>
      hprivate ((Finset.Subset.antisymm hBD h) ▸ (mem_localChildren.mp hB).1)
    obtain ⟨b, hb, hbB⟩ := Finset.not_subset.mp hnot
    obtain ⟨E, hE, hbE⟩ := localChildren_cover cover.clade.property hsize (cover.contains hb)
    refine Finset.one_lt_card.mpr
      ⟨portRepresentative B, reps_mem B hB ⟨a, ha, haB⟩,
        portRepresentative E, reps_mem E hE ⟨b, hb, hbE⟩, ?_⟩
    intro heq
    have hbe := localPort_representatives_injective hB hE heq
    exact hbB (hbe ▸ hbE)
  have hproper : D ∩ T.localPorts cover.clade.val ⊂ T.localPorts cover.clade.val := by
    apply Finset.inter_subset_right.ssubset_of_ne
    intro heq
    apply hDC (Finset.Subset.antisymm cover.contains ?_)
    intro a ha
    obtain ⟨B, hB, haB⟩ := localChildren_cover cover.clade.property hsize ha
    have hr : portRepresentative B ∈ D ∩ T.localPorts cover.clade.val := by
      rw [heq]
      exact Finset.mem_image_of_mem _ hB
    exact child_meets_clade_subset side hD cover hB
      ⟨portRepresentative B, (Finset.mem_inter.mp hr).1,
        portRepresentative_mem_of_localChild hB⟩ haB
  refine ⟨hsize, hports, hproper, ?_⟩
  have he := clade_eq_expandPorts cover.clade.property hsize (nodup_of_side side)
    (fun B hB => common_clade_in_side side (mem_localChildren.mp hB).1) hD hports
  rwa [Finset.inter_eq_left.mpr cover.contains] at he

/-- A common edge is indexed by its lower clade; the full common clade instead
indexes the virtual edge to the original root. A private split is inside one
local expansion. -/
inductive CladePlacement (T : Tanglegram) (D : Finset Nat) where
  | virtualRoot (equal : D = T.labels)
  | commonEdge (child : T.CommonClade) (equal : D = child.val)
      (proper : child ≠ T.cladeRoot)
  | privateSplit (cover : T.CommonCover D)
      (large : 1 < cover.clade.val.card)
      (portCount : 1 < (D ∩ T.localPorts cover.clade.val).card)
      (proper : D ∩ T.localPorts cover.clade.val ⊂ T.localPorts cover.clade.val)
      (expanded : D = T.expandPorts cover.clade.val (D ∩ T.localPorts cover.clade.val))

theorem common_parent_proper (T : Tanglegram) (child : T.CommonClade)
    (proper : child ≠ T.cladeRoot) :
    child.val ⊂ (T.commonSplitTree.parent child).val := by
  simp only [commonSplitTree, dite_eq_right proper]
  exact (Classical.choose_spec (T.exists_least_superclade child proper)).1

theorem clade_placement {T : Tanglegram} {t : PlaneTree} {D : Finset Nat}
    (side : t = T.left ∨ t = T.right) (hD : D ∈ t.clades) :
    Nonempty (T.CladePlacement D) := by
  classical
  by_cases root : D = T.labels
  · exact ⟨.virtualRoot root⟩
  by_cases common : D ∈ T.commonClades
  · let child : T.CommonClade := ⟨D, common⟩
    exact ⟨.commonEdge child rfl (fun h => root (congrArg Subtype.val h))⟩
  obtain ⟨cover⟩ := exists_least_common_cover side hD
  obtain ⟨size, ports, proper, expanded⟩ := private_clade_at_cover side hD common cover
  exact ⟨.privateSplit cover size ports proper expanded⟩

/-- The local private interval is a real clade in the projected tree of ports. -/
theorem private_ports_mem_projected_clades {T : Tanglegram} {t q : PlaneTree}
    {D : Finset Nat} (hD : D ∈ t.clades) (cover : T.CommonCover D)
    (hpr : t.prune (T.localPorts cover.clade.val) = some q)
    (hcount : 1 < (D ∩ T.localPorts cover.clade.val).card) :
    D ∩ T.localPorts cover.clade.val ∈ q.clades :=
  (PlaneTree.mem_clades_prune_iff hpr).mpr
    ⟨D, hD, rfl, Finset.card_pos.mp (lt_trans Nat.zero_lt_one hcount)⟩

end Tanglegram
end Tanglegrams
