import Tanglegrams.Restriction
import Tanglegrams.SplitTree
import Tanglegrams.UniqueFrontier

/-!
# Rooted local geometry of the common-clade tree

A common clade's maximal proper common children give the ports of its
local rooted expansion. Projection to one representative per child
preserves exactly the nonempty intersections of clades with the port set.
-/

namespace Tanglegrams
namespace PlaneTree

/-- A tree with one distinguished subtree location. -/
inductive GraftContext where
  | hole
  | left (context : GraftContext) (sibling : PlaneTree)
  | right (sibling : PlaneTree) (context : GraftContext)

def GraftContext.fill : GraftContext → PlaneTree → PlaneTree
  | .hole, t => t
  | .left c sibling, t => .fork (c.fill t) sibling
  | .right sibling c, t => .fork sibling (c.fill t)

theorem GraftContext.leafLabels_mem_clades (c : GraftContext) (block : PlaneTree) :
    block.leafLabels ∈ (c.fill block).clades := by
  induction c with
  | hole => exact block.leafOrder_mem_clades
  | left _ _ ih => exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ih)
  | right _ _ ih => exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ih)

theorem exists_graftContext_of_mem_clades {t : PlaneTree} {C : Finset Nat}
    (hC : C ∈ t.clades) :
    ∃ c : GraftContext, ∃ block : PlaneTree, t = c.fill block ∧ block.leafLabels = C := by
  induction t with
  | leaf a =>
      have heq : C = {a} := by simpa [clades] using hC
      refine ⟨.hole, .leaf a, rfl, ?_⟩
      simp [leafLabels, leafOrder, heq]
  | fork l r hl hr =>
      rcases Finset.mem_insert.mp hC with hroot | hC
      · exact ⟨.hole, .fork l r, rfl, hroot.symm⟩
      · rcases Finset.mem_union.mp hC with hL | hR
        · obtain ⟨c, block, heq, hlabels⟩ := hl hL
          exact ⟨.left c r, block, congrArg (fun t => PlaneTree.fork t r) heq, hlabels⟩
        · obtain ⟨c, block, heq, hlabels⟩ := hr hR
          exact ⟨.right l c, block, congrArg (PlaneTree.fork l) heq, hlabels⟩

theorem leafLabels_prune_some {t p : PlaneTree} {S : Finset Nat}
    (h : t.prune S = some p) : p.leafLabels = t.leafLabels ∩ S := by
  have ho := PlaneTree.leafOrder_prune t S
  rw [h] at ho
  change p.leafOrder = _ at ho
  ext a
  simp [leafLabels, ho]

theorem prune_eq_none_iff {t : PlaneTree} {S : Finset Nat} :
    t.prune S = none ↔ Disjoint t.leafLabels S := by
  constructor
  · intro h
    have ho := PlaneTree.leafOrder_prune t S
    rw [h] at ho
    change [] = _ at ho
    apply Finset.disjoint_left.mpr
    intro a hat haS
    have hmem : a ∈ t.leafOrder.filter (fun a => decide (a ∈ S)) :=
      List.mem_filter.mpr ⟨List.mem_toFinset.mp hat, decide_eq_true haS⟩
    rw [← ho] at hmem
    exact List.not_mem_nil hmem
  · intro h
    cases hp : t.prune S with
    | none => rfl
    | some p =>
        obtain ⟨a, ha⟩ := p.leafLabels_nonempty
        rw [leafLabels_prune_some hp] at ha
        obtain ⟨hat, haS⟩ := Finset.mem_inter.mp ha
        exact (Finset.disjoint_left.mp h hat haS).elim

/-- If the retained set meets a subtree, the induced subtree at that location
survives pruning, possibly with fewer vertices above it. -/
theorem GraftContext.prune_fill_some (c : GraftContext) {t p : PlaneTree}
    {S : Finset Nat} (h : t.prune S = some p) :
    ∃ c' : GraftContext, (c.fill t).prune S = some (c'.fill p) := by
  induction c with
  | hole => exact ⟨.hole, h⟩
  | left c sibling ih =>
      obtain ⟨c', hc'⟩ := ih
      cases hs : sibling.prune S with
      | none => exact ⟨c', by simp [fill, prune, hc', hs]⟩
      | some q => exact ⟨.left c' q, by simp [fill, prune, hc', hs]⟩
  | right sibling c ih =>
      obtain ⟨c', hc'⟩ := ih
      cases hs : sibling.prune S with
      | none => exact ⟨c', by simp [fill, prune, hc', hs]⟩
      | some q => exact ⟨.right q c', by simp [fill, prune, hc', hs]⟩

theorem clade_lifts_of_prune {t p : PlaneTree} {S C : Finset Nat}
    (hp : t.prune S = some p) (hC : C ∈ p.clades) :
    ∃ D ∈ t.clades, C = D ∩ S := by
  induction t generalizing p with
  | leaf a =>
      by_cases ha : a ∈ S
      · have heq : PlaneTree.leaf a = p := by simpa [prune, ha] using hp
        subst p
        refine ⟨{a}, by simp [clades], ?_⟩
        have heq : C = {a} := by simpa [clades] using hC
        simpa [ha] using heq
      · simp [prune, ha] at hp
  | fork l r hl hr =>
      cases hL : l.prune S with
      | none =>
          cases hR : r.prune S with
          | none => simp [prune, hL, hR] at hp
          | some pr =>
              have heq : pr = p := by simpa [prune, hL, hR] using hp
              subst p
              obtain ⟨D, hD, hCD⟩ := hr hR hC
              exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_right _ hD), hCD⟩
      | some pl =>
          cases hR : r.prune S with
          | none =>
              have heq : pl = p := by simpa [prune, hL, hR] using hp
              subst p
              obtain ⟨D, hD, hCD⟩ := hl hL hC
              exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_left _ hD), hCD⟩
          | some pr =>
              have heq : PlaneTree.fork pl pr = p := by simpa [prune, hL, hR] using hp
              subst p
              rcases Finset.mem_insert.mp hC with hC | hC
              · exact ⟨(PlaneTree.fork l r).leafLabels, (PlaneTree.fork l r).leafOrder_mem_clades,
                  hC.trans (leafLabels_prune_some hp)⟩
              · rcases Finset.mem_union.mp hC with hcl | hcr
                · obtain ⟨D, hD, hCD⟩ := hl hL hcl
                  exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_left _ hD), hCD⟩
                · obtain ⟨D, hD, hCD⟩ := hr hR hcr
                  exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_right _ hD), hCD⟩

/-- Clades in a projection are exactly the nonempty intersections of original
clades with the set of retained labels. -/
theorem mem_clades_prune_iff {t p : PlaneTree} {S C : Finset Nat}
    (hp : t.prune S = some p) :
    C ∈ p.clades ↔ ∃ D ∈ t.clades, C = D ∩ S ∧ C.Nonempty := by
  constructor
  · intro hC
    obtain ⟨D, hD, hCD⟩ := clade_lifts_of_prune hp hC
    exact ⟨D, hD, hCD, nonempty_of_mem_clades hC⟩
  · rintro ⟨D, hD, hCD, ⟨a, ha⟩⟩
    obtain ⟨c, block, heq, hblock⟩ := exists_graftContext_of_mem_clades hD
    have hasRetained : (block.leafLabels ∩ S).Nonempty := ⟨a, by rwa [hblock, ← hCD]⟩
    cases hb : block.prune S with
    | none =>
        obtain ⟨a, ha⟩ := hasRetained
        obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp ha
        exact (Finset.disjoint_left.mp (prune_eq_none_iff.mp hb) hleft hright).elim
    | some b =>
        obtain ⟨c', hc'⟩ := c.prune_fill_some hb
        have he : p = c'.fill b := Option.some.inj ((heq ▸ hp).symm.trans hc')
        have heqLabels : b.leafLabels = C := by
          rw [leafLabels_prune_some hb, hblock, ← hCD]
        rw [he, ← heqLabels]
        exact c'.leafLabels_mem_clades b

theorem prune_leafOrder_nodup {t p : PlaneTree} {S : Finset Nat}
    (hp : t.prune S = some p) (hN : t.leafOrder.Nodup) : p.leafOrder.Nodup := by
  have ho := PlaneTree.leafOrder_prune t S
  rw [hp] at ho
  change p.leafOrder = _ at ho
  rw [ho]
  exact hN.filter _

end PlaneTree

namespace Tanglegram

/-- The maximal proper common subclades of a parent cluster. -/
noncomputable def localChildren (T : Tanglegram) (C : Finset Nat) : Finset (Finset Nat) := by
  classical
  exact T.commonClades.filter (fun D => D ⊂ C ∧
    ∀ E ∈ T.commonClades, D ⊂ E → E ⊂ C → False)

theorem mem_localChildren {T : Tanglegram} {C D : Finset Nat} :
    D ∈ T.localChildren C ↔ D ∈ T.commonClades ∧ D ⊂ C ∧
      ∀ E ∈ T.commonClades, D ⊂ E → E ⊂ C → False := by
  classical
  simp [localChildren]

private theorem mem_labels_of_mem_common_clade {T : Tanglegram} {C : Finset Nat}
    (hC : C ∈ T.commonClades) : C ⊆ T.labels :=
  PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hC).1

theorem localChildren_cover {T : Tanglegram} {C : Finset Nat}
    (hC : C ∈ T.commonClades) (hsize : 1 < C.card) {a : Nat} (ha : a ∈ C) :
    ∃ B ∈ T.localChildren C, a ∈ B := by
  classical
  let candidates := T.commonClades.filter (fun B => a ∈ B ∧ B ⊂ C)
  have hal := mem_labels_of_mem_common_clade hC ha
  have haR : a ∈ T.right.leafOrder.toFinset := by rw [← T.sameLabels]; exact hal
  have hsingle : ({a} : Finset Nat) ∈ T.commonClades :=
    Finset.mem_inter.mpr ⟨PlaneTree.singleton_mem_clades (List.mem_toFinset.mp hal),
      PlaneTree.singleton_mem_clades (List.mem_toFinset.mp haR)⟩
  have hproper : ({a} : Finset Nat) ⊂ C := by
    apply (Finset.singleton_subset_iff.mpr ha).ssubset_of_ne
    intro heq
    rw [← heq, Finset.card_singleton] at hsize
    exact (Nat.lt_irrefl _ hsize).elim
  have hstart : ({a} : Finset Nat) ∈ candidates :=
    Finset.mem_filter.mpr ⟨hsingle, Finset.mem_singleton_self _, hproper⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨{a}, hstart⟩
  obtain ⟨hBC, haB, hBlt⟩ := Finset.mem_filter.mp hB
  refine ⟨B, mem_localChildren.mpr ⟨hBC, hBlt, ?_⟩, haB⟩
  intro D hDC hBD hDlt
  exact (not_lt_of_ge (hmax D (Finset.mem_filter.mpr ⟨hDC, hBD.le haB, hDlt⟩)))
    (Finset.card_lt_card hBD)

theorem localChildren_disjoint {T : Tanglegram} {C B D : Finset Nat}
    (hB : B ∈ T.localChildren C) (hD : D ∈ T.localChildren C) (hne : B ≠ D) :
    Disjoint B D := by
  obtain ⟨hBC, hBlt, hBmax⟩ := mem_localChildren.mp hB
  obtain ⟨hDC, hDlt, hDmax⟩ := mem_localChildren.mp hD
  rcases PlaneTree.clades_laminar T.leftNodup
    (Finset.mem_inter.mp hBC).1 (Finset.mem_inter.mp hDC).1 with h | h | h
  · exact (hBmax D hDC (h.ssubset_of_ne hne) hDlt).elim
  · exact (hDmax B hBC (h.ssubset_of_ne hne.symm) hBlt).elim
  · exact h

noncomputable def portRepresentative (B : Finset Nat) : Nat :=
  if h : B.Nonempty then B.min' h else 0

theorem portRepresentative_mem {B : Finset Nat} (hB : B.Nonempty) :
    portRepresentative B ∈ B := by
  simp [portRepresentative, hB, Finset.min'_mem]

theorem portRepresentative_mem_of_localChild {T : Tanglegram} {C B : Finset Nat}
    (hB : B ∈ T.localChildren C) : portRepresentative B ∈ B :=
  portRepresentative_mem
    (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp (mem_localChildren.mp hB).1).1)

/-- Keep one leaf from each maximal proper common child. -/
noncomputable def localPorts (T : Tanglegram) (C : Finset Nat) : Finset Nat :=
  (T.localChildren C).image portRepresentative

theorem localPorts_subset {T : Tanglegram} {C : Finset Nat} : T.localPorts C ⊆ C := by
  intro a ha
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha
  exact (mem_localChildren.mp hB).2.1.le (portRepresentative_mem_of_localChild hB)

theorem localPorts_nonempty {T : Tanglegram} {C : Finset Nat}
    (hC : C ∈ T.commonClades) (hsize : 1 < C.card) : (T.localPorts C).Nonempty := by
  obtain ⟨a, ha⟩ := PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp hC).1
  obtain ⟨B, hB, _⟩ := localChildren_cover hC hsize ha
  exact ⟨portRepresentative B, Finset.mem_image_of_mem _ hB⟩

theorem localPort_representatives_injective {T : Tanglegram} {C B D : Finset Nat}
    (hB : B ∈ T.localChildren C) (hD : D ∈ T.localChildren C)
    (heq : portRepresentative B = portRepresentative D) : B = D := by
  by_contra hn
  exact Finset.disjoint_left.mp (localChildren_disjoint hB hD hn)
    (portRepresentative_mem_of_localChild hB)
    (heq ▸ portRepresentative_mem_of_localChild hD)

/-- The original labels represented by a subset of the ports. -/
noncomputable def expandPorts (T : Tanglegram) (C : Finset Nat) (P : Finset Nat) : Finset Nat :=
  ((T.localChildren C).filter (fun B => portRepresentative B ∈ P)).biUnion id

private theorem mem_expandPorts {T : Tanglegram} {C P : Finset Nat} {a : Nat} :
    a ∈ T.expandPorts C P ↔
      ∃ B ∈ T.localChildren C, portRepresentative B ∈ P ∧ a ∈ B := by
  simp [expandPorts, and_assoc]

private theorem child_intersecting_projected_clade {T : Tanglegram} {t : PlaneTree}
    {C D B : Finset Nat} (hN : t.leafOrder.Nodup)
    (hSide : ∀ B ∈ T.localChildren C, B ∈ t.clades)
    (hD : D ∈ t.clades) (hlarge : 1 < (D ∩ T.localPorts C).card)
    (hB : B ∈ T.localChildren C) (hmeet : ∃ a, a ∈ B ∧ a ∈ D) : B ⊆ D := by
  rcases PlaneTree.clades_laminar hN (hSide B hB) hD with hBD | hDB | hd
  · exact hBD
  · have hsmall : D ∩ T.localPorts C ⊆ {portRepresentative B} := by
      intro a ha
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
      by_cases he : E = B
      · simp [he]
      · exact (Finset.disjoint_left.mp (localChildren_disjoint hE hB he)
          (portRepresentative_mem_of_localChild hE) (hDB (Finset.mem_inter.mp ha).1)).elim
    have hcard := Finset.card_le_card hsmall
    rw [Finset.card_singleton] at hcard
    exact (not_lt_of_ge hcard hlarge).elim
  · obtain ⟨a, haB, haD⟩ := hmeet
    exact (Finset.disjoint_left.mp hd haB haD).elim

/-- A projected clade containing at least two ports lifts to the union of
whole child clades. This union depends only on the ports, not on the side. -/
theorem clade_eq_expandPorts {T : Tanglegram} {t : PlaneTree} {C D : Finset Nat}
    (hC : C ∈ T.commonClades) (hsize : 1 < C.card) (hN : t.leafOrder.Nodup)
    (hSide : ∀ B ∈ T.localChildren C, B ∈ t.clades)
    (hD : D ∈ t.clades) (hlarge : 1 < (D ∩ T.localPorts C).card) :
    D ∩ C = T.expandPorts C (D ∩ T.localPorts C) := by
  ext a
  rw [mem_expandPorts, Finset.mem_inter]
  constructor
  · rintro ⟨haD, haC⟩
    obtain ⟨B, hB, haB⟩ := localChildren_cover hC hsize haC
    have hBD := child_intersecting_projected_clade hN hSide hD hlarge hB ⟨a, haB, haD⟩
    exact ⟨B, hB, Finset.mem_inter.mpr ⟨hBD (portRepresentative_mem_of_localChild hB),
      Finset.mem_image_of_mem _ hB⟩, haB⟩
  · rintro ⟨B, hB, hport, haB⟩
    have hBD := child_intersecting_projected_clade hN hSide hD hlarge hB
      ⟨portRepresentative B, portRepresentative_mem_of_localChild hB,
        (Finset.mem_inter.mp hport).1⟩
    exact ⟨hBD haB, (mem_localChildren.mp hB).2.1.le haB⟩

private theorem mem_expandPorts_iff_port_mem {T : Tanglegram} {C P B : Finset Nat}
    (hB : B ∈ T.localChildren C) :
    portRepresentative B ∈ T.expandPorts C P ↔ portRepresentative B ∈ P := by
  constructor
  · intro hm
    obtain ⟨D, hD, hDP, hBD⟩ := mem_expandPorts.mp hm
    by_cases hn : B = D
    · simpa [hn] using hDP
    · exact (Finset.disjoint_left.mp (localChildren_disjoint hB hD hn)
        (portRepresentative_mem_of_localChild hB) hBD).elim
  · intro hm
    exact mem_expandPorts.mpr ⟨B, hB, hm, portRepresentative_mem_of_localChild hB⟩

private theorem expandPorts_proper_common_impossible {T : Tanglegram} {C P : Finset Nat}
    (hP : P ⊆ T.localPorts C) (hlarge : 1 < P.card) (hproper : P ≠ T.localPorts C)
    (hExpanded : T.expandPorts C P ∈ T.commonClades) : False := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlarge
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hP ha)
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (hP hb)
  have hne : A ≠ B := fun h => hab (congrArg portRepresentative h)
  obtain ⟨_, _, hmax⟩ := mem_localChildren.mp hA
  apply hmax (T.expandPorts C P) hExpanded
  · refine (show A ⊆ T.expandPorts C P from
      fun _ hx => mem_expandPorts.mpr ⟨A, hA, ha, hx⟩).ssubset_of_ne ?_
    intro heq
    have hbA : portRepresentative B ∈ A :=
      heq ▸ (mem_expandPorts_iff_port_mem hB).mpr hb
    exact Finset.disjoint_left.mp (localChildren_disjoint hB hA hne.symm)
      (portRepresentative_mem_of_localChild hB) hbA
  · refine (show T.expandPorts C P ⊆ C from ?_).ssubset_of_ne ?_
    · intro a ha'
      obtain ⟨D, hD, _, haD⟩ := mem_expandPorts.mp ha'
      exact (mem_localChildren.mp hD).2.1.le haD
    · intro heq
      apply hproper (Finset.Subset.antisymm hP ?_)
      intro a ha'
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp ha'
      apply (mem_expandPorts_iff_port_mem (P := P) hD).mp
      rw [heq]
      exact localPorts_subset (T := T) (Finset.mem_image_of_mem portRepresentative hD)

private theorem clade_inter_of_overlap {t : PlaneTree} {A B : Finset Nat}
    (hN : t.leafOrder.Nodup) (hA : A ∈ t.clades) (hB : B ∈ t.clades)
    (hoverlap : (A ∩ B).Nonempty) : A ∩ B ∈ t.clades := by
  rcases PlaneTree.clades_laminar hN hA hB with hab | hba | hd
  · simpa [Finset.inter_eq_left.mpr hab] using hA
  · simpa [Finset.inter_eq_right.mpr hba] using hB
  · obtain ⟨a, ha⟩ := hoverlap
    obtain ⟨haA, haB⟩ := Finset.mem_inter.mp ha
    exact (Finset.disjoint_left.mp hd haA haB).elim

/-- Local projections at a common cluster have no proper common clade
containing two or more ports. -/
theorem projected_clade_eq_all_ports {T : Tanglegram} {C P : Finset Nat}
    {l r : PlaneTree} (hC : C ∈ T.commonClades) (hsize : 1 < C.card)
    (hl : T.left.prune (T.localPorts C) = some l)
    (hr : T.right.prune (T.localPorts C) = some r)
    (hPL : P ∈ l.clades) (hPR : P ∈ r.clades) (hlarge : 1 < P.card) :
    P = T.localPorts C := by
  have hsubLeft : T.localPorts C ⊆ T.left.leafLabels :=
    localPorts_subset.trans (mem_labels_of_mem_common_clade hC)
  have hsubset : P ⊆ T.localPorts C := by
    have hp := PlaneTree.subset_leafOrder_of_mem_clades hPL
    change P ⊆ l.leafLabels at hp
    rw [PlaneTree.leafLabels_prune_some hl, Finset.inter_eq_right.mpr hsubLeft] at hp
    exact hp
  by_contra hn
  apply expandPorts_proper_common_impossible hsubset hlarge hn
  obtain ⟨DL, hDL, heqL⟩ := PlaneTree.clade_lifts_of_prune hl hPL
  obtain ⟨DR, hDR, heqR⟩ := PlaneTree.clade_lifts_of_prune hr hPR
  obtain ⟨a, ha, _, _, _⟩ := Finset.one_lt_card.mp hlarge
  have hL : DL ∩ C ∈ T.left.clades :=
    clade_inter_of_overlap T.leftNodup hDL (Finset.mem_inter.mp hC).1
      ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heqL ▸ ha)).1,
        localPorts_subset (hsubset ha)⟩⟩
  have hR : DR ∩ C ∈ T.right.clades :=
    clade_inter_of_overlap T.rightNodup hDR (Finset.mem_inter.mp hC).2
      ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heqR ▸ ha)).1,
        localPorts_subset (hsubset ha)⟩⟩
  have liftL := clade_eq_expandPorts hC hsize T.leftNodup
    (fun _ hB => (Finset.mem_inter.mp (mem_localChildren.mp hB).1).1) hDL (heqL ▸ hlarge)
  have liftR := clade_eq_expandPorts hC hsize T.rightNodup
    (fun _ hB => (Finset.mem_inter.mp (mem_localChildren.mp hB).1).2) hDR (heqR ▸ hlarge)
  rw [← heqL] at liftL
  rw [← heqR] at liftR
  exact Finset.mem_inter.mpr ⟨liftL ▸ hL, liftR ▸ hR⟩

/-- The two projected local expansions are genuine tanglegrams on the shared
port labels. -/
theorem exists_localTanglegram (T : Tanglegram) {C : Finset Nat}
    (hC : C ∈ T.commonClades) (hsize : 1 < C.card) :
    ∃ B : Tanglegram, T.left.prune (T.localPorts C) = some B.left ∧
      T.right.prune (T.localPorts C) = some B.right ∧ B.labels = T.localPorts C := by
  have hsubLeft : T.localPorts C ⊆ T.left.leafLabels :=
    localPorts_subset.trans (mem_labels_of_mem_common_clade hC)
  have hsubRight : T.localPorts C ⊆ T.right.leafLabels := by
    change T.localPorts C ⊆ T.right.leafOrder.toFinset
    rw [← T.sameLabels]
    exact hsubLeft
  obtain ⟨a, ha⟩ := localPorts_nonempty hC hsize
  cases hl : T.left.prune (T.localPorts C) with
  | none => exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp hl)
      (hsubLeft ha) ha).elim
  | some l =>
      cases hr : T.right.prune (T.localPorts C) with
      | none => exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp hr)
          (hsubRight ha) ha).elim
      | some r =>
          have hLlabels : l.leafOrder.toFinset = T.localPorts C :=
            (PlaneTree.leafLabels_prune_some hl).trans (Finset.inter_eq_right.mpr hsubLeft)
          have hRlabels : r.leafOrder.toFinset = T.localPorts C :=
            (PlaneTree.leafLabels_prune_some hr).trans (Finset.inter_eq_right.mpr hsubRight)
          exact ⟨⟨l, r, PlaneTree.prune_leafOrder_nodup hl T.leftNodup,
            PlaneTree.prune_leafOrder_nodup hr T.rightNodup,
            hLlabels.trans hRlabels.symm⟩, rfl, rfl, hLlabels⟩

private theorem forkCut_union_card_gt_one {t : PlaneTree} {f : PlaneTree.ForkCut}
    (hn : t.leafOrder.Nodup) (hf : f ∈ t.forkCuts) :
    1 < (f.1 ∪ f.2).card := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := PlaneTree.forkCut_children_nonempty hf
  refine Finset.one_lt_card.mpr
    ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb, ?_⟩
  intro heq
  exact Finset.disjoint_left.mp (PlaneTree.forkCut_children_disjoint hn hf) ha (heq ▸ hb)

private theorem forkCut_union_mem_clades {t : PlaneTree} {f : PlaneTree.ForkCut}
    (hf : f ∈ t.forkCuts) : f.1 ∪ f.2 ∈ t.clades := by
  induction t with
  | leaf a => simp [PlaneTree.forkCuts] at hf
  | fork l r hl hr =>
      rcases PlaneTree.mem_forkCuts_fork.mp hf with rfl | hf | hf
      · rw [← PlaneTree.leafLabels_fork]
        exact (PlaneTree.fork l r).leafOrder_mem_clades
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hl hf))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hr hf))

/-- Local rooted frontiers are unique up to reflection whenever the local
projections share a frontier. -/
theorem local_common_frontiers_eq_or_reverse {T B : Tanglegram} {C : Finset Nat}
    (hC : C ∈ T.commonClades) (hsize : 1 < C.card)
    (hl : T.left.prune (T.localPorts C) = some B.left)
    (hr : T.right.prune (T.localPorts C) = some B.right)
    (hlabels : B.labels = T.localPorts C) {p q : List Nat}
    (hpL : p ∈ B.left.frontiers) (hpR : p ∈ B.right.frontiers)
    (hqL : q ∈ B.left.frontiers) (hqR : q ∈ B.right.frontiers) :
    p = q ∨ p.reverse = q := by
  apply B.common_frontiers_eq_or_reverse ?_ hpL hpR hqL hqR
  intro l' hL r' hR heq
  rw [hlabels]
  apply projected_clade_eq_all_ports hC hsize hl hr (forkCut_union_mem_clades hL)
  · rw [heq]
    exact forkCut_union_mem_clades hR
  · exact forkCut_union_card_gt_one B.leftNodup hL

end Tanglegram
end Tanglegrams
