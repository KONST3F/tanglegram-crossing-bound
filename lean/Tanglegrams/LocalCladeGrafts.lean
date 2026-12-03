import Tanglegrams.LocalCladeGeometry
import Tanglegrams.Reroot

/-! Projection to ports and independent grafting of a rooted clade partition. -/

namespace Tanglegrams
namespace PlaneTree

/-- A partition into whole subtrees, represented by marked leaves of a skeleton. -/
inductive CladeExpansion where
  | block (marker : Nat) (subtree : PlaneTree)
  | fork (left right : CladeExpansion)

namespace CladeExpansion

def original : CladeExpansion → PlaneTree
  | .block _ t => t
  | .fork l r => .fork l.original r.original

def quotient : CladeExpansion → PlaneTree
  | .block a _ => .leaf a
  | .fork l r => .fork l.quotient r.quotient

def BlocksValid (allowed : Finset (Finset Nat)) : CladeExpansion → Prop
  | .block a t => t.leafLabels ∈ allowed ∧ a = Tanglegram.portRepresentative t.leafLabels
  | .fork l r => l.BlocksValid allowed ∧ r.BlocksValid allowed

def AdmitsBlocks (orders : Nat → List Nat) : CladeExpansion → Prop
  | .block a t => orders a ∈ t.frontiers
  | .fork l r => l.AdmitsBlocks orders ∧ r.AdmitsBlocks orders

private theorem mem_frontier_expansion {p : CladeExpansion}
    {orders : Nat → List Nat} (horders : p.AdmitsBlocks orders)
    {q : List Nat} (hq : q ∈ p.quotient.frontiers) :
    q.flatMap orders ∈ p.original.frontiers := by
  induction p generalizing q with
  | block a t =>
      have heq : q = [a] := by simpa [quotient, frontiers] using hq
      simpa [heq, original, AdmitsBlocks] using horders
  | fork l r hl hr =>
      obtain ⟨pL, hpL, pR, hpR, heq | heq⟩ := mem_frontiers_fork.mp hq
      · exact mem_frontiers_fork.mpr ⟨_, hl horders.1 hpL, _, hr horders.2 hpR,
          Or.inl (by rw [← heq, List.flatMap_append])⟩
      · exact mem_frontiers_fork.mpr ⟨_, hl horders.1 hpL, _, hr horders.2 hpR,
          Or.inr (by rw [← heq, List.flatMap_append])⟩

/-- Independently chosen orders of the blocks extend the selected quotient order. -/
theorem graft_frontier {p : CladeExpansion} {allowed : Finset (Finset Nat)}
    {orders : Nat → List Nat} (hvalid : p.BlocksValid allowed)
    (horders : ∀ t : PlaneTree, t.leafLabels ∈ allowed →
      orders (Tanglegram.portRepresentative t.leafLabels) ∈ t.frontiers)
    {q : List Nat} (hq : q ∈ p.quotient.frontiers) :
    q.flatMap orders ∈ p.original.frontiers := by
  apply mem_frontier_expansion ?_ hq
  clear hq
  induction p with
  | block a t =>
      change orders a ∈ t.frontiers
      rw [hvalid.2]
      exact horders t hvalid.1
  | fork l r hl hr =>
      exact ⟨hl hvalid.1, hr hvalid.2⟩

end CladeExpansion

/-- The specified blocks are disjoint clades covering all the labels. -/
structure CladePartition (t : PlaneTree) (blocks : Finset (Finset Nat)) : Prop where
  are_clades : ∀ B ∈ blocks, B ∈ t.clades
  pairwise_disjoint : ∀ B ∈ blocks, ∀ D ∈ blocks, B ≠ D → Disjoint B D
  covers : ∀ a ∈ t.leafLabels, ∃ B ∈ blocks, a ∈ B

private theorem fork_child_labels_disjoint {l r : PlaneTree}
    (h : (PlaneTree.fork l r).leafOrder.Nodup) : Disjoint l.leafLabels r.leafLabels := by
  have hne := (List.nodup_append.mp h).2.2
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne _ (List.mem_toFinset.mp ha) _ (List.mem_toFinset.mp hb) rfl

private theorem prune_singleton {t : PlaneTree} {a : Nat}
    (hn : t.leafOrder.Nodup) (ha : a ∈ t.leafLabels) :
    t.prune {a} = some (.leaf a) := by
  induction t with
  | leaf b =>
      have heq : a = b := by simpa [leafLabels, leafOrder] using ha
      simp [prune, heq]
  | fork l r hl hr =>
      have hd := fork_child_labels_disjoint hn
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      rw [leafLabels_fork, Finset.mem_union] at ha
      rcases ha with ha | ha
      · have hnot : Disjoint r.leafLabels ({a} : Finset Nat) := by
          rw [Finset.disjoint_singleton_right]
          exact fun hb => Finset.disjoint_left.mp hd ha hb
        simp [prune, hl hnl ha, prune_eq_none_iff.mpr hnot]
      · have hnot : Disjoint l.leafLabels ({a} : Finset Nat) := by
          rw [Finset.disjoint_singleton_right]
          exact fun hb => Finset.disjoint_left.mp hd hb ha
        simp [prune, hr hnr ha, prune_eq_none_iff.mpr hnot]

private theorem prune_congr_on_labels {t : PlaneTree} {S R : Finset Nat}
    (hs : ∀ a ∈ t.leafLabels, a ∈ S ↔ a ∈ R) : t.prune S = t.prune R := by
  induction t with
  | leaf a =>
      have ha := hs a (by simp [leafLabels, leafOrder])
      simp [prune, ha]
  | fork l r hl hr =>
      have hL : l.prune S = l.prune R :=
        hl (fun a ha => hs a (by simp [ha]))
      have hR : r.prune S = r.prune R :=
        hr (fun a ha => hs a (by simp [ha]))
      simp [prune, hL, hR]

private theorem expansion_root {t : PlaneTree} {K : Finset (Finset Nat)}
    (hn : t.leafOrder.Nodup) (hpartition : t.CladePartition K)
    (hroot : t.leafLabels ∈ K) :
    ∃ p : CladeExpansion, p.original = t ∧ p.BlocksValid K ∧
      t.prune (K.image Tanglegram.portRepresentative) = some p.quotient := by
  have hall : K = {t.leafLabels} := by
    apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hroot)
    intro B hB
    by_contra hnB
    have hne : B ≠ t.leafLabels := by simpa using hnB
    obtain ⟨b, hb⟩ := nonempty_of_mem_clades (hpartition.are_clades B hB)
    exact Finset.disjoint_left.mp (hpartition.pairwise_disjoint B hB t.leafLabels hroot hne)
      hb (subset_leafOrder_of_mem_clades (hpartition.are_clades B hB) hb)
  refine ⟨.block (Tanglegram.portRepresentative t.leafLabels) t, rfl, ⟨hroot, rfl⟩, ?_⟩
  rw [hall, Finset.image_singleton]
  exact prune_singleton hn (Tanglegram.portRepresentative_mem t.leafLabels_nonempty)

private theorem block_in_one_child {l r : PlaneTree} {B : Finset Nat}
    (hB : B ∈ (PlaneTree.fork l r).clades)
    (hroot : B ≠ (PlaneTree.fork l r).leafLabels) : B ∈ l.clades ∨ B ∈ r.clades := by
  rcases Finset.mem_insert.mp hB with heq | hB'
  · exact (hroot heq).elim
  · exact Finset.mem_union.mp hB'

private theorem partition_child_left {l r : PlaneTree} {K : Finset (Finset Nat)}
    (h : (PlaneTree.fork l r).CladePartition K) (hn : (PlaneTree.fork l r).leafOrder.Nodup)
    (hroot : (PlaneTree.fork l r).leafLabels ∉ K) :
    l.CladePartition (K.filter (fun B => B ∈ l.clades)) where
  are_clades := fun B hb => (Finset.mem_filter.mp hb).2
  pairwise_disjoint := fun B hb D hd =>
    h.pairwise_disjoint B (Finset.mem_filter.mp hb).1 D (Finset.mem_filter.mp hd).1
  covers := by
    intro a ha
    obtain ⟨B, hB, haB⟩ := h.covers a (by simp [ha])
    have hne : B ≠ (PlaneTree.fork l r).leafLabels := fun e => hroot (e ▸ hB)
    rcases block_in_one_child (h.are_clades B hB) hne with hl | hr
    · exact ⟨B, Finset.mem_filter.mpr ⟨hB, hl⟩, haB⟩
    · exact (Finset.disjoint_left.mp (fork_child_labels_disjoint hn) ha
        (subset_leafOrder_of_mem_clades hr haB)).elim

private theorem partition_child_right {l r : PlaneTree} {K : Finset (Finset Nat)}
    (h : (PlaneTree.fork l r).CladePartition K) (hn : (PlaneTree.fork l r).leafOrder.Nodup)
    (hroot : (PlaneTree.fork l r).leafLabels ∉ K) :
    r.CladePartition (K.filter (fun B => B ∈ r.clades)) where
  are_clades := fun B hb => (Finset.mem_filter.mp hb).2
  pairwise_disjoint := fun B hb D hd =>
    h.pairwise_disjoint B (Finset.mem_filter.mp hb).1 D (Finset.mem_filter.mp hd).1
  covers := by
    intro a ha
    obtain ⟨B, hB, haB⟩ := h.covers a (by simp [ha])
    have hne : B ≠ (PlaneTree.fork l r).leafLabels := fun e => hroot (e ▸ hB)
    rcases block_in_one_child (h.are_clades B hB) hne with hl | hr
    · exact (Finset.disjoint_left.mp (fork_child_labels_disjoint hn)
        (subset_leafOrder_of_mem_clades hl haB) ha).elim
    · exact ⟨B, Finset.mem_filter.mpr ⟨hB, hr⟩, haB⟩

private theorem prune_child_left {l r : PlaneTree} {K : Finset (Finset Nat)}
    (h : (PlaneTree.fork l r).CladePartition K) (hn : (PlaneTree.fork l r).leafOrder.Nodup)
    (hroot : (PlaneTree.fork l r).leafLabels ∉ K) :
    l.prune (K.image Tanglegram.portRepresentative) =
      l.prune ((K.filter (fun B => B ∈ l.clades)).image Tanglegram.portRepresentative) := by
  apply prune_congr_on_labels
  intro a ha
  constructor
  · intro hm
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
    have hne : B ≠ (PlaneTree.fork l r).leafLabels := fun e => hroot (e ▸ hB)
    rcases block_in_one_child (h.are_clades B hB) hne with hl | hr
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB, hl⟩)
    · have hBmem := Tanglegram.portRepresentative_mem (nonempty_of_mem_clades hr)
      exact (Finset.disjoint_left.mp (fork_child_labels_disjoint hn) ha
        (subset_leafOrder_of_mem_clades hr hBmem)).elim
  · intro hm
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hB).1

private theorem prune_child_right {l r : PlaneTree} {K : Finset (Finset Nat)}
    (h : (PlaneTree.fork l r).CladePartition K) (hn : (PlaneTree.fork l r).leafOrder.Nodup)
    (hroot : (PlaneTree.fork l r).leafLabels ∉ K) :
    r.prune (K.image Tanglegram.portRepresentative) =
      r.prune ((K.filter (fun B => B ∈ r.clades)).image Tanglegram.portRepresentative) := by
  apply prune_congr_on_labels
  intro a ha
  constructor
  · intro hm
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
    have hne : B ≠ (PlaneTree.fork l r).leafLabels := fun e => hroot (e ▸ hB)
    rcases block_in_one_child (h.are_clades B hB) hne with hl | hr
    · have hBmem := Tanglegram.portRepresentative_mem (nonempty_of_mem_clades hl)
      exact (Finset.disjoint_left.mp (fork_child_labels_disjoint hn)
        (subset_leafOrder_of_mem_clades hl hBmem) ha).elim
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB, hr⟩)
  · intro hm
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hB).1

private theorem CladeExpansion.blocksValid_mono {p : CladeExpansion}
    {K K' : Finset (Finset Nat)} (h : p.BlocksValid K) (hsub : K ⊆ K') :
    p.BlocksValid K' := by
  induction p with
  | block a t => exact ⟨hsub h.1, h.2⟩
  | fork l r hl hr => exact ⟨hl h.1, hr h.2⟩

/-- A clade partition of an actual tree gives a decomposition whose quotient
is the induced tree on the chosen representatives. -/
theorem exists_clade_expansion {t : PlaneTree} {K : Finset (Finset Nat)}
    (hn : t.leafOrder.Nodup) (hP : t.CladePartition K) :
    ∃ p : CladeExpansion, p.original = t ∧ p.BlocksValid K ∧
      t.prune (K.image Tanglegram.portRepresentative) = some p.quotient := by
  induction t generalizing K with
  | leaf a =>
      obtain ⟨B, hB, _⟩ := hP.covers a (by simp [leafLabels, leafOrder])
      have hroot : B = (PlaneTree.leaf a).leafLabels := by
        simpa [clades, leafLabels, leafOrder] using hP.are_clades B hB
      exact expansion_root hn hP (hroot ▸ hB)
  | fork l r ihl ihr =>
      by_cases hroot : (PlaneTree.fork l r).leafLabels ∈ K
      · exact expansion_root hn hP hroot
      · obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
        obtain ⟨pl, hpl, hplValid, hplPrune⟩ := ihl hnl (partition_child_left hP hn hroot)
        obtain ⟨pr, hpr, hprValid, hprPrune⟩ := ihr hnr (partition_child_right hP hn hroot)
        refine ⟨.fork pl pr, by simp [CladeExpansion.original, hpl, hpr], ?_, ?_⟩
        · exact ⟨CladeExpansion.blocksValid_mono hplValid (Finset.filter_subset _ _),
            CladeExpansion.blocksValid_mono hprValid (Finset.filter_subset _ _)⟩
        · simp [prune, prune_child_left hP hn hroot, prune_child_right hP hn hroot,
            hplPrune, hprPrune, CladeExpansion.quotient]

/-- Pruning retains the whole tree when no leaf is removed. -/
theorem prune_eq_some_self_of_subset (t : PlaneTree) {S : Finset Nat}
    (h : t.leafLabels ⊆ S) : t.prune S = some t := by
  induction t with
  | leaf a =>
      have ha : a ∈ S := h (by simp [leafLabels, leafOrder])
      simp [prune, ha]
  | fork l r hl hr =>
      have hL : l.leafLabels ⊆ S := fun _ ha => h (by simp [ha])
      have hR : r.leafLabels ⊆ S := fun _ ha => h (by simp [ha])
      simp [prune, hl hL, hr hR]

/-- In a tree with distinct labels, retaining precisely the labels of a
subtree gives that original subtree after suppressing unary vertices. -/
theorem GraftContext.prune_fill_clade (c : GraftContext) (t : PlaneTree)
    (hn : (c.fill t).leafOrder.Nodup) : (c.fill t).prune t.leafLabels = some t := by
  induction c with
  | hole => exact prune_eq_some_self_of_subset t (fun _ ha => ha)
  | left c s ih =>
      obtain ⟨hl, _, _⟩ := List.nodup_append.mp hn
      have hcl : t.leafLabels ⊆ (c.fill t).leafLabels :=
        subset_leafOrder_of_mem_clades (c.leafLabels_mem_clades t)
      have hs : Disjoint s.leafLabels t.leafLabels := by
        apply Finset.disjoint_left.mpr
        intro a haS haT
        exact Finset.disjoint_left.mp (fork_child_labels_disjoint hn) (hcl haT) haS
      simp [fill, prune, ih hl, prune_eq_none_iff.mpr hs]
  | right s c ih =>
      obtain ⟨_, hr, _⟩ := List.nodup_append.mp hn
      have hcl : t.leafLabels ⊆ (c.fill t).leafLabels :=
        subset_leafOrder_of_mem_clades (c.leafLabels_mem_clades t)
      have hs : Disjoint s.leafLabels t.leafLabels := by
        apply Finset.disjoint_left.mpr
        intro a haS haT
        exact Finset.disjoint_left.mp (fork_child_labels_disjoint hn) haS (hcl haT)
      simp [fill, prune, ih hr, prune_eq_none_iff.mpr hs]

theorem exists_graftContext_pruned_clade {t : PlaneTree} {C : Finset Nat}
    (hN : t.leafOrder.Nodup) (hC : C ∈ t.clades) :
    ∃ c : GraftContext, ∃ block : PlaneTree,
      t = c.fill block ∧ block.leafLabels = C ∧ t.prune C = some block := by
  obtain ⟨c, b, heq, hlabels⟩ := exists_graftContext_of_mem_clades hC
  refine ⟨c, b, heq, hlabels, ?_⟩
  rw [heq, ← hlabels]
  exact c.prune_fill_clade b (heq ▸ hN)

namespace CladeExpansion

def HasBlock (marker : Nat) (subtree : PlaneTree) : CladeExpansion → Prop
  | .block a t => marker = a ∧ subtree = t
  | .fork l r => l.HasBlock marker subtree ∨ r.HasBlock marker subtree

private theorem exists_context_of_block {p : CladeExpansion} {a : Nat} {t : PlaneTree}
    (h : p.HasBlock a t) : ∃ c : GraftContext, p.original = c.fill t := by
  induction p with
  | block b s => exact ⟨.hole, h.2.symm⟩
  | fork l r hl hr =>
      rcases h with h | h
      · obtain ⟨c, hc⟩ := hl h
        exact ⟨.left c r.original, congrArg (fun t => PlaneTree.fork t r.original) hc⟩
      · obtain ⟨c, hc⟩ := hr h
        exact ⟨.right l.original c, congrArg (PlaneTree.fork l.original) hc⟩

private theorem block_valid_of_hasBlock {p : CladeExpansion} {a : Nat} {t : PlaneTree}
    {K : Finset (Finset Nat)} (hvalid : p.BlocksValid K) (h : p.HasBlock a t) :
    t.leafLabels ∈ K ∧ a = Tanglegram.portRepresentative t.leafLabels := by
  induction p with
  | block b s => rw [h.1, h.2]; exact hvalid
  | fork l r hl hr =>
      exact h.elim (hl hvalid.1) (hr hvalid.2)

private theorem admits_of_blocks {p : CladeExpansion} {orders : Nat → List Nat}
    (h : ∀ a t, p.HasBlock a t → orders a ∈ t.frontiers) : p.AdmitsBlocks orders := by
  induction p with
  | block a t => exact h a t ⟨rfl, rfl⟩
  | fork l r hl hr => exact ⟨hl (fun a t ht => h a t (Or.inl ht)),
      hr (fun a t ht => h a t (Or.inr ht))⟩

/-- The choices need only be valid in the actual induced subtrees. -/
theorem graft_frontier_of_prunes {p : CladeExpansion} {K : Finset (Finset Nat)}
    {orders : Nat → List Nat} (hN : p.original.leafOrder.Nodup) (hvalid : p.BlocksValid K)
    (horders : ∀ B ∈ K, ∀ t : PlaneTree, p.original.prune B = some t →
      orders (Tanglegram.portRepresentative B) ∈ t.frontiers)
    {q : List Nat} (hq : q ∈ p.quotient.frontiers) :
    q.flatMap orders ∈ p.original.frontiers := by
  apply mem_frontier_expansion ?_ hq
  apply admits_of_blocks
  intro a t ha
  obtain ⟨hlabels, hmarker⟩ := block_valid_of_hasBlock hvalid ha
  obtain ⟨c, hc⟩ := exists_context_of_block ha
  have hpr : p.original.prune t.leafLabels = some t := by
    rw [hc]
    exact c.prune_fill_clade t (hc ▸ hN)
  rw [hmarker]
  exact horders t.leafLabels hlabels t hpr

end CladeExpansion

/-- A frontier of the representative projection can be lifted by grafting
admissible frontiers of the partition's actual induced subtrees. -/
theorem graft_frontiers_of_partition {t q : PlaneTree} {K : Finset (Finset Nat)}
    {orders : Nat → List Nat} (hn : t.leafOrder.Nodup)
    (hP : t.CladePartition K)
    (hq : t.prune (K.image Tanglegram.portRepresentative) = some q)
    (horders : ∀ B ∈ K, ∀ s : PlaneTree, t.prune B = some s →
      orders (Tanglegram.portRepresentative B) ∈ s.frontiers)
    {portOrder : List Nat} (hp : portOrder ∈ q.frontiers) :
    portOrder.flatMap orders ∈ t.frontiers := by
  obtain ⟨expansion, he, hv, hprojection⟩ := exists_clade_expansion hn hP
  have hEq : q = expansion.quotient := Option.some.inj (hq.symm.trans hprojection)
  rw [hEq] at hp
  rw [← he]
  apply expansion.graft_frontier_of_prunes (he.symm ▸ hn) hv ?_ hp
  rwa [he]

end PlaneTree

namespace Tanglegram

/-- Local frontier choices at the root and common frontiers of its child
clades combine to a common frontier of the original tanglegram. -/
theorem graft_common_frontier_at_root (T : Tanglegram) (hsize : 1 < T.labels.card)
    {l r : PlaneTree} {orders : Nat → List Nat}
    (hL : T.left.prune (T.localPorts T.labels) = some l)
    (hR : T.right.prune (T.localPorts T.labels) = some r)
    (chooseLeft : ∀ B ∈ T.localChildren T.labels, ∀ s : PlaneTree,
      T.left.prune B = some s → orders (portRepresentative B) ∈ s.frontiers)
    (chooseRight : ∀ B ∈ T.localChildren T.labels, ∀ s : PlaneTree,
      T.right.prune B = some s → orders (portRepresentative B) ∈ s.frontiers)
    {portOrder : List Nat} (hpL : portOrder ∈ l.frontiers) (hpR : portOrder ∈ r.frontiers) :
    portOrder.flatMap orders ∈ T.left.frontiers ∩ T.right.frontiers := by
  have partL : T.left.CladePartition (T.localChildren T.labels) := by
    refine ⟨fun B hB => (Finset.mem_inter.mp (mem_localChildren.mp hB).1).1, ?_, ?_⟩
    · exact fun B hB D hD hne => localChildren_disjoint hB hD hne
    · exact fun _ ha => localChildren_cover T.labels_mem_commonClades hsize ha
  have partR : T.right.CladePartition (T.localChildren T.labels) := by
    refine ⟨fun B hB => (Finset.mem_inter.mp (mem_localChildren.mp hB).1).2, ?_, ?_⟩
    · exact fun B hB D hD hne => localChildren_disjoint hB hD hne
    · intro a ha
      apply localChildren_cover T.labels_mem_commonClades hsize
      change a ∈ T.left.leafOrder.toFinset
      rw [T.sameLabels]
      exact ha
  exact Finset.mem_inter.mpr
    ⟨PlaneTree.graft_frontiers_of_partition T.leftNodup partL hL chooseLeft hpL,
      PlaneTree.graft_frontiers_of_partition T.rightNodup partR hR chooseRight hpR⟩

end Tanglegram
end Tanglegrams
