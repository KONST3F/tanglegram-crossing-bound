import Tanglegrams.Bushes
import Tanglegrams.Bounds

/-! If the two occurrences of every unprotected label use the same gap
of a common protected order, the rendered layout protects those leaves. -/

namespace Tanglegrams

theorem ProtectedTree.BushInGap.kept_before_iff {kept : Finset Nat}
    {order : List Nat} {bush : PlaneTree} {gap x y : Nat}
    (hplace : ProtectedTree.BushInGap kept order bush gap) (hn : order.Nodup)
    (hx : x ∈ bush.leafOrder) (hy : y ∈ kept)
    (hnoKept : ∀ a ∈ bush.leafOrder, a ∉ kept) :
    order.idxOf y < order.idxOf x ↔
      (order.filter (fun a => decide (a ∈ kept))).idxOf y < gap := by
  obtain ⟨pre, suffix, rfl, hcount⟩ := hplace
  have hnoPrefix : x ∉ pre := fun hp =>
    (List.nodup_append.mp (by simpa only [List.append_assoc] using hn :
      (pre ++ (bush.leafOrder ++ suffix)).Nodup)).2.2 x hp x
      (List.mem_append_left _ hx) rfl
  have hxlt : bush.leafOrder.idxOf x < bush.leafOrder.length :=
    List.idxOf_lt_length_of_mem hx
  have hnotBush : y ∉ bush.leafOrder := fun h => hnoKept _ h hy
  have hfilter : bush.leafOrder.filter (fun a => decide (a ∈ kept)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp [hnoKept a ha]
  have hidxX : (pre ++ bush.leafOrder ++ suffix).idxOf x =
      pre.length + bush.leafOrder.idxOf x := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hnoPrefix, List.idxOf_append_of_mem hx]
  rw [hidxX, List.filter_append, List.filter_append, hfilter, List.append_nil, ← hcount]
  by_cases hypre : y ∈ pre
  · have hfiltered : y ∈ pre.filter (fun a => decide (a ∈ kept)) :=
      List.mem_filter.mpr ⟨hypre, by simp [hy]⟩
    rw [List.append_assoc, List.idxOf_append_of_mem hypre, List.idxOf_append_of_mem hfiltered]
    have h₁ := List.idxOf_lt_length_of_mem hypre
    have h₂ := List.idxOf_lt_length_of_mem hfiltered
    omega
  · have hfiltered : y ∉ pre.filter (fun a => decide (a ∈ kept)) :=
      fun h => hypre (List.mem_filter.mp h).1
    rw [List.append_assoc, List.idxOf_append_of_notMem hypre,
      List.idxOf_append_of_notMem hnotBush, List.idxOf_append_of_notMem hfiltered]
    omega

namespace Tanglegram

/-- Agreement on every comparison incident with a protected label. -/
def AgreementOn (layout : Layout) (kept : Finset Nat) (all : Finset Nat) : Prop :=
  ∀ y ∈ kept, ∀ x ∈ all,
    layout.1.idxOf y < layout.1.idxOf x ↔ layout.2.idxOf y < layout.2.idxOf x

theorem crossingsWithin_of_agreementOn (T : Tanglegram) (layout : Layout)
    (agree : AgreementOn layout (T.labels \ T.dirtyLabels) T.labels) :
    T.CrossingsWithin layout T.dirtyLabels := by
  intro pair hpair
  obtain ⟨hlabels, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpair).1
  obtain ⟨a, ha, b, hb, hleft, hright⟩ := (Finset.mem_filter.mp hpair).2
  have hne : a ≠ b := by
    intro heq
    subst b
    exact (Nat.lt_irrefl _ hleft).elim
  have hsize : pair.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpair).1).2
  have hsize' : ({a, b} : Finset Nat).card = 2 := Finset.card_pair_eq_two_iff.mpr hne
  have heq : pair = {a, b} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩) (by omega)).symm
  intro x hx
  have hxa : x = a ∨ x = b := by simpa [heq] using hx
  by_contra hxd
  rcases hxa with rfl | rfl
  · have hc := (agree x (Finset.mem_sdiff.mpr ⟨hlabels ha, hxd⟩) b (hlabels hb)).mp hleft
    exact (Nat.lt_asymm hc hright).elim
  · have hc := (agree x (Finset.mem_sdiff.mpr ⟨hlabels hb, hxd⟩) a (hlabels ha)).mpr hright
    exact (Nat.lt_asymm hc hleft).elim

/-- On each side an unprotected label lies in a bush assigned to the same gap. -/
def EqualBushGapsOn (T : Tanglegram) (kept : Finset Nat) (left right : List Nat) : Prop :=
  ∀ x ∈ T.labels, x ∉ kept →
    ∃ (lBush rBush : PlaneTree) (gap : Nat),
      x ∈ lBush.leafOrder ∧ x ∈ rBush.leafOrder ∧
      (∀ a ∈ lBush.leafOrder, a ∉ kept) ∧ (∀ a ∈ rBush.leafOrder, a ∉ kept) ∧
      ProtectedTree.BushInGap kept left lBush gap ∧ ProtectedTree.BushInGap kept right rBush gap

abbrev EqualBushGaps (T : Tanglegram) (left right : List Nat) : Prop :=
  T.EqualBushGapsOn (T.labels \ T.dirtyLabels) left right

/-- The gap-assignment step yields an actual admissible layout in the original model.

The hypothesis records, for each unprotected leaf, its two bushes and their
common gap. This theorem uses no assumptions about how those gaps were chosen. -/
theorem agreementOn_of_equal_bush_gaps (T : Tanglegram) {left right : ProtectedTree}
    {kept : Finset Nat} (inside : kept ⊆ T.labels)
    (hleft : left.tree = T.left) (hright : right.tree = T.right)
    (bl br sl sr : AttachmentAddress → Bool)
    (sameKept :
      (left.render bl sl).filter (fun a => decide (a ∈ kept)) =
      (right.render br sr).filter (fun a => decide (a ∈ kept)))
    (gaps : T.EqualBushGapsOn kept (left.render bl sl) (right.render br sr)) :
    ∃ layout ∈ T.layouts, AgreementOn layout kept T.labels := by
  let l := left.render bl sl
  let r := right.render br sr
  have hlmem : l ∈ T.left.frontiers := hleft ▸ left.render_mem_frontiers bl sl
  have hrmem : r ∈ T.right.frontiers := hright ▸ right.render_mem_frontiers br sr
  have hlperm := PlaneTree.mem_frontiers_perm hlmem
  have hrperm := PlaneTree.mem_frontiers_perm hrmem
  have hlnd := hlperm.nodup_iff.mpr T.leftNodup
  have hrnd := hrperm.nodup_iff.mpr T.rightNodup
  refine ⟨(l, r), Finset.mem_product.mpr ⟨hlmem, hrmem⟩, ?_⟩
  intro y hy x hx
  change l.idxOf y < l.idxOf x ↔ r.idxOf y < r.idxOf x
  by_cases hxkept : x ∈ kept
  · have keepY : decide (y ∈ kept) = true := decide_eq_true hy
    have keepX : decide (x ∈ kept) = true := decide_eq_true hxkept
    have yLabel := inside hy
    have yLeft := List.mem_toFinset.mp yLabel
    have xLeft := List.mem_toFinset.mp hx
    have yRight : y ∈ T.right.leafOrder := List.mem_toFinset.mp (T.sameLabels ▸ yLabel)
    have xRight : x ∈ T.right.leafOrder := List.mem_toFinset.mp (T.sameLabels ▸ hx)
    have leftiff := PlaneTree.filter_preserves_idxOf_lt (fun a => decide (a ∈ kept)) y x l
      (List.mem_filter.mpr ⟨hlperm.mem_iff.mpr yLeft, keepY⟩)
      (List.mem_filter.mpr ⟨hlperm.mem_iff.mpr xLeft, keepX⟩)
    have rightiff := PlaneTree.filter_preserves_idxOf_lt (fun a => decide (a ∈ kept)) y x r
      (List.mem_filter.mpr ⟨hrperm.mem_iff.mpr yRight, keepY⟩)
      (List.mem_filter.mpr ⟨hrperm.mem_iff.mpr xRight, keepX⟩)
    rw [← leftiff, ← rightiff, sameKept]
  · obtain ⟨lBush, rBush, gap, hxl, hxr, hnl, hnr, gl, gr⟩ := gaps x hx hxkept
    rw [gl.kept_before_iff hlnd hxl hy hnl, gr.kept_before_iff hrnd hxr hy hnr, sameKept]

theorem cleanLayout_of_equal_bush_gaps (T : Tanglegram) {left right : ProtectedTree}
    (hleft : left.tree = T.left) (hright : right.tree = T.right)
    (bl br sl sr : AttachmentAddress → Bool)
    (sameKept :
      (left.render bl sl).filter (fun a => decide (a ∈ T.labels \ T.dirtyLabels)) =
      (right.render br sr).filter (fun a => decide (a ∈ T.labels \ T.dirtyLabels)))
    (gaps : T.EqualBushGaps (left.render bl sl) (right.render br sr)) : T.CleanLayout := by
  obtain ⟨layout, admissible, agreement⟩ := T.agreementOn_of_equal_bush_gaps Finset.sdiff_subset
    hleft hright bl br sl sr sameKept gaps
  exact ⟨layout, admissible, T.crossingsWithin_of_agreementOn layout agreement⟩

end Tanglegram
end Tanglegrams
