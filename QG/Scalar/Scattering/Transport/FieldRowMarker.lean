import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableCarrier
import QG.Scalar.Scattering.Transport.FieldCutSpan

/-! A physical body row has one fixed relative marker profile on
each slot patch, even after taking the whole closed row span. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BindingRanges
open private marker_measurable from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableCarrier

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n m : ℕ} {copy hard : Bool} {U : Set ℝ}

def fieldMarkerPatch (c : Constants) (a : ℝ) (copy : Bool) (n : ℕ) : Set (Shell (n+3)) :=
  {q | ∀ i : Fin n, Body.marker a copy (frequency c (q (i.castAdd 3))) = 0}

theorem fieldMarkerPatch_measurable (c : Constants) (a : ℝ) (copy : Bool) (n : ℕ) :
    MeasurableSet (fieldMarkerPatch c a copy n) := by
  rw [fieldMarkerPatch, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((marker_measurable a copy).comp (QG.Scalar.Binding.RowTablePrice.measurable_frequency_at c (i.castAdd 3)))
    measurable_const

def fieldMarkerWeight (c : Constants) (a : ℝ) (copy : Bool) (n : ℕ) : Shell (n+3) → ℂ :=
  (fieldMarkerPatch c a copy n).indicator fun q =>
    ((∏ i : Fin 3, Body.marker a copy (frequency c (q (Fin.natAdd n i)))) : ℝ)

private def markerSlots (n : ℕ) : Finset (Fin (n+3)) :=
  (Finset.univ : Finset (Fin 3)).map (Fin.natAddEmb n)

private theorem not_markerSlot (i : Fin n) : i.castAdd 3 ∉ markerSlots n := by
  intro hi
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
  have h : n + j.val = i.val := congrArg Fin.val hj
  omega

private theorem markerSlot_mem (i : Fin 3) : Fin.natAdd n i ∈ markerSlots n :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem markerSlots_eq (τ : Equiv.Perm (Fin (n+3))) {q : Shell (n+3)}
    {a : ℝ} (hq : q ∈ fieldMarkerPatch c a copy n)
    (ht : (∏ i : Fin 3, Body.marker a copy (frequency c (q (τ (Fin.natAdd n i))))) ≠ 0) :
    (markerSlots n).map τ.toEmbedding = markerSlots n := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map])
  intro j hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
  have h := Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ _)
  change τ (Fin.natAdd n i) ∈ markerSlots n
  generalize τ (Fin.natAdd n i) = u at *
  cases u using Fin.addCases with
  | left j => exact (h (hq j)).elim
  | right j => exact markerSlot_mem j

private theorem markerResidual (τ : Equiv.Perm (Fin (n+3)))
    (h : (markerSlots n).map τ.toEmbedding = markerSlots n) (q : Shell (n+3)) :
    (Fin.append (q ∘ Fin.castAdd 3) (0 : Shell 3)) ∘ (τ ∘ Fin.castAdd 3) =
      (q ∘ (τ ∘ Fin.castAdd 3) : Shell n) := by
  funext i
  have hn : τ (i.castAdd 3) ∉ markerSlots n := by
    rw [← h]
    exact fun he => not_markerSlot i ((Finset.mem_map' τ.toEmbedding).mp he)
  simp only [Function.comp_apply]
  generalize τ (i.castAdd 3) = u at *
  cases u using Fin.addCases with
  | left j => exact Fin.append_left _ _ j
  | right j => exact (hn (markerSlot_mem j)).elim

private theorem sectionMarker_factor (a : ℝ) (s : Spins (n+3)) (g : Space3 → Sector n) :
    ∃ F : Shell n × Space3 → ℂ, ∀ q : Shell (n+3),
      (fieldMarkerPatch c a copy n).indicator
        (fun w => Body.sectionWave p x a copy hard U g w s) q =
        fieldMarkerWeight c a copy n q *
          F (q ∘ Fin.castAdd 3, c.length • ∑ i : Fin 3, q (Fin.natAdd n i)) := by
  let residual (τ : Equiv.Perm (Fin (n+3))) (z : Shell n) : Shell n :=
    Fin.append z (0 : Shell 3) ∘ (τ ∘ Fin.castAdd 3)
  let entry (z : Shell n) (P : Space3) (τ : Equiv.Perm (Fin (n+3))) :=
    let s' := s ∘ τ ∘ Fin.castAdd 3
    if (markerSlots n).map τ.toEmbedding = markerSlots n ∧
        (∀ i : Fin 3, s (τ (Fin.natAdd n i)) = sc) ∧
        Body.row p c a copy hard P (residual τ z) s' ∧
        Body.price p c a hard (residual τ z) ∈ U then g P (residual τ z) s' else 0
  refine ⟨fun z => ∑ τ, entry z.1 z.2 τ, fun q => ?_⟩
  by_cases hq : q ∈ fieldMarkerPatch c a copy n
  · rw [indicator_of_mem hq, fieldMarkerWeight, indicator_of_mem hq, Body.sectionWave,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases ht : (markerSlots n).map τ.toEmbedding = markerSlots n
    · have hsum := congrArg (fun I : Finset (Fin (n+3)) => ∑ i ∈ I, q i) ht
      have hprod := congrArg (fun I : Finset (Fin (n+3)) =>
        ∏ i ∈ I, Body.marker a copy (frequency c (q i))) ht
      simp only [markerSlots, Finset.sum_map, Finset.prod_map, Equiv.coe_toEmbedding,
        Fin.natAddEmb_apply] at hsum hprod
      simp only [entry, ht, true_and, residual, markerResidual τ ht, hsum, hprod]
      simp only [Function.comp_def]
      split_ifs <;> simp
    · have hz : (∏ i : Fin 3, Body.marker a copy (frequency c (q (τ (Fin.natAdd n i))))) = 0 :=
        not_ne_iff.mp (mt (markerSlots_eq τ hq) ht)
      simp [entry,ht,hz]
  · simp [fieldMarkerWeight, hq]

theorem fieldRowMarker_factor {v : x.H.E} (hv : v ∈ rowSpan x p m copy U) (s : Spins (n+3)) :
    ∃ F : Shell n → Space3 → ℂ, ∀ᵐ q ∂volume,
      (fieldMarkerPatch c (scale m) copy n).indicator
        (fun w => x.F.wave (n+3) v w s) q = fieldMarkerWeight c (scale m) copy n q *
          F (q ∘ Fin.castAdd 3) (c.length • ∑ i : Fin 3, q (Fin.natAdd n i)) := by
  let obs (q : Shell (n+3)) := ((q ∘ Fin.castAdd 3 : Shell n),
    c.length • ∑ i : Fin 3, q (Fin.natAdd n i))
  obtain ⟨F,hF⟩ := fieldCut_span_factor (x := x) s (fieldMarkerPatch c (scale m) copy n)
    (fieldMarkerWeight c (scale m) copy n) obs (by
      rintro u ⟨l,g,h,hoff,hw⟩
      by_cases hl : n = l
      · subst l
        obtain ⟨F,hF⟩ := sectionMarker_factor (x := x) (p := p) (copy := copy) (hard := h)
          (U := U) (scale m) s g
        refine ⟨F, ?_⟩
        filter_upwards [hw] with q hq
        simpa only [indicator, hq, obs] using hF q
      · refine ⟨0, ?_⟩
        filter_upwards [hoff (n+3) (by omega)] with q hq
        simp [indicator, hq]) hv
  exact ⟨Function.curry F, hF⟩

theorem fieldRowMarker_cover (hm : 1024 ≤ m) {v : x.H.E} (hv : v ∈ rowSpan x p m copy U)
    (s : Spins (n+3)) : ∀ᵐ q ∂volume, x.F.wave (n+3) v q s ≠ 0 →
      ∃ τ : Equiv.Perm (Fin (n+3)), q ∘ τ ∈ fieldMarkerPatch c (scale m) copy n := by
  apply fieldCut_span_support (x := x) s _ _ hv
  rintro u ⟨l,g,h,hoff,hw⟩
  by_cases hl : n = l
  · subst l
    filter_upwards [hw] with q hq hn
    rw [hq] at hn
    obtain ⟨τ,_,hr,_⟩ := QG.Scalar.Binding.MarkerRows.sectionWave_witness p hn
    refine ⟨τ, fun i => ?_⟩
    apply not_ne_iff.mp
    intro hmarker
    apply QG.Scalar.Binding.MarkerRows.marker_not_residual hm hm (by omega) (by omega) hmarker
    rcases hr.2.2.2.2.1 i with h₁ | h₂ | ⟨_,h₃ | ⟨_,h₄⟩⟩
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr (Or.inl h₃))
    · exact Or.inr (Or.inr (Or.inr h₄))
  · filter_upwards [hoff (n+3) (by omega)] with q hq hn
    exact (hn (by simp [hq])).elim

end QG.Scalar.Scattering
