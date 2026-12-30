import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles

/-! Transfer of the synthesized profile bounds through the canonical inverse. -/

open Filter MeasureTheory
open QG.Boson QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators ContDiff ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private completed_real_smul from QG.Scalar.Measurements.Stations.QuantumFields.StationPatchScale
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b C : ℝ} {z : Label}
  {D : QG.Canonical.Null.Diamond e b z} {H : Harmonics} (V : QG.Canonical.Null.Inverse H D true C)
  {ι : Type} [Fintype ι] (F : ι → Bool → Profile) (hF : ∀ i s, completed D.B (F i s))
  (a : ι → Bool → ℝ)

include hF

/-- The inverse maps finite real syntheses to the same amplitude syntheses almost everywhere. -/
theorem stationAxes_sum :
    let Y := ∑ i, ∑ s, a i s • F i s
    completed D.B Y ∧ V.f Y =ᵐ[volume] ∑ i, ∑ s, a i s • V.f (F i s) := by
  classical
  dsimp only
  have hZero : completed D.B (0 : Profile) := by
    have hHalf : halfSq (0 : Profile) = 0 := by simp [halfSq]
    refine ⟨fun _ => ⟨measurable_const, fun _ _ => rfl⟩, hHalf ▸ ENNReal.zero_lt_top, ?_⟩
    intro ε hε
    refine ⟨0, ⟨⟨∅, isCompact_empty, Set.empty_subset _, by simp⟩, fun _ _ => contDiff_const,
      by simp⟩, ?_⟩
    rw [sub_zero, hHalf]
    exact ENNReal.ofReal_pos.mpr hε
  have hVZero : V.f 0 =ᵐ[volume] (0 : Amp) := by
    simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using
      V.realLinear 0 0 hZero hZero (-1)
  have hSum (J : Finset (ι × Bool)) :
      completed D.B (∑ q ∈ J, a q.1 q.2 • F q.1 q.2) ∧
      V.f (∑ q ∈ J, a q.1 q.2 • F q.1 q.2) =ᵐ[volume]
        ∑ q ∈ J, a q.1 q.2 • V.f (F q.1 q.2) := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro hZero hVZero
    | @insert q J hq ih =>
        simp only [Finset.sum_insert hq]
        have hRow := hF q.1 q.2
        have hScaled := completed_real_smul hRow (a q.1 q.2)
        have hNeg := QG.Scalar.Laboratory.completed_sub_profiles hZero ih.1
        refine ⟨?_, (V.realLinear (F q.1 q.2) _ hRow ih.1 (a q.1 q.2)).trans
          (EventuallyEq.rfl.add ih.2)⟩
        simpa only [zero_sub, sub_neg_eq_add] using
          QG.Scalar.Laboratory.completed_sub_profiles hScaled hNeg
  simpa only [Fintype.sum_prod_type] using hSum Finset.univ

/-- The canonical inverse's norm and energy bounds hold for the synthesized amplitude. -/
theorem stationAxes_transfer (hY : energyDomain true D.B (∑ i, ∑ s, a i s • F i s)) :
    let Y := ∑ i, ∑ s, a i s • F i s
    let u := ∑ i, ∑ s, a i s • V.f (F i s)
    let v := weightedAmp u (fun p => Real.sqrt (b * ‖p‖))
    Amplitude u ∧ normAmp u ≤ C * halfNorm Y ∧ Amplitude v ∧
      b * (energyForm true D.B Y).toReal / C ≤ normAmp v ^ 2 ∧
      normAmp v ^ 2 ≤ C * (b * (energyForm true D.B Y).toReal) := by
  intro Y u v
  have hSum : completed D.B Y ∧ V.f Y =ᵐ[volume] u := stationAxes_sum V F hF a
  obtain ⟨hu, _, hNorm⟩ := V.norm Y hSum.1
  obtain ⟨hv, hLower, hUpper⟩ := V.energy Y hY
  have hWeighted : weightedAmp (V.f Y) (fun p => Real.sqrt (b * ‖p‖)) =ᵐ[volume] v :=
    hSum.2.mono (fun _ he => by simp only [v, weightedAmp, he])
  refine ⟨amplitude_of_ae_eq hu hSum.2, (normAmp_ae_eq hSum.2).symm.trans_le hNorm,
    amplitude_of_ae_eq hv hWeighted, ?_, ?_⟩
  · rwa [← normAmp_ae_eq hWeighted]
  · rwa [← normAmp_ae_eq hWeighted]

end QG.Scalar.Measurements.Stations
