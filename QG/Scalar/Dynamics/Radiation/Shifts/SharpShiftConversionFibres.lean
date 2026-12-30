import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
import QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators

/-! Exterior events on the Cartesian spectator fibres of a labelled conversion. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral
open ScalarConversion (spectatorFibres)
open private spectatorFibres_ae from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
open private spectatorChart spectatorChart_preserving from QG.Scalar.Fields.Occupation.ScalarConversionFock

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

private abbrev ConversionModeLp (n : ℕ) := Lp ℂ 2 (dm n)

private def conversionModeEvent {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) (F : Set Y) (n : ℕ) : Set (Modes n) :=
  {p | A.value p.1 p.2 ∈ F}

private theorem conversionModeEvent_measurable {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet (conversionModeEvent A F n) := by
  have hEq : conversionModeEvent A F n = ⋃ σ : Spins n,
      Prod.fst ⁻¹' ((fun k => A.value k σ) ⁻¹' F) ∩ Prod.snd ⁻¹' {σ} := by
    ext p
    simp only [conversionModeEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨p.2,h,rfl⟩, fun ⟨σ,h,hσ⟩ => hσ ▸ h⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun σ => ((A.measurable σ hF).preimage measurable_fst).inter
    ((measurableSet_singleton σ).preimage measurable_snd)

private def conversionModeCut {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (n : ℕ) :
    ConversionModeLp n →L[ℂ] ConversionModeLp n := hardModeCut (conversionModeEvent_measurable A hF n)

private theorem conversionFibre_event_wave {Y : Type} [MeasurableSpace Y]
    {d n : ℕ} (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    (u : ConversionModeLp (d+n)) :
    ∀ᵐ x ∂dm n, ∀ᵐ y ∂dm d,
      spectatorFibres d n (conversionModeCut A hF (d+n) u) x y =
        if A.value (join y x).1 (join y x).2 ∈ F then spectatorFibres d n u x y else 0 := by
  have hMask := hardModeCut_ae (conversionModeEvent_measurable A hF (d+n)) u
  have hPull := Measure.ae_ae_of_ae_prod
    ((spectatorChart_preserving d n).quasiMeasurePreserving.ae hMask)
  filter_upwards [spectatorFibres_ae (conversionModeCut A hF (d+n) u),
    spectatorFibres_ae u, hPull] with x hx hu hj
  filter_upwards [hx,hu,hj] with y hy hy' hxy
  have hChart : spectatorChart d n (x,y) = join y x := by
    change joinEquiv d n (y,x) = _
    rw [joinEquiv_apply]
  rw [hChart] at hxy
  change conversionModeCut A hF (d+n) u (join y x) =
    (conversionModeEvent A F (d+n)).indicator u (join y x) at hxy
  rw [hy, hxy, hy']
  by_cases he : A.value (join y x).1 (join y x).2 ∈ F
  · rw [ite_eq_left he, indicator_of_mem (show join y x ∈ conversionModeEvent A F (d+n) from he)]
  · rw [ite_eq_right he, indicator_of_notMem (show join y x ∉ conversionModeEvent A F (d+n) from he)]

private theorem conversionFibre_active_cut {Y : Type} [MeasurableSpace Y]
    {d n : ℕ} (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) {R : Set (Modes d)}
    (hR : MeasurableSet R) (hDel : ∀ y ∈ R, ∀ x : Modes n,
      A.value (join y x).1 (join y x).2 = A.value x.1 x.2)
    (u : ConversionModeLp (d+n)) :
    ∀ᵐ x ∂dm n,
      hardModeCut hR (spectatorFibres d n (conversionModeCut A hF (d+n) u) x) =
        if A.value x.1 x.2 ∈ F then hardModeCut hR (spectatorFibres d n u x) else 0 := by
  filter_upwards [conversionFibre_event_wave A hF u] with x hx
  apply Lp.ext
  filter_upwards [hx, hardModeCut_ae hR (spectatorFibres d n (conversionModeCut A hF (d+n) u) x),
    hardModeCut_ae hR (spectatorFibres d n u x), Lp.coeFn_zero ℂ 2 (dm d)] with y hy h₁ h₂ hz
  rw [h₁]
  by_cases hyR : y ∈ R
  · rw [indicator_of_mem hyR, hy, hDel y hyR x]
    split_ifs with h
    · exact (h₂.trans (indicator_of_mem hyR _)).symm
    · exact (hz.trans (Pi.zero_apply y)).symm
  · rw [indicator_of_notMem hyR]
    split_ifs with h
    · exact (h₂.trans (indicator_of_notMem hyR _)).symm
    · exact (hz.trans (Pi.zero_apply y)).symm

private theorem conversionFibre_out_cut {Y : Type} [MeasurableSpace Y]
    {d n : ℕ} (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) {R : Set (Modes d)}
    (hR : MeasurableSet R) (hDel : ∀ y ∈ R, ∀ x : Modes n,
      A.value (join y x).1 (join y x).2 = A.value x.1 x.2)
    (u : ConversionModeLp (d+n))
    (hSupport : ∀ᵐ x ∂dm n, hardModeCut hR (spectatorFibres d n u x) = spectatorFibres d n u x) :
    ∀ᵐ x ∂dm n, spectatorFibres d n (conversionModeCut A hF (d+n) u) x =
        if A.value x.1 x.2 ∈ F then spectatorFibres d n u x else 0 := by
  filter_upwards [conversionFibre_event_wave A hF u, hSupport] with x hx hs
  apply Lp.ext
  filter_upwards [hx, hardModeCut_ae hR (spectatorFibres d n u x), Lp.coeFn_zero ℂ 2 (dm d)] with y hy hcut hz
  rw [hy]
  by_cases hyR : y ∈ R
  · rw [hDel y hyR x]
    split_ifs with h
    · rfl
    · exact (hz.trans (Pi.zero_apply y)).symm
  · have hy0 : spectatorFibres d n u x y = 0 := by rwa [hs, indicator_of_notMem hyR] at hcut
    split_ifs <;> simp only [hy0, hz, Pi.zero_apply]

/-- The same exterior test acts on the input and output of a rectangular
active map if the labelled transfer reads by that map on each spectator
fibre and its two active cuts ignore the exterior test. -/
private theorem conversion_fibre_intertwines {Y : Type} [MeasurableSpace Y]
    {i o n : ℕ} (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    {R : Set (Modes i)} {S : Set (Modes o)} (hR : MeasurableSet R) (hS : MeasurableSet S)
    (hIn : ∀ p ∈ R, ∀ x : Modes n, A.value (join p x).1 (join p x).2 = A.value x.1 x.2)
    (hOut : ∀ p ∈ S, ∀ x : Modes n, A.value (join p x).1 (join p x).2 = A.value x.1 x.2)
    (G : ConversionModeLp i →L[ℂ] ConversionModeLp o)
    (hG₁ : ∀ u, G (hardModeCut hR u) = G u) (hG₂ : ∀ u, hardModeCut hS (G u) = G u)
    (K : ConversionModeLp (i+n) →L[ℂ] ConversionModeLp (o+n))
    (hRead : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres o n (K u) x = G (spectatorFibres i n u x)) :
    (conversionModeCut A hF (o+n)).comp K = K.comp (conversionModeCut A hF (i+n)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply (spectatorFibres o n).injective
  apply Lp.ext
  have hSupp : ∀ᵐ x ∂dm n, hardModeCut hS (spectatorFibres o n (K u) x) = spectatorFibres o n (K u) x :=
    (hRead u).mono fun x hx => by rw [hx, hG₂]
  change ∀ᵐ x ∂dm n,
    spectatorFibres o n (conversionModeCut A hF (o+n) (K u)) x =
      spectatorFibres o n (K (conversionModeCut A hF (i+n) u)) x
  filter_upwards [conversionFibre_out_cut A hF hS hOut (K u) hSupp, hRead u,
    hRead (conversionModeCut A hF (i+n) u), conversionFibre_active_cut A hF hR hIn u]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, ← hG₁ (spectatorFibres i n (conversionModeCut A hF (i+n) u) x), h₄]
  by_cases hx : A.value x.1 x.2 ∈ F <;> simp only [hx, ite_true, ite_false, hG₁, map_zero]

private theorem conversion_mode_fock_column {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (hbar : ℝ) (n : ℕ) :
    (hardFockColumn (completedSectors.fock hbar) n).comp ((A.spectral completedSectors).P F) =
      (conversionModeCut A hF n).comp (hardFockColumn (completedSectors.fock hbar) n) := by
  let G := completedSectors.fock hbar
  let P := (A.spectral completedSectors).P F
  let C := hardFockColumn G n
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  have hWave := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins n)))).ae
    (A.event completedSectors F hF v n)
  filter_upwards [hardFockColumn_ae G n (P v), hardFockColumn_ae G n v, hWave,
    hardModeCut_ae (conversionModeEvent_measurable A hF n) (C v)] with p hp hv hw hc
  change C (P v) p = conversionModeCut A hF n (C v) p
  change conversionModeCut A hF n (C v) p = (conversionModeEvent A F n).indicator (C v) p at hc
  rw [hp, hc]
  change completedSectors.wave n (P v) p.1 p.2 = _
  rw [hw p.2]
  by_cases he : A.value p.1 p.2 ∈ F
  · rw [ite_eq_left he, indicator_of_mem (show p ∈ conversionModeEvent A F n from he), hv]
    rfl
  · rw [ite_eq_right he, indicator_of_notMem (show p ∉ conversionModeEvent A F n from he)]

private theorem conversion_fock_intertwines {Y : Type} [MeasurableSpace Y] {i o : ℕ}
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (hbar : ℝ)
    (K : ConversionModeLp i →L[ℂ] ConversionModeLp o)
    (hK : (conversionModeCut A hF o).comp K = K.comp (conversionModeCut A hF i)) :
    Commute ((A.spectral completedSectors).P F) (hardFockCollision (completedSectors.fock hbar) K) := by
  let G := completedSectors.fock hbar
  let P := (A.spectral completedSectors).P F
  let M := conversionModeCut A hF
  let C := hardFockColumn G
  have hIn : (C i).comp P = (M i).comp (C i) := conversion_mode_fock_column A hF hbar i
  have hOut : (C o).comp P = (M o).comp (C o) := conversion_mode_fock_column A hF hbar o
  have hP : P.adjoint = P := ((A.spectral completedSectors).symm F hF).adjoint_eq
  have hM : (M o).adjoint = M o := (hardModeCut_selfAdjoint (conversionModeEvent_measurable A hF o)).adjoint_eq
  have hOut' : P.comp (C o).adjoint = (C o).adjoint.comp (M o) := by
    have hh := congrArg ContinuousLinearMap.adjoint hOut
    simpa only [ContinuousLinearMap.adjoint_comp, hM, hP] using hh
  change P.comp ((C o).adjoint.comp (K.comp (C i))) = ((C o).adjoint.comp (K.comp (C i))).comp P
  calc
    _ = (P.comp (C o).adjoint).comp (K.comp (C i)) := (ContinuousLinearMap.comp_assoc ..).symm
    _ = (C o).adjoint.comp (((M o).comp K).comp (C i)) := by rw [hOut', ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]
    _ = (C o).adjoint.comp (K.comp ((C i).comp P)) := by rw [hK, ContinuousLinearMap.comp_assoc, hIn]
    _ = _ := by rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

end QG.Scalar.Dynamics.Radiation
