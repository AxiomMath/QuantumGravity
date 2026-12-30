import QG.Scalar.Integration.Propagation.RegisteredConeMesh
import QG.Scalar.Scattering.UpperClock.Calibration.PaidEinsteinFit

/-! Both spectral roundings and the physical polar on the region
defined by the selected cone profile. Keep the actual ordered rows
and their fine resolution before choosing the two delays. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Recognition Canonical Canonical.CellRegion Canonical.RadialDelay Scattering
open Canonical.UpperClock (Fit)
open private fittedDelay fittedDelay_match from QG.Scalar.Scattering.PhysicalRadialFit

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem cone_fit_delay {c : Constants} {x : Realized c}
    {M : RadialDelay.UpperMesh} {W : Windows} {ϑ : LogMass.Cutoff}
    {V : CellReserve.Data x M ϑ} {α α₀ : ℝ}
    (R : Fit (physicalDelayDesign c M W) V) (hm : PhysicalFittedMatch R α)
    (hc : FittedCountBound R) (hf : α = α₀ → FittedFieldAction R)
    (d' : Design c M) (hd : d'.windows = W) :
    ∃ Y : Fit d' V, Y.region.profiles = R.region.profiles ∧
      Y.region.carrierStart = R.region.carrierStart ∧ Y.flat = R.flat ∧ Y.map = R.map ∧
      PhysicalFittedMatch Y α ∧ FittedCountBound Y ∧ (α = α₀ → FittedFieldAction Y) := by
  subst W
  exact ⟨fittedDelay d' R,rfl,rfl,rfl,rfl,fittedDelay_match d' R hm,hc,fun he => hf he⟩

/-- Apply the registered rounding theorem to the selected stages
themselves. In particular the exterior ramp and the active projection
both use F.epsilon. The two field ends use one polar threshold. -/
theorem exists_cone_fit {c : Constants} {x : Realized c}
    {M : RadialDelay.UpperMesh} (W : Windows) (C : CellReserve.Blocks M)
    (hRes : 1 ≤ C.Eres) (F : Profiles) {carrierStart : ℝ} (hCarrier : 0 < carrierStart)
    (ha : 0 < C.a) (h4 : C.a ≤ 4) (hFloor : 4 / c.mass ≤ C.Eres)
    (h16 : 16 ≤ C.Eres) (hSoft : 16 / C.a ≤ C.Eres) (hStage : ∀ r, 3 ≤ W.stage r)
    (hSlow : ∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r))
    {C₀ b₀ : ℝ} (b L : ℕ → ℝ) {J : ℕ} (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j)
    (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j)
    (S : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (trialOrderedEinsteinTerms c j))
    (hPaid : ∀ r ≥ scale C.trialPower, ∃ hj : J ≤ W.stage r,
      (S ⟨W.stage r,hj⟩).onset ≤ r ∧ Real.exp ((W.stage r : ℝ)^4) ≤ r) :
    let d := physicalDelayDesign c M W
    let A := activeProjectionData x d F ha hCarrier C.trialPower (fun r _ => hStage r)
    let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
    let middle := Ioo (1/3 : ℝ) (2/3)
    let widths := Ioo (0 : ℝ) 1
    ∃ onset : ∀ i ≥ C.trialPower, ∃ hj : J ≤ W.stage (scale i),
        (S ⟨W.stage (scale i),hj⟩).onset ≤ scale i,
      let rows := fun i => if C.trialPower ≤ i then
        trialOrderedGramShell x (trialOrderedExteriorTaper_measurable W i) d A i
          (trialOrderedGramDyadic x d A b L (trialOrderedEinsteinTerms c) hJ hb hbj hL S onset i)
        else 0
      ∃ (G : TrialShellBounds x.F.energy rows (c.mass*C.a) (24*(c.mass/4800)/c.mass))
        (T : RegisteredShellFineTrial (d := d) (V := V) A G),
      ∃ α₀ ∈ middle, ∀ α ∈ widths, ∃ R : Fit d V,
        R.region = A ∧ R.flat = T.joint ∧ PhysicalFittedMatch R α ∧ FittedCountBound R ∧
        (α = α₀ → FittedFieldAction R) ∧
        ∀ d' : Design c M, d'.windows = W → ∃ Y : Fit d' V,
          Y.region.profiles = F ∧ Y.region.carrierStart = carrierStart ∧
          Y.flat = T.joint ∧ Y.map = R.map ∧ PhysicalFittedMatch Y α ∧
          FittedCountBound Y ∧ (α = α₀ → FittedFieldAction Y) := by
  intro d A V middle widths
  have dyad (i) (hi : C.trialPower ≤ i) :=
    hPaid _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
  have onset (i) (hi : C.trialPower ≤ i) :
      ∃ hj : J ≤ W.stage (scale i), (S ⟨W.stage (scale i),hj⟩).onset ≤ scale i :=
    (dyad i hi).imp fun _ h => h.1
  have count (i) (hi : C.trialPower ≤ i) : Real.exp ((W.stage (scale i) : ℝ)^4) ≤ scale i := by
    obtain ⟨_,_,h⟩ := dyad i hi
    exact h
  obtain ⟨G,T,hRows,hCellEnds,hControls,hCount⟩ :=
    exists_registeredTrialRounding x d (V := V) A hFloor b L (trialOrderedEinsteinTerms c)
      hJ hb hbj hL S onset (trialOrderedExteriorTaper W)
      (trialOrderedExteriorTaper_measurable W) (div_pos (planck_pos c) (by norm_num)).le
      (EinsteinStages.small c)
  have hRowSym := FittedOrderedSymmetry.trialOrderedGramRows_physical x d A b L
    (trialOrderedEinsteinTerms c) hJ hb hbj hL S onset
    (fun j => trialOrderedEinsteinTerms_stageInputs x F j (hJ.trans j.property)
      ha (hb j j.property) (hbj j j.property) (L j) (hL j j.property))
    (trialOrderedExteriorTaper W) (trialOrderedExteriorTaper_measurable W)
  have hAny (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
      ∃ R : Fit d V, R.region = A ∧ R.flat = T.joint ∧ PhysicalFittedMatch R α ∧
        FittedCountBound R := by
    obtain ⟨R,hA,hE,hMatch⟩ := exists_roundedPhysicalFit d V A G T.rows T.joint h4 h16 hSoft
      A.stage_min hSlow T.spatial T.reducesActive T.outside hRows hCellEnds hControls
      (hCount hSoft count) (fun i => (hRowSym i).2.1) (fun i => (hRowSym i).2.2)
      (fun i => (hRowSym i).1) hα
    refine ⟨R,hA,hE,hMatch,?_⟩
    exact fittedUnitary_finiteCount R T.rows hControls.upper (by rw [hE,hA]; exact hRows)
      hMatch.count hMatch.transport hMatch.energy
  obtain ⟨α₀,hα₀,R₀,hA₀,hE₀,hMatch₀,hBound₀,hField⟩ :=
    exists_fieldComparisonFit d C (trialPhysicalLogCutoff c) hRes A T.joint hControls.cells hAny
  refine ⟨onset,G,T,α₀,hα₀,fun α hα => ?_⟩
  have hFit : ∃ R : Fit d V, R.region = A ∧ R.flat = T.joint ∧ PhysicalFittedMatch R α ∧
      FittedCountBound R ∧ (α = α₀ → FittedFieldAction R) := by
    by_cases he : α = α₀
    · subst α
      exact ⟨R₀,hA₀,hE₀,hMatch₀,hBound₀,fun _ => hField⟩
    obtain ⟨R,hA,hE,hm,hc⟩ := hAny α hα
    exact ⟨R,hA,hE,hm,hc,fun eq => (he eq).elim⟩
  obtain ⟨R,hA,hE,hm,hc,hf⟩ := hFit
  refine ⟨R,hA,hE,hm,hc,hf,fun d' hd => ?_⟩
  obtain ⟨Y,hF,hC,hflat,rest⟩ := cone_fit_delay R hm hc hf d' hd
  rw [hA] at hF hC
  exact ⟨Y,hF,hC,hflat.trans hE,rest⟩

end QG.Scalar.Integration.RegisteredContinuation
