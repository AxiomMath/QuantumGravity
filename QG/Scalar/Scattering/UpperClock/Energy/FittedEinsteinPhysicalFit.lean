import QG.Scalar.Scattering.UpperClock.Calibration.FittedPhysicalFit
import QG.Scalar.Scattering.UpperClock.Calibration.FittedPhysicalCount
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinStageSymmetry

/-! Select the actual Einstein trial first. The polar threshold and all
fibre choices come after both spectral roundings. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Scattering
open Canonical.CellRegion Canonical.RadialDelay
open Canonical.CellReserve (Blocks)
open Canonical.UpperClock (Fit fittedCell)
open QG.Scalar.Binding (FixedRowHilbertSum)

/-- The installed fit preserves finite occupation on every energy band
with the same eighth-power allowance for its inverse. -/
def FittedCountBound {c : Constants} {x : Realized c} {M : Canonical.RadialDelay.UpperMesh}
    {ϑ : Canonical.LogMass.Cutoff} {d : Design c M} {V : Canonical.CellReserve.Data x M ϑ}
    (F : Fit d V) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) (D : ℝ), 0 ≤ D → ∀ v, finiteCount x n v → boundedEnergy x D v →
    finiteCount x (n + ⌊K * (1 + D)^8⌋₊) (F.map v) ∧
    finiteCount x (n + ⌊K * (1 + D)^8⌋₊) (F.map.symm v)

set_option maxHeartbeats 1800000 in
/-- Retain the actual stage polynomials, paid radii, fine joint resolution
and frozen counts while constructing the matched upper comparison. The two Wick copies and the
weighted Gram terms carry the symmetries of the chosen Einstein forms. -/
theorem exists_trialEinsteinPhysicalFit {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ → a ≤ 4 →
      ∀ (b L : ℕ → ℝ) (J : ℕ) (hJ : 3 ≤ J)
        (hb : ∀ j ≥ J, 0 < b j) (_hbmin : ∀ j ≥ J, bmin ≤ b j)
        (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      ∀ {B εM high δ carrierStart : ℝ}, 0 < B → 0 < εM → 0 < high →
        δ ∈ Ioo 0 1 → ∀ (hCarrier : 0 < carrierStart),
      ∀ (fastStart : ℕ) (floor : ℝ) (cost : ℕ → ℝ),
      let ε := c.mass / 4800
      let ϑ := trialPhysicalLogCutoff c
      let terms := trialOrderedEinsteinTerms c
      ∃ (b₀ : ℝ)
        (S : ∀ j : {j : ℕ // J ≤ j},
          TrialOrderedGramStageData x trialProfiles ha C₀ b₀ ε (hJ.trans j.property)
            (hb j j.property) (hbj j j.property) (hL j j.property) (terms j))
        (W : Windows) (m : ℕ) (M : Canonical.RadialDelay.UpperMesh) (C : Blocks M)
        (hStage : ∀ r, 3 ≤ W.stage r) (hRes : 1 ≤ C.Eres)
        (hCa : C.a = a) (hCm : C.trialPower = m),
        let d := physicalDelayDesign c M W
        let A := activeProjectionData x d trialProfiles ha hCarrier m (fun r _ => hStage r)
        let V := physicalReserveData x C ϑ hRes
        let Afit : Data x d.windows V.blocks.a V.blocks.trialPower := hCa.symm ▸ hCm.symm ▸ A
        ∃ hPay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
            (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i,
          let rows := fun i => if m ≤ i then
            trialOrderedGramShell x (trialOrderedExteriorTaper_measurable W i) d A i
              (trialOrderedGramDyadic x d A b L terms hJ hb hbj hL S hPay i)
            else 0
          ∃ (G : TrialShellBounds x.F.energy rows (c.mass*a) (24*ε/c.mass))
            (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four),
            W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧ M.B = B ∧ M.ε = εM ∧
            floor < C.Eres ∧
            16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
            (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r)) ∧
            (∀ r ≥ scale m, ∃ hj : J ≤ W.stage r,
              let j : {j : ℕ // J ≤ j} := ⟨W.stage r, hj⟩
              trialOrderedGramCutWidth c j 1 (S j).saturation (S j).slack (j.val ^ 4) ≤ r ∧ cost j ≤ r) ∧
            IsSelfAdjoint G.operator ∧
            (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
              Tendsto (fun t => ∑' i, rows i (x.F.free t v)) (times out) (𝓝 0)) ∧
            (∀ j, F.row (C.block j) * (fittedCell E M j * A.active) =
              fittedCell E M j * A.active) ∧
            (∀ j (out : Bool) (v : x.H.E),
              Tendsto (fun t => delayFreeConjugate x (fittedCell E M j) t v)
                (times out) (𝓝 (cellProjection x M j v))) ∧
            (∀ j, fittedCell E M j * V.R j = V.R j) ∧
            TrialRoundedControls x d A V G F E ∧
            ∀ α ∈ Ioo (0 : ℝ) 1, ∃ R : Fit d V,
              R.region = Afit ∧ R.flat = E ∧ PhysicalFittedMatch R α ∧ FittedCountBound R := by
  obtain ⟨a₀,ha₀,bmin,hmin,h⟩ := exists_trialEinsteinFittedWitness x C₀
  refine ⟨a₀,ha₀,bmin,hmin,?_⟩
  intro a ha ha₀' ha₄ b L J hJ hb hbmin hbj hL B εM high δ carrierStart
    hB hM hhigh hδ hCarrier fastStart floor cost
  dsimp only
  obtain ⟨b₀,S,W,m,M,C,hStage,hRes,hCa,hCm,hPay,G,F,E,hHigh,hδ',hFast,hMB,hMε,
    hFloor,h16,hSoft,hSlow,hCost,hG,hEnds,hSpatial,hA,hOutside,_,hRows,hCellEnds,
    _,hReserve,hControls,hSmall⟩ :=
    h ha ha₀' ha₄ b L J hJ hb hbmin hbj hL hB hM hhigh hδ hCarrier fastStart floor cost
  subst a
  subst m
  let d := physicalDelayDesign c M W
  let A := activeProjectionData x d trialProfiles ha hCarrier C.trialPower (fun r _ => hStage r)
  let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
  refine ⟨b₀,S,W,C.trialPower,M,C,hStage,hRes,rfl,rfl,hPay,G,F,E,hHigh,hδ',hFast,hMB,hMε,
    hFloor,h16,hSoft,hSlow,hCost,hG,hEnds,hRows,hCellEnds,hReserve,hControls,?_⟩
  intro α hα
  have hSym (j : {j : ℕ // J ≤ j}) :
      FittedOrderedSymmetry.StageInputs x trialProfiles j (hJ.trans j.property) ha
        (hb j j.property) (hbj j j.property) (L j) (hL j j.property)
        (trialOrderedEinsteinTerms c j) :=
    trialOrderedEinsteinTerms_stageInputs x trialProfiles j (hJ.trans j.property) ha
      (hb j j.property) (hbj j j.property) (L j) (hL j j.property)
  have hRowSym := FittedOrderedSymmetry.trialOrderedGramRows_physical x d A b L
    (trialOrderedEinsteinTerms c) hJ hb hbj hL S hPay hSym (trialOrderedExteriorTaper W)
    (trialOrderedExteriorTaper_measurable W)
  obtain ⟨R,hRA,hRE,hMatch⟩ := exists_roundedPhysicalFit d V A G F E ha₄ h16 hSoft
    (fun r _ => hStage r) hSlow hSpatial hA hOutside hRows hCellEnds hControls hSmall
    (fun i => (hRowSym i).2.1) (fun i => (hRowSym i).2.2) (fun i => (hRowSym i).1) hα
  refine ⟨R,hRA,hRE,hMatch,?_⟩
  exact fittedUnitary_finiteCount R F hControls.upper
    (by rw [hRE,hRA]; exact hRows) hMatch.count hMatch.transport hMatch.energy

end QG.Scalar.Scattering
