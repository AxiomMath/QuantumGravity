import QG.Scalar.Measurements.Stations.Variation.StationVaryCurrent
import QG.Scalar.Measurements.Stations.Waves.StationWaveComparison

/-! Comparison of the cut energy for two currents with a nonnegative weight. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

theorem stationVary_cut {B : ℝ} (hB : 1 ≤ B) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A > (0:ℝ), ∀ {R k : ℝ}, 0 < R → 0 ≤ k → ∀ {u v U V : ℝ × ℝ → ℝ},
      StationWaveControl R 0 B 0 u v → StationWaveControl R 0 B 0 U V →
      ∀ (m : ModeIndex) (X Z : ℝ × ℝ → ℝ) (f g : Profile),
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
        ContDiffAt ℝ 2 X p ∧ ContDiffAt ℝ 2 Z p) →
      (∀ s ∈ Icc 0 R, (ContDiffAt ℝ 1 X (s,0) ∧ X (s,0) = 0) ∧
        (ContDiffAt ℝ 1 Z (s,0) ∧ Z (s,0) = 0)) →
      (∀ x ∈ Ioc 0 R, X (R-x,x) = f m x ∧ Z (R-x,x) = g m x) →
      (ContDiff ℝ ∞ (f m) ∧ HasCompactSupport (f m) ∧ tsupport (f m) ⊆ Ici B⁻¹) →
      (ContDiff ℝ ∞ (g m) ∧ HasCompactSupport (g m) ∧ tsupport (g m) ⊆ Ici B⁻¹) →
      (let E := fun q => stationWaveDensity (stationWaveMass id u m) X q +
         k * stationWaveDensity (stationWaveMass id U m) Z q
       let F := fun q => stationWaveFlux X q + k * stationWaveFlux Z q
       ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
         -(C*E p) ≤ angularSliceDeriv E p + radialSliceDeriv F p) →
      IntegrableOn (fun x => stationWaveDensity (stationWaveMass id u m) X (0,x)) (Ioc 0 R) ∧
      0 ≤ stationWaveCut R 0 u m X 0 ∧
      stationWaveCut R 0 u m X 0 ≤ A * (stationCellTraceEnergy f m + k*stationCellTraceEnergy g m) := by
  obtain ⟨L,hL,hCurrent⟩ := stationVary_current hB
  refine ⟨Real.exp (C*B) * L, mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hL), ?_⟩
  intro R k hR hk u v U V hBoxX hBoxZ m X Z f g hRegular hAxis hTrace hf hg hDiv
  let S := seedMasterGraphTriangle 1 R
  let EX := stationWaveDensity (stationWaveMass id u m) X
  let EZ := stationWaveDensity (stationWaveMass id U m) Z
  let FX := stationWaveFlux X
  let FZ := stationWaveFlux Z
  let E (p : ℝ × ℝ) := EX p + k * EZ p
  let F (p : ℝ × ℝ) := FX p + k * FZ p
  obtain ⟨⟨EX₀,FX₀,hEX₀,hFX₀,hXZero,hXMatch⟩,hXReg,hXGraph,hXCut,hXFace,hXBound⟩ :=
    hCurrent hR hBoxX m X f (fun p ht htx hr => (hRegular p ht htx hr).1)
      (fun s hs => (hAxis s hs).1) (fun x hx => (hTrace x hx).1) hf.1 hf.2.1 hf.2.2
  obtain ⟨⟨EZ₀,FZ₀,hEZ₀,hFZ₀,hZZero,hZMatch⟩,hZReg,hZGraph,hZCut,hZFace,hZBound⟩ :=
    hCurrent hR hBoxZ m Z g (fun p ht htx hr => (hRegular p ht htx hr).2)
      (fun s hs => (hAxis s hs).2) (fun x hx => (hTrace x hx).2) hg.1 hg.2.1 hg.2.2
  have hGraphSum (x : ℝ) : E (R-x,x) + F (R-x,x) =
      (EX (R-x,x) + FX (R-x,x)) + k * (EZ (R-x,x) + FZ (R-x,x)) := by
    dsimp only [E,F]
    ring
  have hGraph (x : ℝ) (hx : x ∈ Ioc 0 R) : 0 ≤ E (R-x,x) + F (R-x,x) := by
    rw [hGraphSum]
    exact add_nonneg (hXGraph x hx) (mul_nonneg hk (hZGraph x hx))
  have hCompare := stationWaveComparison hR hC E F
    (fun p => EX₀ p + k * EZ₀ p) (fun p => FX₀ p + k * FZ₀ p)
    (hEX₀.add (continuousOn_const.mul hEZ₀)) (hFX₀.add (continuousOn_const.mul hFZ₀))
    (fun s hs => by simp only [hXZero s hs,hZZero s hs,mul_zero,add_zero])
    (fun p hp hr => by
      obtain ⟨heX,hfX⟩ := hXMatch p hp hr
      obtain ⟨heZ,hfZ⟩ := hZMatch p hp hr
      exact ⟨by rw [heX,heZ], by rw [hfX,hfZ]⟩)
    (fun p hp hr => by
      obtain ⟨heX,hfX,_⟩ := hXReg p hp hr
      obtain ⟨heZ,hfZ,_⟩ := hZReg p hp hr
      exact ⟨heX.add (contDiffAt_const.mul heZ),hfX.add (contDiffAt_const.mul hfZ)⟩)
    hGraph (fun p hp hr => hDiv p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hr)
  have hNonnegCut (P : ℝ × ℝ → ℝ) (hP : ∀ p ∈ S, 0 < p.2 → 0 ≤ P p) :
      0 ≤ ∫ x in (0:ℝ)..R, P (0,x) := by
    rw [intervalIntegral.integral_of_le hR.le]
    refine setIntegral_nonneg measurableSet_Ioc (fun x hx => hP (0,x) ?_ hx.1)
    exact ⟨⟨hx.1.le,hx.2⟩,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hx.2)⟩
  have hCutLe : (∫ x in (0:ℝ)..R, EX (0,x)) ≤ ∫ x in (0:ℝ)..R, E (0,x) := by
    dsimp only [E]
    rw [intervalIntegral.integral_add hXCut (hZCut.const_mul k), intervalIntegral.integral_const_mul]
    exact le_add_of_nonneg_right (mul_nonneg hk (hNonnegCut EZ fun p hp hr => (hZReg p hp hr).2.2))
  have hFaceNonneg : 0 ≤ ∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x) := by
    rw [intervalIntegral.integral_of_le hR.le]
    exact setIntegral_nonneg measurableSet_Ioc hGraph
  have hFaceBound : (∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x)) ≤
      L * (stationCellTraceEnergy f m + k * stationCellTraceEnergy g m) := by
    simp_rw [hGraphSum]
    rw [intervalIntegral.integral_add hXFace (hZFace.const_mul k), intervalIntegral.integral_const_mul]
    calc
      _ ≤ L * stationCellTraceEnergy f m + k * (L * stationCellTraceEnergy g m) :=
        add_le_add hXBound (mul_le_mul_of_nonneg_left hZBound hk)
      _ = _ := by ring
  have hRadius : R ≤ B := (hBoxX.bounds (0,R) le_rfl (by simp) hR.le).1
  have hExp : Real.exp (C*R) ≤ Real.exp (C*B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRadius hC)
  simp only [stationWaveCut, stationWaveTime_zero, sub_zero]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hXCut,
    hNonnegCut EX (fun p hp hr => (hXReg p hp hr).2.2), ?_⟩
  calc
    _ ≤ Real.exp (C*R) * (∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x)) := hCutLe.trans hCompare
    _ ≤ Real.exp (C*B) * (∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x)) :=
      mul_le_mul_of_nonneg_right hExp hFaceNonneg
    _ ≤ Real.exp (C*B) * (L * (stationCellTraceEnergy f m + k * stationCellTraceEnergy g m)) :=
      mul_le_mul_of_nonneg_left hFaceBound (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc]

end QG.Scalar.Measurements.Stations
