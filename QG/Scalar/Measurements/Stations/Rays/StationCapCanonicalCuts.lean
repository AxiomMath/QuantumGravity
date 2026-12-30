import QG.Scalar.Measurements.Stations.Rays.StationCapEnergy
import QG.Scalar.Measurements.Stations.Ward.StationWardPairing
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonical
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonicalPoint

/-! Canonical cut data for the ordinary modes and coupled polar pairs. -/

noncomputable section

open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G : Profile}

open private angularSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private capEnergy_sum from QG.Scalar.Measurements.Stations.Rays.StationCapEnergy

def StationCapField.polarMomentum (T : StationCapField C G) (m : StationPolarIndex) (x : ℝ) : Duo :=
  facePolarMomentum (stationPolarConnection C.P (D.bondi θ b) m.eigen (0,x))
    (T.polar m (0,x)) (fderiv ℝ (T.polar m) (0,x) (1,0))

def StationCapField.canonicalEnergy (T : StationCapField C G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  (∑ j ∈ S, stationCapData b (order true j) (fun x => T.scalar j (0,x))
    (fun x => stationWaveTime (T.scalar j) 1 (0,x))) +
    ∑ m ∈ P, ∑ i, stationCapData b m.1.val (fun x => T.polar m (0,x) i)
      (fun x => T.polarMomentum m x i)

theorem stationCapCanonicalCuts {N M b : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hb : 0 < b) (hbN : b ≤ N) :
    ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
      (C : StationRankCone D B θ u v H),
      C.Bounds M → StationWaveControl b 0 N 0 u v →
      (∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, N⁻¹ ≤ deriv C.X s ∧ deriv C.X s ≤ N) →
      ∀ {G : Profile} (T : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
      let I := T.cutEnergy S P
      let J := T.canonicalEnergy S P
      0 ≤ J ∧ I ≤ K*J ∧ J ≤ K*I := by
  have hM := hN.trans hNM
  obtain ⟨K, hK, hCanonical⟩ := stationCapCanonical hN hM
  obtain ⟨_, _, hLow⟩ := stationCapScalarEstimate hN hNM hb hbN
  obtain ⟨_, _, hHigh⟩ := stationCapPolarEstimate hN hNM hb hbN
  refine ⟨K, hK, ?_⟩
  intro c x e χ hχ a τ p θ D B u v H C hBounds hControl hRate G T S P hOrd I J
  let eS (j : ModeIndex) := ∫ r in (0:ℝ)..b,
    stationWaveDensity (stationCapMass u (order true j)) (T.scalar j) (0,r)
  let fS (j : ModeIndex) := stationCapData b (order true j) (fun r => T.scalar j (0,r))
    (fun r => stationWaveTime (T.scalar j) 1 (0,r))
  let eP (m : StationPolarIndex) := ∑ i, ∫ r in (0:ℝ)..b,
    stationWaveDensity (stationCapMass u m.1.val) (fun q => T.polar m q i) (0,r)
  let fP (m : StationPolarIndex) := ∑ i, stationCapData b m.1.val
    (fun r => T.polar m (0,r) i) (fun r => T.polarMomentum m r i)
  have hCut (r : ℝ) (hr : r ∈ Ioc 0 b) : 0+r ≤ b := by
    simpa only [zero_add] using hr.2
  have hScalar (j : ModeIndex) (hj : j ∈ S) :
      0 ≤ eS j ∧ 0 ≤ fS j ∧ eS j ≤ K*fS j ∧ fS j ≤ K*eS j := by
    obtain ⟨hField, hTrace⟩ := T.ordinary j (hOrd j hj)
    obtain ⟨hInt, hPos, _⟩ := hLow C hBounds hControl hRate j (hOrd j hj) (T.scalar j) (G j)
      hField hTrace
    have hn : 1 ≤ order true j := by
      simp only [order, true_and]
      split_ifs <;> omega
    have hReg (r : ℝ) (hr : r ∈ Ioc 0 b) : ContDiffAt ℝ 1 (T.scalar j) (0,r) :=
      (hField.regular (0,r) le_rfl (hCut r hr) hr.1).of_le (by norm_num)
    let Y : QuotientPoint → Unit → ℝ := fun q _ => T.scalar j q
    have hY (r : ℝ) (hr : r ∈ Ioc 0 b) : ContDiffAt ℝ 1 Y (0,r) :=
      contDiffAt_pi.mpr fun _ => hReg r hr
    obtain ⟨_, hJP, hIJ, hJI⟩ := hCanonical hb hn hControl (fun _ => (0 : Matrix Unit Unit ℝ)) Y
      (fun r hr => ⟨continuousAt_const, by simpa only [norm_zero] using zero_le_one.trans hM, hY r hr⟩)
      (fun _ => hInt)
    have hRead (r : ℝ) (hr : r ∈ Ioc 0 b) :
        facePolarMomentum (0 : Matrix Unit Unit ℝ) (Y (0,r)) (fderiv ℝ Y (0,r) (1,0)) () =
          stationWaveTime (T.scalar j) 1 (0,r) := by
      have hComponent : fderiv ℝ (T.scalar j) (0,r) (1,0) = (fderiv ℝ Y (0,r) (1,0)) () := by
        rw [show fderiv ℝ (T.scalar j) (0,r) = (ContinuousLinearMap.proj ()).comp (fderiv ℝ Y (0,r))
          from fderiv_apply (hY r hr).differentiableAt_one ()]
        rfl
      simp only [facePolarMomentum, Matrix.zero_mulVec, sub_zero, stationWaveTime, iteratedDeriv_one]
      exact hComponent.symm.trans (angularSliceDeriv_eq (hReg r hr).differentiableAt_one).symm
    have hData : stationCapData b (order true j) (fun r => Y (0,r) ())
        (fun r => facePolarMomentum (0 : Matrix Unit Unit ℝ) (Y (0,r)) (fderiv ℝ Y (0,r) (1,0)) ()) =
        fS j := by
      unfold fS stationCapData
      apply intervalIntegral.integral_congr_Ioo_of_le hb.le
      intro r hr
      dsimp only
      rw [hRead r (Ioo_subset_Ioc_self hr)]
    refine ⟨hPos, ?_⟩
    simpa only [Fintype.sum_unique, hData] using And.intro hJP (And.intro hIJ hJI)
  have hPolar (m : StationPolarIndex) :
      0 ≤ eP m ∧ 0 ≤ fP m ∧ eP m ≤ K*fP m ∧ fP m ≤ K*eP m := by
    obtain ⟨hField, hTrace⟩ := T.coupled m
    obtain ⟨hInt, hPos, _⟩ := hHigh C hBounds hControl hRate m (T.polar m) _ hField hTrace
    let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
    have hn : 1 ≤ m.1.val := (by decide : 1 ≤ (2:ℕ)).trans m.1.property
    have ha : (2:ℝ) < m.eigen := (by norm_num : (2:ℝ) < 6).trans_le m.six
    have ha₁ : 1 ≤ m.eigen := (by norm_num : (1:ℝ) ≤ 6).trans m.six
    have hReg (r : ℝ) (hr : r ∈ Ioc 0 b) : ContinuousAt A (0,r) ∧ ‖A (0,r)‖ ≤ M ∧
        ContDiffAt ℝ 1 (T.polar m) (0,r) := by
      exact ⟨(C.chart.polarConnectionRegular hχ C.hz ha le_rfl (hCut r hr) hr.1).continuousAt,
        ((hBounds.high (0,r) le_rfl (hCut r hr) hr.1 m.eigen m.six).1).trans
          (div_le_self (zero_le_one.trans hM) ha₁),
        ((hField.wave (0,r) le_rfl (hCut r hr) hr.1).1).of_le (by norm_num)⟩
    obtain ⟨_, hJP, hIJ, hJI⟩ := hCanonical hb hn hControl A (T.polar m) hReg hInt
    exact ⟨hPos, hJP, hIJ, hJI⟩
  have hSums := capEnergy_sum S eS fS (le_rfl : K ≤ K) hScalar
  have hPairs := capEnergy_sum P eP fP (le_rfl : K ≤ K) (fun m _ => hPolar m)
  refine ⟨add_nonneg hSums.2.1 hPairs.2.1, ?_, ?_⟩
  · unfold J StationCapField.canonicalEnergy
    rw [mul_add]
    exact add_le_add hSums.2.2.1 hPairs.2.2.1
  · unfold I StationCapField.cutEnergy
    rw [mul_add]
    exact add_le_add hSums.2.2.2 hPairs.2.2.2

end QG.Scalar.Measurements.Stations
