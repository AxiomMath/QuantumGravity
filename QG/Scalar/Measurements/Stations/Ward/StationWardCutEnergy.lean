import QG.Scalar.Measurements.Stations.Ward.StationWardList

/-! Uniform comparison of wave energy and the canonical Cauchy norm on a smaller cut. -/

noncomputable section

open Metric MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private capEnergy_sum from QG.Scalar.Measurements.Stations.Rays.StationCapEnergy
open private cut_time_one from QG.Scalar.Measurements.Stations.Rays.StationCutRegularity

theorem stationWardCutEnergy {N M : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a b τ : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B}
      (R : StationRankBox D B), θ ∈ closedBall p B.r →
    ∀ (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
    C.Bounds M → StationWaveControl b 0 N 0 (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) →
    ∀ {G : Profile} (Y : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex),
    (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
    ∀ r ∈ Ioc 0 b, Y.wardInitial S P r ≤ K * ‖Y.wardCut S P r‖^2 ∧
      ‖Y.wardCut S P r‖^2 ≤ K * Y.wardInitial S P r := by
  have hM := hN.trans hNM
  obtain ⟨L, hL, hCanonical⟩ := stationCapCanonical hN hM
  obtain ⟨_, _, hModes⟩ := stationWardModes hN hNM
  have hL₀ := zero_le_one.trans hL
  refine ⟨5 * L, one_le_mul_of_one_le_of_one_le (by norm_num) hL, ?_⟩
  intro c x e χ hχ a b τ p θ D B H R hθ C hBounds hControl G Y S P hOrd r hr
  obtain ⟨hScalars, hPolars⟩ := hModes C hBounds hControl Y
  have hSub : Icc (0:ℝ) r ⊆ Icc 0 b := Icc_subset_Icc_right hr.2
  have hRegular {f g : ℝ → ℝ} (h : StationCutRegular b f g) : StationCutRegular r f g :=
    ⟨fun x hx => h.1 x (hSub hx), h.2.1, h.2.2.mono hSub⟩
  have hControl' : StationWaveControl r 0 N 0 (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) :=
    ⟨fun q ht hq hx => hControl.regular q ht (hq.trans hr.2) hx,
      fun q ht hq hx => hControl.bounds q ht (hq.trans hr.2) hx⟩
  have hCut (z : ℝ) (hz : z ∈ Ioc 0 r) : 0+z ≤ b := by
    simpa only [zero_add] using hz.2.trans hr.2
  let eS (j : ModeIndex) :=
    stationWardInitial (stationCapMass (fun q => R.u (θ,q)) (order true j))
      (fun _ : Unit => Y.scalar j) r
  let eP (m : StationPolarIndex) :=
    stationWardInitial (stationCapMass (fun q => R.u (θ,q)) m.1.val)
      (fun i q => Y.polar m q i) r
  let fS (j : ModeIndex) := stationCapData r (order true j) (fun z => Y.scalar j (0,z))
    (fun z => stationWaveTime (Y.scalar j) 1 (0,z))
  let fP (m : StationPolarIndex) (i : Fin 2) := stationCapData r m.1.val
    (fun z => Y.polar m (0,z) i) (fun z => Y.polarMomentum m z i)
  let J := (∑ j ∈ S, fS j) + ∑ m ∈ P, ∑ i, fP m i
  have hScalar (j : ModeIndex) (hj : j ∈ S) :
      0 ≤ eS j ∧ 0 ≤ fS j ∧ eS j ≤ L*fS j ∧ fS j ≤ L*eS j := by
    have hField := (Y.ordinary j (hOrd j hj)).1
    have hInit := (hScalars j (hOrd j hj)).initial hr.1 hr.2
    have hn : 1 ≤ order true j := by
      simp only [order, true_and]
      split_ifs <;> omega
    have hReg (z : ℝ) (hz : z ∈ Ioc 0 r) : ContDiffAt ℝ 1 (Y.scalar j) (0,z) :=
      (hField.regular (0,z) le_rfl (hCut z hz) hz.1).of_le (by norm_num)
    let U : QuotientPoint → Unit → ℝ := fun q _ => Y.scalar j q
    have hU (z : ℝ) (hz : z ∈ Ioc 0 r) : ContDiffAt ℝ 1 U (0,z) :=
      contDiffAt_pi.mpr fun _ => hReg z hz
    obtain ⟨_, hPos, hIJ, hJI⟩ :=
      hCanonical hr.1 hn hControl' (fun _ => (0 : Matrix Unit Unit ℝ)) U
        (fun z hz => ⟨continuousAt_const,
          by simpa only [norm_zero] using zero_le_one.trans hM, hU z hz⟩) hInit.1
    have hRead (z : ℝ) (hz : z ∈ Ioc 0 r) :
        facePolarMomentum (0 : Matrix Unit Unit ℝ) (U (0,z)) (fderiv ℝ U (0,z) (1,0)) () =
          stationWaveTime (Y.scalar j) 1 (0,z) := by
      have hComponent : fderiv ℝ (Y.scalar j) (0,z) (1,0) =
          (fderiv ℝ U (0,z) (1,0)) () := by
        rw [show fderiv ℝ (Y.scalar j) (0,z) = (ContinuousLinearMap.proj ()).comp (fderiv ℝ U (0,z))
          from fderiv_apply (hU z hz).differentiableAt_one ()]
        rfl
      simpa only [facePolarMomentum, Matrix.zero_mulVec, sub_zero] using
        hComponent.symm.trans (cut_time_one (hReg z hz).differentiableAt_one).symm
    have hData : stationCapData r (order true j) (fun z => U (0,z) ())
        (fun z => facePolarMomentum (0 : Matrix Unit Unit ℝ) (U (0,z))
          (fderiv ℝ U (0,z) (1,0)) ()) = fS j := by
      unfold fS stationCapData
      apply intervalIntegral.integral_congr_Ioo_of_le hr.1.le
      intro z hz
      dsimp only
      rw [hRead z (Ioo_subset_Ioc_self hz)]
    refine ⟨hInit.2, ?_⟩
    simpa only [eS, stationWardInitial, Fintype.sum_unique, hData] using
      And.intro hPos (And.intro hIJ hJI)
  have hPolar (m : StationPolarIndex) :
      0 ≤ eP m ∧ 0 ≤ ∑ i, fP m i ∧ eP m ≤ L * (∑ i, fP m i) ∧
        (∑ i, fP m i) ≤ L * eP m := by
    have hField := (Y.coupled m).1
    have hInit := (hPolars m).initial hr.1 hr.2
    let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
    have hn : 1 ≤ m.1.val := (by decide : 1 ≤ (2:ℕ)).trans m.1.property
    have ha : (2:ℝ) < m.eigen := (by norm_num : (2:ℝ) < 6).trans_le m.six
    have ha₁ : 1 ≤ m.eigen := (by norm_num : (1:ℝ) ≤ 6).trans m.six
    have hReg (z : ℝ) (hz : z ∈ Ioc 0 r) :
        ContinuousAt A (0,z) ∧ ‖A (0,z)‖ ≤ M ∧ ContDiffAt ℝ 1 (Y.polar m) (0,z) :=
      ⟨(C.chart.polarConnectionRegular hχ C.hz ha le_rfl (hCut z hz) hz.1).continuousAt,
        ((hBounds.high (0,z) le_rfl (hCut z hz) hz.1 m.eigen m.six).1).trans
          (div_le_self (zero_le_one.trans hM) ha₁),
        ((hField.wave (0,z) le_rfl (hCut z hz) hz.1).1).of_le (by norm_num)⟩
    obtain ⟨_, hPos, hIJ, hJI⟩ := hCanonical hr.1 hn hControl' A (Y.polar m) hReg hInit.1
    exact ⟨hInit.2, hPos, hIJ, hJI⟩
  have hSums := capEnergy_sum S eS fS (le_rfl : L ≤ L) hScalar
  have hPairs := capEnergy_sum P eP (fun m => ∑ i, fP m i) (le_rfl : L ≤ L) (fun m _ => hPolar m)
  have hEnergy : Y.wardInitial S P r ≤ L * J ∧ J ≤ L * Y.wardInitial S P r := by
    unfold StationCapField.wardInitial J
    rw [mul_add, mul_add]
    exact ⟨add_le_add hSums.2.2.1 hPairs.2.2.1, add_le_add hSums.2.2.2 hPairs.2.2.2⟩
  have hNorm : J ≤ ‖Y.wardCut S P r‖^2 ∧ ‖Y.wardCut S P r‖^2 ≤ 5 * J := by
    unfold StationCapField.wardCut J
    refine stationCutJoin_bound S P _ _ fS fP ?_ ?_
    · intro j hj
      exact stationCutMode_bound hr.1 (order true j)
        (hRegular ((Y.ordinary j (hOrd j hj)).1.equator C.P.radius_pos))
    · intro m _ i
      exact stationCutMode_bound hr.1 m.1.val (hRegular (R.polarEquator hθ C Y m i))
  refine ⟨hEnergy.1.trans ((mul_le_mul_of_nonneg_left hNorm.1 hL₀).trans ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · exact hNorm.2.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hEnergy.2 (by norm_num : (0:ℝ) ≤ 5))

end QG.Scalar.Measurements.Stations
