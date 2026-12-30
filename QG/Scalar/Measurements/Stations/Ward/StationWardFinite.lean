import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma
import QG.Scalar.Fields.Flight.Optics.FlightAffineSum

/-! The smooth Ward pairing extends to tests of finite affine energy on a fixed list. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (flight_affine_sum)
open private modeEnergy smoothList_finite from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false

private theorem stationWardFinite_approx {d : ℝ} (hd : 0 < d) {G : Profile}
    (hG : energyDomain true d G) (s : Finset ModeIndex) (hs : Function.support G ⊆ ↑s) :
    ∃ (F : ℕ → Profile) (hF : ∀ n, smoothList (F n) (Ioo 0 d)),
      (∀ n, Function.support (F n) ⊆ ↑s) ∧
      Tendsto (fun n => faceEnergy (faceEnergyDomain_smooth (positive := true) hd (hF n)))
        atTop (𝓝 (faceEnergy hG)) := by
  classical
  have hApprox (n : ℕ) := faceEnergy_core hd hG.1.1 hG.2.1 hG.2.2
    (ε := (1/((n:ℝ)+1))^2) (by positivity)
  choose W _ hW hErr using hApprox
  let F (n : ℕ) : Profile := fun j => if j ∈ s then W n j else 0
  have hZero (n : ℕ) (j : ModeIndex) (hj : j ∉ s) : F n j = 0 := ite_eq_right hj
  have hSmooth (n : ℕ) : smoothList (F n) (Ioo 0 d) := by
    obtain ⟨K, _, hK, hSupp⟩ := (hW n).1
    apply smoothList_finite s (hZero n)
    · intro j
      by_cases hj : j ∈ s
      · simpa only [F, ite_eq_left hj] using contDiff_infty.mpr ((hW n).2.1 j)
      · rw [hZero n j hj]
        exact contDiff_const
    · intro j
      by_cases hj : j ∈ s
      · simpa only [F, ite_eq_left hj] using (hSupp j).trans hK
      · simp [hZero n j hj]
  have hMono (n : ℕ) : energyForm true d (G-F n) ≤ energyForm true d (G-W n) := by
    change (∑' j, modeEnergy true d (G-F n) j) ≤ ∑' j, modeEnergy true d (G-W n) j
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases hj : j ∈ s
    · simp only [modeEnergy, Pi.sub_apply, F, ite_eq_left hj, le_refl]
    · have hGzero : G j = 0 := Function.notMem_support.mp fun h => hj (hs h)
      simp [modeEnergy, Pi.sub_apply, hGzero, hZero n j hj]
  refine ⟨F, hSmooth, fun n j hj => by_contra fun h => hj (hZero n j h), ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_comm, faceEnergy_dist_sq hd]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hMono n).trans (hErr n).le)

theorem stationWardFinite {d : ℝ} (hd : 0 < d) (T : FaceAffineL2 d) (Y : Profile)
    (hY : ∀ j, ∃ g : ℝ → ℝ, (∀ t ∈ Icc 0 d, ContDiffAt ℝ 1 g t) ∧ EqOn g (Y j) (Ioo 0 d))
    (test : ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 d)),
      Function.support G ⊆ ↑s →
      (∑ j ∈ s, ∫ t in (0:ℝ)..d, G j t * deriv (Y j) t) =
        ⟪facePosition hd (faceEnergyDomain_smooth (positive := true) hd hG),T⟫_ℝ)
    {G : Profile} (hG : energyDomain true d G) (s : Finset ModeIndex)
    (hs : Function.support G ⊆ ↑s) :
    (∑ j ∈ s, ∫ t in (0:ℝ)..d, G j t * deriv (Y j) t) =
      ⟪facePosition hd hG,T⟫_ℝ := by
  classical
  choose y hy hEq using hY
  let Z : Profile := fun j => if j ∈ s then deriv (y j) else 0
  have hZ (j : ModeIndex) : ContinuousOn (Z j) (Icc 0 d) := by
    by_cases hj : j ∈ s
    · rw [show Z j = deriv (y j) from ite_eq_left hj]
      intro t ht
      exact ((hy j t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    · rw [show Z j = 0 from ite_eq_right hj]
      exact continuousOn_const
  choose B hB using fun j => isCompact_Icc.exists_bound_of_continuousOn (hZ j)
  let weight (j : ModeIndex) := ((j.degree:ℝ)+1)^9
  let C := ∑ j ∈ s, |B j| * weight j
  have hBound (j : ModeIndex) (t : ℝ) (ht : t ∈ Icc 0 d) : |Z j t| ≤ C / weight j := by
    apply (le_div_iff₀ (by dsimp only [weight]; positivity)).mpr
    by_cases hj : j ∈ s
    · have hAbs : |Z j t| ≤ B j := by simpa only [Real.norm_eq_abs] using hB j t ht
      exact (mul_le_mul_of_nonneg_right (hAbs.trans (le_abs_self (B j))) (by positivity)).trans
        (Finset.single_le_sum (f := fun i => |B i| * weight i) (fun i _ => by positivity) hj)
    · simp only [Z, ite_eq_right hj, Pi.zero_apply, abs_zero, zero_mul]
      exact Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨V, hSum⟩ := flight_affine_sum hd hZ hBound
  have hFinite {F : Profile} (hF : energyDomain true d F) :
      (∑ j ∈ s, ∫ t in (0:ℝ)..d, F j t * deriv (Y j) t) = ⟪facePosition hd hF,V⟫_ℝ := by
    rw [← (hSum hF).tsum_eq, tsum_eq_sum (s := s)]
    · apply Finset.sum_congr rfl
      intro j hj
      apply intervalIntegral.integral_congr_Ioo_of_le hd.le
      intro t ht
      have hDeriv := ((hEq j).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq
      simp only [Z, ite_eq_left hj, hDeriv]
    · intro j hj
      simp [Z, hj]
  obtain ⟨F, hSmooth, hSupp, hEnergy⟩ := stationWardFinite_approx hd hG s hs
  let hDom (n : ℕ) : energyDomain true d (F n) := faceEnergyDomain_smooth hd (hSmooth n)
  have hPosition := facePosition_tendsto hd hG hDom hEnergy
  have hV : Tendsto (fun n => ⟪facePosition hd (hDom n),V⟫_ℝ) atTop
      (𝓝 ⟪facePosition hd hG,V⟫_ℝ) := hPosition.inner tendsto_const_nhds
  have hT : Tendsto (fun n => ⟪facePosition hd (hDom n),T⟫_ℝ) atTop
      (𝓝 ⟪facePosition hd hG,T⟫_ℝ) := hPosition.inner tendsto_const_nhds
  refine (hFinite hG).trans (tendsto_nhds_unique hV (hT.congr fun n => ?_))
  exact (test (F n) s (hSmooth n) (hSupp n)).symm.trans (hFinite (hDom n))

end QG.Scalar.Measurements.Stations
