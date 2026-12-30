import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPrimalOverlap
import QG.Scalar.Geometry.Radial.Evolution.RadialLapseFromFrozenChart
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedStrongStage

/-! Agreement between the actual radial centre and a fixed date's
stationary chart, once the free centre path is continuous in X₆. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private phaseSixAuxiliary_zero from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual
open private baseRates_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction

private theorem stationary_density_coordinate_continuous {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary units y 0 a) :
    Continuous (fun x => (baseDensityValues units y a x).coords) ∧
    Continuous (fun x => (baseDensityRates units y a x).coords) := by
  have h := Energy.regularPoint_of_stationary ha hy
  obtain ⟨hM,hP,hPi,hPhi,hN,hV⟩ := baseRates_continuous h hy
    (fun _ hf => (ha.regular _ hf).1 2)
  exact ⟨(continuous_pi fun i => continuous_pi fun j => (h.metric i j).continuous).prodMk
      (h.n.continuous.prodMk (continuous_pi fun i => (h.v i).continuous)),
    (continuous_pi fun k => continuous_pi fun i => continuous_pi fun j => hM k i j).prodMk
      ((continuous_pi fun i => continuous_pi fun j => hP i j).prodMk
        (hPi.prodMk ((continuous_pi hPhi).prodMk ((continuous_pi hN).prodMk
          (continuous_pi fun i => continuous_pi fun j => hV i j)))))⟩

private theorem frozen_primal_density_eq {y : Amp} {a b : Aux}
    (hU : a.1.1 = b.1.1) (hP : spatialMomentum units y a = spatialMomentum units y b) :
    baseDensityValues units y (freezeAuxiliaryMultipliers a b) = baseDensityValues units y a ∧
    baseDensityRates units y (freezeAuxiliaryMultipliers a b) = baseDensityRates units y a := by
  have hM : (Energy.data y).metric units (Energy.potentials (freezeAuxiliaryMultipliers a b)) =
      (Energy.data y).metric units (Energy.potentials a) := by
    funext x i j
    rw [Energy.metric_data, Energy.metric_data]
    simp [spatialMetric, freezeAuxiliaryMultipliers, hU]
  have hP' : (Energy.data y).momentum units (Energy.potentials (freezeAuxiliaryMultipliers a b)) =
      (Energy.data y).momentum units (Energy.potentials a) := by
    rw [Energy.momentum_data, Energy.momentum_data]
    change spatialMomentum units y b = spatialMomentum units y a
    exact hP.symm
  constructor
  · funext x
    simp only [baseDensityValues, densityValues, hM]
    rfl
  · funext x
    simp only [baseDensityRates, densityRates, hM, hP']
    rfl

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The physical radial constraints identify the original centre in a
single fixed stationary chart near each date of the compact set.
Only free X₆ continuity is assumed. -/
theorem radial_centre_eventually_in_frozen_chart (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (t : ℝ) (ht : t ∈ K)
    (hFree : Tendsto (fun s => xNorm 6 (A.y s - A.y t)) (𝓝 t) (𝓝 0)) :
    ∀ᶠ s in 𝓝 t, A.solve t (A.y s) = A.a s := by
  obtain ⟨r, hr, C, hGraph⟩ := continuation_selected_mixed_compact A hK 0
  obtain ⟨Z, _, _, _, _, hZ⟩ := hGraph ⟨t, ht⟩
  obtain ⟨v, hv, d, hd, hUnique⟩ := continuation_weak_eq_of_frozenPrimal_close_on_compact A hK
  obtain ⟨_, _, _, hInvs⟩ := A.stationary K hK 6
  obtain ⟨e, he, hRadial⟩ := continuationCentre_phaseSix_radial_scalar_slots A t (hInvs t ht).2.2.1
  obtain ⟨Cv, hCv, hValues⟩ := phaseSix_physical_values_difference_le
  obtain ⟨Cr, hCr, hRates⟩ := phaseSix_physical_rates_difference_le
  obtain ⟨_, _, hRep⟩ := continuation_centre_auxiliary_dirichletValue_on_compact A hK
  obtain ⟨U, _, hU⟩ := hRep t ht
  let B : ℝ := (C : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let R := min r (min (e / B) (min (v / ((Cv + 1) * B)) (d / ((Cr + 1) * B))))
  have hR : 0 < R := lt_min hr (lt_min (div_pos he hB)
    (lt_min (div_pos hv (by positivity)) (div_pos hd (by positivity))))
  filter_upwards [hFree.eventually_lt_const hR] with s hs
  let Y := A.y s
  let a := A.solve t Y
  let b := A.a s
  let p := coordinates 6 Y - coordinates 6 (A.y t)
  let z : StrongPhaseSixParameter := (p, Z p)
  let E := xNorm 6 (Y - A.y t)
  have hs' : E < R := hs
  have hY := (A.lift s).2.1
  have hScalar := (A.lift s).1
  have hYt := (A.lift t).2.1
  have hSt := (A.lift t).2.2.2.2.2.1
  obtain ⟨hGraphEq, hStat, hZB⟩ := hZ Y hY (hs'.trans_le (min_le_left _ _))
  have hEq : phaseSixAuxiliary (A.a t) z = a := hGraphEq
  have hp : ‖p‖ ≤ E := by
    rw [show p = coordinates 6 (Y-A.y t) from (coordinates_sub (hY 6) (hYt 6)).symm]
    exact coordinates_norm_le_xNorm (x_sub (hY 6) (hYt 6))
  have he' : 0 ≤ E := xNorm_nonneg _ _
  have hSize : ‖z‖ ≤ B * E := by
    apply max_le (hp.trans ?_) (hZB.trans ?_)
    · dsimp [B]; nlinarith [C.coe_nonneg]
    · dsimp [B]; linarith
  have hBall : z ∈ ball (0 : StrongPhaseSixParameter) e := by
    rw [mem_ball, dist_zero_right]
    exact hSize.trans_lt ((mul_comm E B ▸ (lt_div_iff₀ hB).mp
      (hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
  have hCoord : coordinates 6 (A.y t) + z.1 = coordinates 6 Y := by dsimp [z, p]; abel
  have hFields := (A.lift s).2.2.2.1
  have hPos (T : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) : position Y sc (T x) = position Y sc x := by
    change position (A.y s) sc (T x) = position (A.y s) sc x
    rw [(hFields _).2.1, (hFields x).2.1, T.norm_map]
  have hVel (T : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) : velocity Y sc (T x) = velocity Y sc x := by
    change velocity (A.y s) sc (T x) = velocity (A.y s) sc x
    rw [(hFields _).2.2, (hFields x).2.2]
    dsimp only
    rw [T.norm_map]
  have hSphere := hRadial hBall hY hScalar hCoord hEq hStat hPos hVel
  have hb := (A.lift s).2.2.2.2.2.1
  have hPrimal := radial_stationary_physical_primal_eq hY hScalar hStat hb
    (stationary_radialFourthRoot hStat hScalar (fun x y h => (hSphere x y h).1))
    (fun x => (hFields x).1) (fun x => radialFourthRoot_nonneg a ‖x‖)
    (fun _ => Real.sqrt_nonneg _) hPos hVel
  have hFrozen : baseDensityValues units Y (freezeAuxiliaryMultipliers a b) = baseDensityValues units Y a ∧
      baseDensityRates units Y (freezeAuxiliaryMultipliers a b) = baseDensityRates units Y a :=
    frozen_primal_density_eq hPrimal.1 hPrimal.2
  obtain ⟨hVF, hDF⟩ := hFrozen
  obtain ⟨_, _, hRepB⟩ := continuation_centre_auxiliary_dirichletValue_on_compact A
    (isCompact_singleton (x := s))
  obtain ⟨V, _, hV⟩ := hRepB s (mem_singleton s)
  have hRepA (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 4 ((U + Z p) q) x = auxiliarySlot a q x := by
    rw [← hEq, phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot, Pi.add_apply,
      map_add, BoundedContinuousFunction.add_apply, hU]
    rfl
  have hSmoothA := fun f hf => (hStat.regular f hf).1 2
  have hSmoothB := fun f hf => (hb.regular f hf).1 2
  obtain ⟨hVc, hDc⟩ := stationary_density_coordinate_continuous hY hStat
  obtain ⟨_, hDtc⟩ := stationary_density_coordinate_continuous hYt hSt
  have hVt := continuation_centre_value_spatialJetMemLp A t
  have hDt := (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hVal := hValues hYt hY hYt hVt z 0 hCoord (by simp)
  simp only [hEq, phaseSixAuxiliary_zero, sub_zero] at hVal
  have hRate := hRates (A.y t) Y (A.y t) (A.a t) hYt hY hYt
    (fun f hf => (hSt.regular f hf).1 2) hDt z 0 hCoord (by simp)
  simp only [hEq, phaseSixAuxiliary_zero, sub_zero] at hRate
  obtain ⟨hMem, _, hRateBound⟩ := hRate hDc hDtc
  have hSmall (Q : ℝ) (hQ : 0 ≤ Q) (c : ℝ) (hc : E < c / ((Q + 1) * B)) :
      Q * ‖z‖ < c := by
    have h := (lt_div_iff₀ (by positivity : 0 < (Q+1)*B)).mp hc
    exact ((mul_le_mul_of_nonneg_left hSize hQ).trans (by nlinarith [mul_nonneg hB.le he'])).trans_lt h
  have hSmallV := hSmall Cv hCv v (hs'.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hSmallD := hSmall Cr hCr d (hs'.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine hUnique t ht Y a b hY (Energy.regularPoint_of_stationary hStat hY)
    (Energy.regularPoint_of_stationary hb hY) hSmoothA hSmoothB
    (stationary_compact_weak_zero hStat hY) (stationary_compact_weak_zero hb hY)
    (U + Z p) V hRepA hV ?_ ?_ ?_
  · dsimp only
    rw [hVF, hDF]
    exact ⟨hVc, hVc, hDc, hDc, hMem, hMem⟩
  · dsimp only
    rw [hVF]
    exact fun x => ⟨(hVal x).trans_lt hSmallV, (hVal x).trans_lt hSmallV⟩
  · dsimp only
    rw [hDF]
    exact ⟨hRateBound.trans_lt hSmallD, hRateBound.trans_lt hSmallD⟩

/-- The uniform lapse rate follows from one uniform free X₆ time secant
estimate. The radial constraints give cross-date agreement of the
stationary solves. -/
theorem radial_centre_lapse_rate_bound_of_free_secants
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B)
    (hFree : ∀ t ∈ K, ∀ᶠ s in 𝓝 t, xNorm 6 (A.y s - A.y t) ≤ B * |s-t|) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ K, ∀ x : Space3, |deriv (fun s => (A.a s).2.1 x) t| ≤ L := by
  have hDate (t : ℝ) (ht : t ∈ K) : ∀ᶠ s in 𝓝 t, A.solve t (A.y s) = A.a s ∧
      xNorm 6 (A.y s - A.y t) ≤ B * |s-t| := by
    have hUpper : Tendsto (fun s : ℝ => B * |s-t|) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => B * |s-t|) := by fun_prop
      simpa only [sub_self, abs_zero, mul_zero] using hc.continuousAt (x := t).tendsto
    have hT := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun s => xNorm_nonneg 6 (A.y s - A.y t)) (hFree t ht)
    exact (radial_centre_eventually_in_frozen_chart A hK t ht hT).and (hFree t ht)
  exact radial_centre_lapse_temporal_rate_bound_of_frozen_chart A hK hB hDate

end QG.Scalar.Geometry.Dirichlet
