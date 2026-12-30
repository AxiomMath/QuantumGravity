import QG.Scalar.Measurements.Stations.Ward.StationWardLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardLowLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

/-! The velocity of a single loaded component is controlled by its rectangular energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private stationWardVirialCost_slices stationWardVirialCost_radialIntegral
  from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

set_option autoImplicit false

theorem stationWardVelocity {T b : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : ℝ × ℝ → ℝ} (cut : StationWaveWindow 0 T b ψ) :
    ∃ D > (0:ℝ), ∀ (Y : ℝ × ℝ → ℝ),
    (∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 ≤ q.2 → ContDiffAt ℝ 1 Y q) →
    (∀ t ∈ Icc 0 b, Y (t,0) = 0) →
    ContinuousOn Y (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) →
    ContinuousOn (angularSliceDeriv Y) (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) →
    ∃ U V : ℝ → Lp ℝ 2 (volume : Measure ℝ), Continuous U ∧ Continuous V ∧
      (∀ t, HasDerivAt U (V t) t) ∧ U 0 = 0 ∧ U T = 0 ∧
      (∀ t, ⇑(U t) =ᵐ[volume] fun r => stationWaveLoad ψ Y (t,r)) ∧
      (∫ t in (0:ℝ)..T, ‖V t‖^2) ≤ D * ∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b,
        (Y (t,r))^2 + (angularSliceDeriv Y (t,r))^2 := by
  have hb₀ : 0 < b := ht.trans hb
  have hψ : ContDiff ℝ 1 ψ := cut.smooth.of_le (by simp)
  have hψTime := (stationWardVirialCost_slices (S := tsupport ψ) (fun _ _ => hψ.contDiffAt)).1
  obtain ⟨A, hA⟩ := cut.compact.bddAbove_image hψTime.abs
  let M := max 1 A
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let D := 2 * M^2
  have hD : 0 < D := mul_pos two_pos (pow_pos hM _)
  refine ⟨D, hD, ?_⟩
  intro Y hRegular hAxis hValue hTime
  obtain ⟨U, V, hU, hV, hDeriv, hZero, hEnd, hLoad, hRead, _⟩ :=
    stationWardLoad hb cut (W := Y) (Z := Y) hRegular hAxis (fun _ _ _ _ => rfl)
  refine ⟨U, V, hU, hV, hDeriv, hZero, hEnd, hLoad, ?_⟩
  let E (q : ℝ × ℝ) := (Y q)^2 + (angularSliceDeriv Y q)^2
  have hE : ContinuousOn E (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := (hValue.pow 2).add (hTime.pow 2)
  have hENonneg (q : ℝ × ℝ) : 0 ≤ E q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hInside (q : ℝ × ℝ) (hq : q ∈ tsupport ψ) (hr : 0 < q.2) :
      (angularSliceDeriv (fun p => ψ p * Y p) q)^2 ≤ D * E q := by
    obtain ⟨hStart, _, hCone⟩ := cut.support q hq
    have hY := hRegular q hStart.le hCone.le hr.le
    have hProduct : angularSliceDeriv (fun p => ψ p * Y p) q =
        angularSliceDeriv ψ q * Y q + ψ q * angularSliceDeriv Y q :=
      ((seedUpper_sliceU hψ.contDiffAt.differentiableAt_one).mul
        (seedUpper_sliceU hY.differentiableAt_one)).deriv
    have hCutBound : |ψ q| ≤ M := (cut.bound q).trans (le_max_left _ _)
    have hTimeBound : |angularSliceDeriv ψ q| ≤ M :=
      (hA ⟨q, hq, rfl⟩).trans (le_max_right _ _)
    have hCutSq := pow_le_pow_left₀ (abs_nonneg _) hCutBound 2
    have hTimeSq := pow_le_pow_left₀ (abs_nonneg _) hTimeBound 2
    rw [sq_abs] at hCutSq hTimeSq
    rw [hProduct]
    dsimp only [D, E]
    nlinarith only [mul_le_mul_of_nonneg_right hTimeSq (sq_nonneg (Y q)),
      mul_le_mul_of_nonneg_right hCutSq (sq_nonneg (angularSliceDeriv Y q)),
      sq_nonneg (angularSliceDeriv ψ q * Y q - ψ q * angularSliceDeriv Y q)]
  have hOutside (t r : ℝ) (hq : (t,r) ∉ tsupport ψ) :
      angularSliceDeriv (fun q => ψ q * Y q) (t,r) = 0 := by
    have hOff := notMem_tsupport_iff_eventuallyEq.mp hq
    have hPath : Tendsto (fun s : ℝ => (s,r)) (𝓝 t) (𝓝 (t,r)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hEq : (fun s : ℝ => ψ (s,r) * Y (s,r)) =ᶠ[𝓝 t] (fun _ => 0) :=
      (hOff.comp_tendsto hPath).mono fun s hs => by
        change ψ (s,r) = 0 at hs
        simp only [hs, zero_mul]
    exact hEq.deriv_eq.trans (deriv_const t 0)
  have hAE (t : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ),
      (V t r)^2 ≤ (Ioc (0:ℝ) b).indicator (fun r => D * E (t,r)) r := by
    filter_upwards [hRead t] with r hRep
    have hNonneg : 0 ≤ (Ioc (0:ℝ) b).indicator (fun r => D * E (t,r)) r :=
      indicator_nonneg (fun _ _ => mul_nonneg hD.le (hENonneg _)) _
    by_cases hr : 0 < r
    · by_cases hq : (t,r) ∈ tsupport ψ
      · obtain ⟨hStart, _, hCone⟩ := cut.support (t,r) hq
        have hRadius : r ∈ Ioc (0:ℝ) b := ⟨hr, by linarith only [hStart, hCone]⟩
        rw [hRep, ite_eq_left hr, indicator_of_mem hRadius]
        exact hInside (t,r) hq hr
      · simpa only [hRep, ite_eq_left hr, hOutside t r hq, zero_pow (by decide : 2 ≠ 0)] using hNonneg
    · simpa only [hRep, ite_eq_right hr, zero_pow (by decide : 2 ≠ 0)] using hNonneg
  let radialEnergy (t : ℝ) := ∫ r in (0:ℝ)..b, E (t,r)
  have hRadial (t : ℝ) (htb : t ∈ Icc 0 b) : ‖V t‖^2 ≤ D * radialEnergy t := by
    have hSlice : IntervalIntegrable (fun r => E (t,r)) volume 0 b :=
      (hE.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hr => ⟨htb, hr⟩)).intervalIntegrable_of_Icc hb₀.le
    have hMaj : Integrable ((Ioc (0:ℝ) b).indicator (fun r => D * E (t,r))) volume :=
      (hSlice.const_mul D).1.integrable_indicator measurableSet_Ioc
    calc
      _ = ∫ r : ℝ, (V t r)^2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ ≤ ∫ r : ℝ, (Ioc (0:ℝ) b).indicator (fun r => D * E (t,r)) r :=
        integral_mono_ae (Lp.memLp (V t)).integrable_sq hMaj (hAE t)
      _ = _ := by
        rw [integral_indicator measurableSet_Ioc, integral_const_mul]
        dsimp only [radialEnergy]
        rw [intervalIntegral.integral_of_le hb₀.le]
  have hRadialCont : ContinuousOn radialEnergy (Icc 0 b) :=
    stationWardVirialCost_radialIntegral hb₀.le hE
  have hRadialNonneg (t : ℝ) : 0 ≤ radialEnergy t :=
    intervalIntegral.integral_nonneg hb₀.le (fun r _ => hENonneg (t,r))
  have hSubset : Icc (0:ℝ) T ⊆ Icc 0 b := fun _ h => ⟨h.1, h.2.trans hb.le⟩
  have hExtend : (∫ t in (0:ℝ)..T, radialEnergy t) ≤ ∫ t in (0:ℝ)..b, radialEnergy t :=
    intervalIntegral.integral_mono_interval le_rfl ht.le hb.le
      (ae_restrict_of_ae (ae_of_all _ hRadialNonneg)) (hRadialCont.intervalIntegrable_of_Icc hb₀.le)
  calc
    _ ≤ ∫ t in (0:ℝ)..T, D * radialEnergy t := intervalIntegral.integral_mono_on ht.le
      ((hV.norm.pow 2).intervalIntegrable 0 T)
      (((hRadialCont.mono hSubset).const_mul D).intervalIntegrable_of_Icc ht.le)
      (fun t h => hRadial t (hSubset h))
    _ = D * ∫ t in (0:ℝ)..T, radialEnergy t := by rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExtend hD.le

end QG.Scalar.Measurements.Stations
