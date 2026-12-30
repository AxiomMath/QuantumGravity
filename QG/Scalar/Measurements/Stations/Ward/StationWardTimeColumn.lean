import QG.Scalar.Measurements.Stations.Ward.StationWardMasterLoad
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedPath

/-! The pointwise radial column of the windowed Green master reading. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

theorem StationRankCone.MasterRead.timeColumn
    {C : StationRankCone D B θ u v H} {f : Amp} {Z : ModeIndex → QuotientPoint → ℝ}
    (read : C.MasterRead f Z)
    {T : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (i : ModeIndex × ℤ) :
    ∃ Y : ℝ → ℂ, ContinuousOn Y (Icc 0 b) ∧
      (∀ r ∈ Ioo 0 b, Y r = stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i.1) i.2 r) ∧
      ∀ y : Lp ℂ 2 (volume : Measure ℝ), StationWaveAnnular y →
        stationWaveSignal T ψ (Z i.1) i.2 y = ∫ r in Ioo (0:ℝ) b, Y r * y r := by
  obtain ⟨W, hPositive, hAxis, hMatch⟩ := read.regularRepresentative i.1
  let L := stationWaveLoad ψ (Z i.1)
  let clamp (q : QuotientPoint) : QuotientPoint := (q.1, max q.2 0)
  have hClamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_snd.max continuous_const)
  have hLoad (q : QuotientPoint) : L q = ψ q * W (clamp q) := by
    by_cases hq : q ∈ tsupport ψ
    · obtain ⟨hStart, hEnd, hCone⟩ := cut.support q hq
      by_cases hr : 0 < q.2
      · have he : clamp q = q := Prod.ext rfl (max_eq_left hr.le)
        simp only [L, stationWaveLoad, ite_eq_left hr, he, hMatch q hStart.le hCone.le hr]
      · simp only [L, stationWaveLoad, ite_eq_right hr, clamp, max_eq_right (le_of_not_gt hr),
          (hAxis q.1 ⟨hStart.le, (hEnd.trans hb).le⟩).2, mul_zero]
    · simp [L, stationWaveLoad, image_eq_zero_of_notMem_tsupport hq]
  have hContinuous : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q ∈ tsupport ψ
    · obtain ⟨hStart, hEnd, hCone⟩ := cut.support q hq
      have hAt : ContinuousAt W (clamp q) := by
        by_cases hr : 0 < q.2
        · rw [show clamp q = q from Prod.ext rfl (max_eq_left hr.le)]
          exact (hPositive q hStart.le hCone.le hr).continuousAt
        · simpa only [clamp, max_eq_right (le_of_not_gt hr)] using
            (hAxis q.1 ⟨hStart.le, (hEnd.trans hb).le⟩).1.continuousAt
      exact ContinuousAt.congr_of_eventuallyEq
        (cut.smooth.continuous.continuousAt.mul (hAt.comp hClamp.continuousAt))
        (Eventually.of_forall hLoad)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with p hp
      change ψ p = 0 at hp
      simp only [hLoad, hp, zero_mul]
  have hOff (s r : ℝ) (hr : r ∉ Ioc 0 b) : L (s,r) = 0 := by
    by_cases hp : 0 < r
    · have hz : ψ (s,r) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        obtain ⟨hs, _, hCone⟩ := cut.support (s,r) h
        exact hr ⟨hp, ((le_add_of_nonneg_left hs.le).trans_lt hCone).le⟩
      simp only [L, stationWaveLoad, ite_eq_left hp, hz, zero_mul]
    · simp only [L, stationWaveLoad, ite_eq_right hp]
  let kernel (s : ℝ) : ℂ := (Real.sqrt T)⁻¹ • (fourier i.2 (s : AddCircle T) : ℂ)
  let G (q : QuotientPoint) : ℂ := (L q : ℂ) * kernel q.1
  let Y (r : ℝ) : ℂ := ∫ s in (0:ℝ)..T, G (s,r)
  have hKernel : Continuous kernel :=
    ((map_continuous (fourier i.2)).comp (AddCircle.continuous_mk' T)).const_smul (Real.sqrt T)⁻¹
  have hG : Continuous G :=
    (Complex.continuous_ofReal.comp hContinuous).mul (hKernel.comp continuous_fst)
  have hY : Continuous Y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun r s => G (s,r)) (hG.comp continuous_swap) 0 T
  refine ⟨Y, hY.continuousOn, ?_, ?_⟩
  · intro r hr
    apply intervalIntegral.integral_congr
    intro s _
    simp only [G, L, kernel, stationWaveLoad, ite_eq_left hr.1]
  · intro y hy
    obtain ⟨g, hg, _, _, hRep⟩ := hy
    have hb₀ : 0 ≤ b := (ht.trans hb).le
    let F (s r : ℝ) := G (s,r) * g r
    have hF : IntegrableOn F.uncurry (uIoc 0 T ×ˢ uIoc 0 b) := by
      rw [uIoc_of_le ht.le, uIoc_of_le hb₀]
      exact ((hG.mul (hg.continuous.comp continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    calc
      stationWaveSignal T ψ (Z i.1) i.2 y = ∫ s in (0:ℝ)..T, ∫ r in (0:ℝ)..b, F s r := by
        unfold stationWaveSignal
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [intervalIntegral.integral_of_le hb₀,
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 b)
            (fun r hr => by simp only [F, G, hOff s r hr, Complex.ofReal_zero, zero_mul])]
        apply integral_congr_ae
        filter_upwards [hRep] with r hr
        change (L (s,r) : ℂ) * ((Real.sqrt T)⁻¹ • (fourier i.2 (s : AddCircle T) • y r)) =
          F s r
        simp only [F, G, kernel, hr, Complex.real_smul, smul_eq_mul, mul_assoc]
      _ = ∫ r in (0:ℝ)..b, ∫ s in (0:ℝ)..T, F s r :=
        intervalIntegral_intervalIntegral_swap hF
      _ = ∫ r in Ioo (0:ℝ) b, Y r * y r := by
        rw [intervalIntegral.integral_of_le hb₀, integral_Ioc_eq_integral_Ioo]
        apply setIntegral_congr_ae measurableSet_Ioo
        filter_upwards [hRep] with r hr _
        rw [hr]
        exact intervalIntegral.integral_mul_const (g r) (fun s => G (s,r))

end QG.Scalar.Measurements.Stations
