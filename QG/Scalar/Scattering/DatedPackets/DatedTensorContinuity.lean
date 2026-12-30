import QG.Scalar.Scattering.DatedPackets.DatedTensorPhase
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Fibrewise continuity of the dated tensor integral on annular packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private rareSplitGap_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private def tensorFibreChart (b : Fin 2) (z : Shell 2 × Space3) : Shell 3 :=
  ![z.2, z.1 b - z.2, z.1 (Fin.rev b)]

private theorem tensorFibreChart_preserving (b : Fin 2) :
    MeasurePreserving (tensorFibreChart b) ((volume : Measure (Shell 2)).prod volume) volume := by
  let μ : Measure Space3 := volume
  let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Space3)
  let e₃ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Space3) (Fin.last 2)
  have hCoords : MeasurePreserving (fun q : Shell 2 => (q (Fin.rev b), q b)) volume (μ.prod μ) := by
    fin_cases b
    · exact Measure.measurePreserving_swap.comp (volume_preserving_piFinTwo _)
    · exact volume_preserving_piFinTwo _
  have hSplit : MeasurePreserving (fun z : Space3 × Space3 => (z.2, z.1 - z.2))
      (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_sub_swap μ μ
  have hPair : MeasurePreserving e₂.symm (μ.prod μ) volume :=
    (volume_preserving_piFinTwo _).symm e₂
  have hTriple : MeasurePreserving e₃.symm (μ.prod (volume : Measure (Shell 2))) volume :=
    (volume_preserving_piFinSuccAbove _ (Fin.last 2)).symm e₃
  have hChart := hTriple.comp (((MeasurePreserving.id μ).prod (hPair.comp hSplit)).comp
    ((measurePreserving_prodAssoc μ μ μ).comp (hCoords.prod (MeasurePreserving.id μ))))
  convert hChart using 1
  funext z i
  fin_cases i <;> rfl

private def tensorFibreSpin (b : Fin 2) (s : Spins 2) (a d : Axis × Axis) : Spins 3 :=
  ![tt a.1 a.2, tt d.1 d.2, s (Fin.rev b)]

variable (c : Constants) (cut : ShearCut) (D : RareGapCut) (L τ : ℝ)
    (b : Fin 2) (s : Spins 2) (α β : ℂ) (a d : Axis × Axis)

private def tensorFibreMultiplier (z : Shell 2 × Space3) : ℂ :=
  cis (-τ * rareSplitGap (z.2, z.1 b - z.2)) *
    fastTensorKernel c cut D a d (datedTensorAxes (s b))
      (datedTensorWeight s α) (datedTensorWeight s β) L (z.2, z.1 b - z.2)

private def tensorFibreIntegrand (G : Sector 3) (z : Shell 2 × Space3) : ℂ :=
  tensorFibreMultiplier c cut D L τ b s α β a d z *
    G (tensorFibreChart b z) (tensorFibreSpin b s a d)

private theorem datedTensorIntegral_as_integral (G : Sector 3) (q : Shell 2) :
    datedTensorIntegral c cut D L τ b s α β a d G q =
      ∫ y, tensorFibreIntegrand c cut D L τ b s α β a d G (q,y) := by
  simp only [datedTensorIntegral, fastTensorBranch, tensorFibreIntegrand, tensorFibreMultiplier,
    tensorFibreChart, tensorFibreSpin, mul_assoc]

private theorem tensorFibreIntegrand_measurable {G : Sector 3}
    (hG : ∀ i, MemLp (fun k => G k i) 2 volume) :
    ∀ᵐ q : Shell 2 ∂volume,
      AEStronglyMeasurable (fun y => tensorFibreIntegrand c cut D L τ b s α β a d G (q,y))
        volume := by
  have hp : Measurable (fun z : Shell 2 × Space3 => (z.2, z.1 b - z.2)) :=
    measurable_snd.prodMk (((measurable_pi_apply b).comp measurable_fst).sub measurable_snd)
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hm : Measurable (tensorFibreMultiplier c cut D L τ b s α β a d) :=
    (hcis.comp ((rareSplitGap_continuous.measurable.comp hp).const_mul (-τ))).mul
      ((fastTensorKernel_measurable c cut D a d (datedTensorAxes (s b))
        (datedTensorWeight s α) (datedTensorWeight s β) L).comp hp)
  exact (hm.aestronglyMeasurable.mul
    ((hG (tensorFibreSpin b s a d)).comp_measurePreserving
      (tensorFibreChart_preserving b)).aestronglyMeasurable).prodMk_left

private theorem tensorFibreParent_ne :
    ∀ᵐ q : Shell 2 ∂volume, q b ≠ 0 :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Space3)) b).ae
    ((volume : Measure Space3).ae_ne 0)

private theorem tensorFibreMultiplier_price {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ (q : Shell 2) (y : Space3), q b ≠ 0 →
      ‖y‖ ∈ Set.Icc r R → ‖q b - y‖ ∈ Set.Icc r R →
      ‖tensorFibreMultiplier c cut D L τ b s α β a d (q,y)‖ ≤ C / Real.sqrt ‖q b‖ := by
  obtain ⟨C, hC, hPrice⟩ := fastTensorKernel_price c cut D hr hR
  refine ⟨(‖datedTensorWeight s α‖ + ‖datedTensorWeight s β‖) * C, by positivity, ?_⟩
  intro q y hq hy hz
  have hsum : y + (q b-y) = q b := by abel
  have hp := hPrice a d (datedTensorAxes (s b)) (datedTensorWeight s α)
    (datedTensorWeight s β) L (y,q b-y) hy hz (hsum.trans_ne hq)
  simpa only [tensorFibreMultiplier, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
    Prod.fst, Prod.snd, hsum] using hp

private theorem tensorFibreMajorant_integrable {R : ℝ} {H : Shell 3 → ℝ}
    (hH : MemLp H 2 volume) :
    ∀ᵐ q : Shell 2 ∂volume,
      Integrable ((Metric.closedBall (0 : Space3) R).indicator
        (fun y => H (tensorFibreChart b (q,y)))) := by
  let B := Metric.closedBall (0 : Space3) R
  have hPull := hH.comp_measurePreserving (tensorFibreChart_preserving b)
  have hSq := (memLp_two_iff_integrable_sq_norm hPull.aestronglyMeasurable).mp hPull
  filter_upwards [hPull.aestronglyMeasurable.prodMk_left, hSq.prod_right_ae] with q hm hq
  have hL2 : MemLp (fun y => H (tensorFibreChart b (q,y))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm).mpr hq
  let : IsFiniteMeasure ((volume : Measure Space3).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hL2.restrict B).integrable (by norm_num))

private theorem tensorFibreIntegrand_bound {r R M H : ℝ} (hM : 0 ≤ M)
    (q : Shell 2) (y : Space3) (G : Sector 3)
    (hK : ‖y‖ ∈ Set.Icc r R → ‖q b-y‖ ∈ Set.Icc r R →
      ‖tensorFibreMultiplier c cut D L τ b s α β a d (q,y)‖ ≤ M)
    (hSupport : G (tensorFibreChart b (q,y)) ≠ 0 →
      ∀ j, ‖tensorFibreChart b (q,y) j‖ ∈ Set.Icc r R)
    (hDom : ‖G (tensorFibreChart b (q,y)) (tensorFibreSpin b s a d)‖ ≤ H) :
    ‖tensorFibreIntegrand c cut D L τ b s α β a d G (q,y)‖ ≤
      M * (Metric.closedBall (0 : Space3) R).indicator (fun _ => H) y := by
  by_cases hzero : G (tensorFibreChart b (q,y)) = 0
  · simp only [tensorFibreIntegrand, hzero, Pi.zero_apply, mul_zero, norm_zero]
    exact mul_nonneg hM (Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans hDom) _)
  · have h₀ : ‖y‖ ∈ Set.Icc r R := hSupport hzero 0
    have h₁ : ‖q b-y‖ ∈ Set.Icc r R := hSupport hzero 1
    have hy : y ∈ Metric.closedBall (0 : Space3) R :=
      Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using h₀.2)
    rw [tensorFibreIntegrand, norm_mul, Set.indicator_of_mem hy]
    exact mul_le_mul (hK h₀ h₁) hDom (norm_nonneg _) hM

private theorem tensorFibreIntegrand_integrable {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {G : Sector 3} (hG : ∀ i, MemLp (fun k => G k i) 2 volume)
    (hsG : ∀ᵐ k ∂volume, G k ≠ 0 → ∀ j, ‖k j‖ ∈ Set.Icc r R) :
    ∀ᵐ q : Shell 2 ∂volume,
      Integrable (fun y => tensorFibreIntegrand c cut D L τ b s α β a d G (q,y)) := by
  obtain ⟨C, hC, hPrice⟩ := tensorFibreMultiplier_price c cut D L τ b s α β a d hr hR
  have hSupport := Measure.ae_ae_of_ae_prod ((tensorFibreChart_preserving b).quasiMeasurePreserving.ae hsG)
  have hMaj := tensorFibreMajorant_integrable b (R := R) (hG (tensorFibreSpin b s a d)).norm
  filter_upwards [tensorFibreIntegrand_measurable c cut D L τ b s α β a d hG,
    hSupport, hMaj, tensorFibreParent_ne b] with q hm hs hi hq
  let M := C / Real.sqrt ‖q b‖
  have hM : 0 ≤ M := div_nonneg hC (Real.sqrt_nonneg _)
  refine (hi.const_mul M).mono' hm ?_
  filter_upwards [hs] with y hy
  exact tensorFibreIntegrand_bound c cut D L τ b s α β a d hM q y G
    (hPrice q y hq) hy le_rfl

/-- Almost-everywhere equal three-body packets give the same dated integral. -/
theorem datedTensorIntegral_congr {G G' : Sector 3} (he : G =ᵐ[volume] G') :
    ∀ᵐ q : Shell 2 ∂volume,
      datedTensorIntegral c cut D L τ b s α β a d G q =
        datedTensorIntegral c cut D L τ b s α β a d G' q := by
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((tensorFibreChart_preserving b).quasiMeasurePreserving.ae he)] with q hq
  simp only [datedTensorIntegral_as_integral]
  apply integral_congr_ae
  filter_upwards [hq] with y hy
  simp only [tensorFibreIntegrand, hy]

/-- On annular packets the dated fibre integral is linear almost everywhere. -/
theorem datedTensorIntegral_linear {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {G G' : Sector 3} (hG : ∀ i, MemLp (fun k => G k i) 2 volume)
    (hsG : ∀ᵐ k ∂volume, G k ≠ 0 → ∀ j, ‖k j‖ ∈ Set.Icc r R)
    (hG' : ∀ i, MemLp (fun k => G' k i) 2 volume)
    (hsG' : ∀ᵐ k ∂volume, G' k ≠ 0 → ∀ j, ‖k j‖ ∈ Set.Icc r R) (z : ℂ) :
    ∀ᵐ q : Shell 2 ∂volume,
      datedTensorIntegral c cut D L τ b s α β a d (z • G + G') q =
        z * datedTensorIntegral c cut D L τ b s α β a d G q +
          datedTensorIntegral c cut D L τ b s α β a d G' q := by
  filter_upwards [tensorFibreIntegrand_integrable c cut D L τ b s α β a d hr hR hG hsG,
    tensorFibreIntegrand_integrable c cut D L τ b s α β a d hr hR hG' hsG'] with q hI hI'
  simp only [datedTensorIntegral_as_integral]
  rw [← integral_const_mul, ← integral_add (hI.const_mul z) hI']
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [tensorFibreIntegrand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Dominated convergence for the dated fibre integral on annular packets. -/
theorem datedTensorIntegral_limit {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {G : ℕ → Sector 3} {U : Sector 3}
    (hG : ∀ n i, MemLp (fun k => G n k i) 2 volume)
    (hsG : ∀ n, ∀ᵐ k ∂volume, G n k ≠ 0 → ∀ j, ‖k j‖ ∈ Set.Icc r R)
    (hlim : ∀ i, ∃ H : Shell 3 → ℝ, MemLp H 2 volume ∧
      ∀ᵐ k ∂volume, (∀ n, ‖G n k i‖ ≤ H k) ∧ Tendsto (fun n => G n k i) atTop (𝓝 (U k i))) :
    ∀ᵐ q : Shell 2 ∂volume,
      Tendsto (fun n => datedTensorIntegral c cut D L τ b s α β a d (G n) q) atTop
        (𝓝 (datedTensorIntegral c cut D L τ b s α β a d U q)) := by
  obtain ⟨C, hC, hPrice⟩ := tensorFibreMultiplier_price c cut D L τ b s α β a d hr hR
  obtain ⟨H, hH, hPoint⟩ := hlim (tensorFibreSpin b s a d)
  have hMeas := ae_all_iff.mpr fun n =>
    tensorFibreIntegrand_measurable c cut D L τ b s α β a d (hG n)
  have hSupport := Measure.ae_ae_of_ae_prod
    ((tensorFibreChart_preserving b).quasiMeasurePreserving.ae (ae_all_iff.mpr hsG))
  have hLim := Measure.ae_ae_of_ae_prod
    ((tensorFibreChart_preserving b).quasiMeasurePreserving.ae hPoint)
  filter_upwards [hMeas, hSupport, hLim, tensorFibreMajorant_integrable b (R := R) hH.norm,
    tensorFibreParent_ne b] with q hm hs hl hI hq
  let M := C / Real.sqrt ‖q b‖
  have hM : 0 ≤ M := div_nonneg hC (Real.sqrt_nonneg _)
  simp only [datedTensorIntegral_as_integral]
  refine tendsto_integral_of_dominated_convergence
    (fun y => M * (Metric.closedBall (0 : Space3) R).indicator
      (fun y => ‖H (tensorFibreChart b (q,y))‖) y) hm (hI.const_mul M) ?_ ?_
  · intro n
    filter_upwards [hs, hl] with y hy hPoint
    exact tensorFibreIntegrand_bound c cut D L τ b s α β a d hM q y (G n)
      (hPrice q y hq) (hy n) ((hPoint.1 n).trans (le_abs_self _))
  · filter_upwards [hl] with y hy
    exact tendsto_const_nhds.mul hy.2

end QG.Scalar.Scattering
