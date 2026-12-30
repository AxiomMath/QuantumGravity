import QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketRegular

/-! The Schur price of a bound on the radius of the final outgoing leg. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialForms

open private softLeg_ball_measure from QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketRegular
open private unitEnergyLegs occupationLegMeasure_unitEnergyLegs_lt_top
  from QG.Scalar.Scattering.Radial.OccupationRestMeasure
open private emptySpectator_snd emptySpectator_mk emptySpectator_integral spinIntegral_le_sector
  from QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry

private theorem softLeg_fibreTwo_le (P : Four) {W : Shell 2 → ℝ≥0∞} {T : ℝ≥0∞}
    (hW : ∀ q, W q ≤ T) :
    occupationFibreIntegral 0 P W ≤ T * phaseTwo univ := by
  by_cases hP : P ∈ futureCone
  · rw [occupationFibreIntegral, ite_eq_left hP, ← lintegral_const]
    exact lintegral_mono fun q => hW (boostedRestPair P q)
  · rw [occupationFibreIntegral, ite_eq_right hP]
    exact zero_le

private def softLegRowConstant : ℝ≥0∞ := phaseTwo univ * occupationLegMeasure unitEnergyLegs

private theorem softLegRowConstant_ne_top : softLegRowConstant ≠ ∞ :=
  ENNReal.mul_ne_top (measure_ne_top _ _) occupationLegMeasure_unitEnergyLegs_lt_top.ne

private theorem softLeg_fibreThree_le (P : Four) {D : ℝ} (hD : 0 < D)
    {W : Shell 3 → ℝ≥0∞} {T : ℝ≥0∞} (hW : ∀ q, W q ≤ T)
    (hzero : ∀ q, D < ‖q 2‖ → W q = 0) :
    occupationFibreIntegral 1 P W ≤ T * ENNReal.ofReal (D ^ 2) * softLegRowConstant := by
  let S := Metric.closedBall (0 : Space3) D
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  calc
    occupationFibreIntegral 1 P W ≤
        ∫⁻ k, S.indicator (fun _ => T * phaseTwo univ) k ∂occupationLegMeasure := by
      rw [occupationFibreIntegral]
      apply lintegral_mono
      intro k
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
        exact softLeg_fibreTwo_le _ fun q => hW (Fin.snoc q k)
      · have hk' : D < ‖k‖ := lt_of_not_ge (by
          simpa only [S, Metric.mem_closedBall, dist_zero_right] using hk)
        have hW₀ : (fun q : Shell 2 => W (Fin.snoc q k)) = 0 := by
          funext q
          exact hzero (Fin.snoc q k) (by rwa [show (Fin.snoc q k : Shell 3) 2 = k from Fin.snoc_last _ _])
        change occupationFibreIntegral 0 (P - nullVec k) (fun q => W (Fin.snoc q k)) ≤
          S.indicator (fun _ => T * phaseTwo univ) k
        rw [indicator_of_notMem hk, hW₀]
        exact (occupationFibreIntegral_zero 0 (P - nullVec k)).le
    _ = _ := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      change T * phaseTwo univ * occupationLegMeasure (Metric.closedBall (0 : Space3) D) = _
      rw [softLeg_ball_measure hD]
      unfold softLegRowConstant
      ac_rfl

private theorem softLeg_marginals {c : Constants} {x : Realized c} (p : Packets x)
    (K : KernelRS 2 3) {B D : ℝ} (hD : 0 < D) (i : Spins 2) (j : Spins 3)
    (hK : Measurable (fun z : Shell 2 × Shell 3 => K z.1 z.2 i j))
    (hbound : ∀ k l, ‖K k l i j‖ ≤ B)
    (hsupp : ∀ k l, D < ‖l 2‖ → K k l i j = 0) :
    ActiveWeightedMarginals p K i j (fun _ => 1)
      (ENNReal.ofReal B * ENNReal.ofReal (D ^ 2) * softLegRowConstant)
      (ENNReal.ofReal B * phaseTwo univ) := by
  let W (z : Shell 2 × Shell 3) := ENNReal.ofReal (‖K z.1 z.2 i j‖)
  have hW : Measurable W := hK.norm.ennreal_ofReal
  have hB : ∀ k l, W (k, l) ≤ ENNReal.ofReal B := fun k l => ENNReal.ofReal_le_ofReal (hbound k l)
  have hLfin : ENNReal.ofReal B * ENNReal.ofReal (D ^ 2) * softLegRowConstant ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      softLegRowConstant_ne_top
  have hRfin : ENNReal.ofReal B * phaseTwo univ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  constructor
  · have hrow (k : Shell 2) :
        (∫⁻ l, W (k, l) ∂occupationFibreMeasure 1 (total k)) ≤
          ENNReal.ofReal B * ENNReal.ofReal (D ^ 2) * softLegRowConstant := by
      have hWk : Measurable (fun l : Shell 3 => W (k, l)) := hW.comp measurable_prodMk_left
      rw [lintegral_occupationFibreMeasure 1 _ hWk]
      exact softLeg_fibreThree_le _ hD (hB k) (fun l hl => by
        simp only [W, hsupp k l hl, norm_zero, ENNReal.ofReal_zero])
    simpa only [W, mul_one, ← ENNReal.ofReal_mul (norm_nonneg _)] using
      ordinary_cartesian_left_of_fibre_row p 0 1 hW hLfin (fun k _ => hrow k)
  · have hcol (l : Shell 3) :
        (∫⁻ k, W (k, l) ∂occupationFibreMeasure 0 (total l)) ≤ ENNReal.ofReal B * phaseTwo univ := by
      have hWl : Measurable (fun k : Shell 2 => W (k, l)) := hW.comp measurable_prodMk_right
      rw [lintegral_occupationFibreMeasure 0 _ hWl]
      exact softLeg_fibreTwo_le _ (fun k => hB k l)
    simpa only [W, inv_one, mul_one, ← ENNReal.ofReal_mul (norm_nonneg _)] using
      ordinary_cartesian_right_of_fibre_column p 0 1 hW hRfin (fun l _ => hcol l)

/-- The absolute conserving entry gains one power of the outgoing soft-leg
radius when the kernel is uniformly bounded and supported in that radius. -/
theorem softLegSchur {c : Constants} {x : Realized c} (p : Packets x) :
    ∃ C ≥ (0 : ℝ), ∀ (K : KernelRS 2 3) (B D : ℝ), 0 ≤ B → 0 < D →
      (∀ i j, Measurable (fun z : Shell 2 × Shell 3 => K z.1 z.2 i j)) →
      (∀ k l i j, ‖K k l i j‖ ≤ B) →
      (∀ k l, D < ‖l 2‖ → ∀ i j, K k l i j = 0) →
      ∀ u v, (∀ i, MemLp (fun k => cartesian c u k i) 2 volume) →
        (∀ j, MemLp (fun k => cartesian c v k j) 2 volume) →
        readable p K u v ∧
          ‖entry p K u v‖ ≤ C * B * D * normSector (cartesian c u) * normSector (cartesian c v) := by
  let W := Real.sqrt softLegRowConstant.toReal * Real.sqrt ((phaseTwo univ).toReal)
  let C := (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3) * W
  refine ⟨C, by dsimp [C, W]; positivity, ?_⟩
  intro K B D hB hD hK hbound hsupp u v hu hv
  let μ := p.measure 2 3
  let : SigmaFinite μ := conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  let L := ENNReal.ofReal B * ENNReal.ofReal (D ^ 2) * softLegRowConstant
  let R := ENNReal.ofReal B * phaseTwo univ
  have hL : L ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      softLegRowConstant_ne_top
  have hR : R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let F (i : Spins 2) (j : Spins 3) (z : Shell 2 × Shell 3) :=
    conj (v z.2 j) * K z.1 z.2 i j * u z.1 i
  have hPair (i : Spins 2) (j : Spins 3) :
      Integrable (F i j) μ ∧ (∫ z, ‖F i j z‖ ∂μ) ≤
        W * B * D * normSector (cartesian c u) * normSector (cartesian c v) := by
    have h := lowerClock_compensatedActiveEntry (n := 0) p (by decide) (by decide) K i j
      (hK i j) (fun _ => 1) measurable_const (fun _ => zero_lt_one) hL hR
      (softLeg_marginals p K hD i j (hK i j) (fun k l => hbound k l i j)
        (fun k l hl => hsupp k l hl i j))
      (fun _ => u) (fun _ => v)
      ((hu i).comp_measurePreserving (emptySpectator_snd volume))
      ((hv j).comp_measurePreserving (emptySpectator_snd volume))
    refine ⟨(emptySpectator_mk μ).integrable_comp_of_integrable h.1, ?_⟩
    have hInt := h.2
    change (∫ z : Shell 0 × (Shell 2 × Shell 3), ‖F i j z.2‖
        ∂(volume : Measure (Shell 0)).prod μ) ≤
      Real.sqrt (L.toReal * ∫ z : Shell 0 × Shell 2, ‖cartesian c u z.2 i‖^2
        ∂(volume : Measure (Shell 0)).prod volume) *
      Real.sqrt (R.toReal * ∫ z : Shell 0 × Shell 3, ‖cartesian c v z.2 j‖^2
        ∂(volume : Measure (Shell 0)).prod volume) at hInt
    rw [emptySpectator_integral μ (fun z => ‖F i j z‖),
      emptySpectator_integral volume (fun k => ‖cartesian c u k i‖^2),
      emptySpectator_integral volume (fun k => ‖cartesian c v k j‖^2)] at hInt
    refine hInt.trans ?_
    calc
      _ ≤ Real.sqrt (L.toReal * (sectorInner (cartesian c u) (cartesian c u)).re) *
          Real.sqrt (R.toReal * (sectorInner (cartesian c v) (cartesian c v)).re) :=
        mul_le_mul
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (spinIntegral_le_sector hu i) ENNReal.toReal_nonneg))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (spinIntegral_le_sector hv j) ENNReal.toReal_nonneg))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt B)^2 * D * (W * normSector (cartesian c u) * normSector (cartesian c v)) := by
        simp only [L, R, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
          ENNReal.toReal_ofReal (sq_nonneg D),
          Real.sqrt_mul (mul_nonneg (mul_nonneg hB (sq_nonneg D)) ENNReal.toReal_nonneg),
          Real.sqrt_mul (mul_nonneg hB (sq_nonneg D)),
          Real.sqrt_mul (mul_nonneg hB ENNReal.toReal_nonneg), Real.sqrt_mul hB,
          Real.sqrt_sq hD.le, W, normSector]
        ring
      _ = _ := by rw [Real.sq_sqrt hB]; ring
  have hI (i : Spins 2) : Integrable (fun z => ∑ j, F i j z) μ :=
    integrable_finsetSum _ fun j _ => (hPair i j).1
  refine ⟨integrable_finsetSum _ (fun i _ => hI i), ?_⟩
  change ‖∫ z, ∑ i, ∑ j, F i j z ∂μ‖ ≤ _
  rw [integral_finsetSum _ (fun i _ => hI i)]
  have hSum (i : Spins 2) : (∫ z, ∑ j, F i j z ∂μ) = ∑ j, ∫ z, F i j z ∂μ :=
    integral_finsetSum _ (fun j _ => (hPair i j).1)
  simp_rw [hSum]
  calc
    _ ≤ ∑ i, ∑ j, ‖∫ z, F i j z ∂μ‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 3,
        W * B * D * normSector (cartesian c u) * normSector (cartesian c v) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (norm_integral_le_integral_norm _).trans (hPair i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring

end QG.Scalar.Scattering
