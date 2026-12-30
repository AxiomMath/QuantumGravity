import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

/-! A nonlinear projected evolution that compresses the original time
coefficient before solving for the velocity derivative. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1000000

/-- Perturbation of the positive velocity time coefficient. -/
def reducedMassPerturbation (z : ReducedComponent → ℝ) : ℝ := -reducedInverse z 0 0 - 1

theorem reducedMassPerturbation_zero : reducedMassPerturbation 0 = 0 := by
  unfold reducedMassPerturbation
  rw [reducedInverse_zero]
  simp

theorem analyticAt_reducedMassPerturbation : AnalyticAt ℝ reducedMassPerturbation 0 :=
  (analyticAt_reducedInverse 0 0).fun_neg.fun_sub analyticAt_const

structure ReducedMassTaylor where
  series : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ
  radius : ℝ≥0∞
  inner : ℝ≥0
  hasSeries : HasFPowerSeriesOnBall reducedMassPerturbation series 0 radius
  inner_pos : 0 < inner
  inner_lt : (inner : ℝ≥0∞) < radius

theorem exists_reducedMassTaylor : Nonempty ReducedMassTaylor := by
  obtain ⟨p, R, hR⟩ := analyticAt_reducedMassPerturbation
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  exact ⟨⟨p, R, r, hR, by exact_mod_cast hr, hrR⟩⟩

def ReducedMassTaylor.Fits (P : ReducedMassTaylor) (s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) : Prop :=
  normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖a‖ₑ) <
    (P.inner : ℝ≥0∞)

/-- The spatial transform of the time coefficient without its flat identity
part, including the Fourier product normalization. -/
def cylinderMassSource (M : ReducedMassTaylor) (s : ℕ) (a : ReducedComponent → HarmonicLp 1) :
    CylinderL1 :=
  normalizedCylinderCoefficient s ((sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum a)

theorem contDiffAt_cylinderMassSource (M : ReducedMassTaylor) (s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (ha : M.Fits s a) :
    ContDiffAt ℝ 1 (cylinderMassSource M s) a := by
  apply ((normalizedCylinderCoefficient s).restrictScalars ℝ).contDiff.contDiffAt.comp
  exact (sourceTaylorSum_smooth_and_density s M.series a M.inner_pos
    (M.inner_lt.trans_le M.hasSeries.r_le) ha).1.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

private theorem contDiffAt_cylinderConfigurationSources (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) :
    ContDiffAt ℝ 1 (configurationSources s n a) u := by
  apply contDiffAt_pi.mpr
  intro j
  exact contDiffAt_const.add (((cylinderCutToSource s n (Or.inl rfl)).restrictScalars ℝ).contDiff.contDiffAt.comp u
    ((ContinuousLinearMap.proj (.inl j) : CylinderReducedState →L[ℝ] CylinderL2).contDiff.contDiffAt))

/-- Undo division by the time coefficient before taking the Fourier cut. -/
def cylinderBeforeDivision {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) : CylinderL2 :=
  let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
  let m := cylinderMassSource M s (configurationSources s n a u)
  f + cylinderConvolution m f

/-- The projected velocity equation uses the compressed time matrix.
The configuration equation and the gradient equations retain the same
derivatives as the original projected system. -/
def cylinderCompressedField {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) : CylinderReducedState :=
  fun
  | .inl j => u (.inr (0, j))
  | .inr (b, j) => Fin.cases
      (Ring.inverse (cylinderTimeBlock n (cylinderMassSource M s (configurationSources s n a u)))
        (cylinderCut n (cylinderBeforeDivision P M s n Q a u j)))
      (fun i => cylinderCutDerivative Q n i (u (.inr (0, j)))) b

theorem contDiffAt_cylinderCompressedField {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) {u : CylinderReducedState}
    (ha : P.Fits s (configurationSources s n a u))
    (hm : M.Fits s (configurationSources s n a u))
    (hM : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1) :
    ContDiffAt ℝ 1 (cylinderCompressedField P M s n Q a) u := by
  let m := fun v => cylinderMassSource M s (configurationSources s n a v)
  let F := cylinderReducedField P s n Q a
  have hmass : ContDiffAt ℝ 1 m u :=
    (contDiffAt_cylinderMassSource M s _ hm).comp u (contDiffAt_cylinderConfigurationSources s n a u)
  have hF := contDiffAt_cylinderReducedField P s n Q a ha
  have hInv : ContDiffAt ℝ 1 (fun v => (Ring.inverse (cylinderTimeBlock n (m v))).restrictScalars ℝ) u := by
    let R := ContinuousLinearMap.restrictScalarsL ℂ (E := CylinderL2) (F := CylinderL2) ℝ ℝ
    have hI : ContDiffAt ℝ 1 (fun w => Ring.inverse (cylinderTimeBlock n w)) (m u) :=
      ((analyticAt_cylinderTimeBlock_inverse n (m u) hM).restrictScalars (𝕜 := ℝ)).contDiffAt
    change ContDiffAt ℝ 1 (fun v => R (Ring.inverse (cylinderTimeBlock n (m v)))) u
    exact R.contDiff.contDiffAt.fun_comp u (hI.fun_comp u hmass)
  have hforce (j : ReducedComponent) :
      ContDiffAt ℝ 1 (fun v => cylinderCut n (cylinderBeforeDivision P M s n Q a v j)) u := by
    have hj : ContDiffAt ℝ 1 (fun v => F v (.inr (0, j))) u :=
      contDiffAt_pi.mp hF (.inr (0, j))
    have hConv : ContDiffAt ℝ 1 (fun v => cylinderConvolution (m v) (F v (.inr (0, j)))) u :=
      (((cylinderConvolution.bilinearRestrictScalars ℝ).contDiff.contDiffAt).comp u hmass).clm_apply hj
    exact ((cylinderCut n).restrictScalars ℝ).contDiff.contDiffAt.comp u (hj.add hConv)
  apply contDiffAt_pi.mpr
  intro k
  rcases k with j | ⟨b, j⟩
  · exact contDiffAt_pi.mp hF (.inl j)
  · induction b using Fin.cases with
    | zero => exact hInv.clm_apply (hforce j)
    | succ i => exact contDiffAt_pi.mp hF (.inr (i.succ, j))

private theorem continuous_sourceChartCost (s : ℕ) :
    Continuous (fun a : ReducedComponent → HarmonicLp 1 =>
      normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖a‖ₑ)) := by
  apply (ENNReal.continuous_const_mul _).comp ((ENNReal.continuous_const_mul (by simp)).comp continuous_enorm)
  unfold normalizedProductConstant
  exact ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top

@[simp]
theorem cylinderMassSource_zero (M : ReducedMassTaylor) (s : ℕ) :
    cylinderMassSource M s 0 = 0 := by
  let P := sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)
  have h (n : ℕ) : P n (fun _ => 0) = 0 := by
    cases n with
    | zero => rfl
    | succ n => exact (P (n + 1)).map_coord_zero (0 : Fin (n + 1)) rfl
  change normalizedCylinderCoefficient s (P.sum 0) = 0
  simp only [FormalMultilinearSeries.sum, h, tsum_zero, map_zero]

/-- The two Taylor substitutions and the time-coefficient energy comparison
hold in a single fixed source neighborhood of flat data. -/
theorem eventually_cylinderCompressed_nearFlat {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∀ᶠ a : ReducedComponent → HarmonicLp 1 in 𝓝 0,
      P.Fits s a ∧ M.Fits s a ∧ ‖cylinderMassSource M s a‖ < 1 / 2 := by
  have hcost := (continuous_sourceChartCost s).continuousAt (x := (0 : ReducedComponent → HarmonicLp 1))
  have hp : ∀ᶠ a : ReducedComponent → HarmonicLp 1 in 𝓝 0, P.Fits s a := by
    apply eventually_all.mpr
    intro i
    have h0 : normalizedProductConstant s *
        ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖(0 : ReducedComponent → HarmonicLp 1)‖ₑ) <
          (P.inner i : ℝ≥0∞) := by simpa using P.inner_pos i
    exact hcost.eventually (gt_mem_nhds h0)
  have hm₀ : M.Fits s 0 := by simpa [ReducedMassTaylor.Fits] using M.inner_pos
  have hm : ∀ᶠ a : ReducedComponent → HarmonicLp 1 in 𝓝 0, M.Fits s a :=
    hcost.eventually (gt_mem_nhds hm₀)
  have hM := (contDiffAt_cylinderMassSource M s 0 hm₀).continuousAt.norm
  have hsmall : ‖cylinderMassSource M s 0‖ < 1 / 2 := by simp
  exact hp.and (hm.and (hM.eventually (gt_mem_nhds hsmall)))

/-- A two-sided nonlinear cutoff evolution with its time coefficient
compressed before inversion. The projected gradient equals the initial
projected gradient plus the physical derivative of the increment. -/
theorem cylinderCompressed_local_flow {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (ha : P.Fits s a) (hm : M.Fits s a) (hM : ‖cylinderMassSource M s a‖ < 1) :
    ∃ ε > 0, ∃ u : ℝ → CylinderReducedState,
      (∀ j, u 0 (.inl j) = 0) ∧
      (∀ k, u 0 (.inr k) = cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-ε) ε,
        P.Fits s (configurationSources s n a (u t)) ∧
        M.Fits s (configurationSources s n a (u t)) ∧
        ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1 ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0, j))) t) ∧
        (∀ j i, u t (.inr (i.succ, j)) = cylinderCut n (v₀ (i.succ, j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        (∀ j, HasDerivAt (fun τ => u τ (.inr (0, j)))
          (Ring.inverse (cylinderTimeBlock n (cylinderMassSource M s (configurationSources s n a (u t))))
            (cylinderCut n (cylinderBeforeDivision P M s n Q a (u t) j))) t) ∧
        (∀ j, cylinderTimeBlock n (cylinderMassSource M s (configurationSources s n a (u t)))
          (deriv (fun τ => u τ (.inr (0, j))) t) =
            cylinderCut n (cylinderBeforeDivision P M s n Q a (u t) j)) := by
  let u₀ : CylinderReducedState := Sum.elim (fun _ => 0) v₀
  let u₀' : CylinderReducedState := fun k => cylinderCut n (u₀ k)
  have hbase : configurationSources s n a u₀' = a := by
    funext j
    simp [configurationSources, u₀', u₀]
  obtain ⟨T, hT, u, h₀, ht⟩ := cylinderCut_local_flow n (cylinderCompressedField P M s n Q a) u₀
    (contDiffAt_cylinderCompressedField P M s n Q a
      (by rwa [hbase]) (by rwa [hbase]) (by rwa [hbase]))
  have hval₀ (j : ReducedComponent) : u 0 (.inl j) = 0 := by simp [h₀, u₀]
  have hrate₀ (k : ReducedRate) : u 0 (.inr k) = cylinderCut n (v₀ k) := by simp [h₀, u₀]
  have hbase' : configurationSources s n a (u 0) = a := by rw [h₀]; exact hbase
  have hcont := (ht 0 ⟨neg_lt_zero.mpr hT, hT⟩).2.continuousAt
  have hc := (contDiffAt_cylinderConfigurationSources s n a (u 0)).continuousAt.comp hcont
  have hcost := (continuous_sourceChartCost s).continuousAt.comp hc
  have hpNear : ∀ᶠ t in 𝓝 (0 : ℝ), P.Fits s (configurationSources s n a (u t)) := by
    apply eventually_all.mpr
    intro i
    have hi : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) *
        ‖configurationSources s n a (u 0)‖ₑ) < (P.inner i : ℝ≥0∞) := by rw [hbase']; exact ha i
    exact hcost.eventually (gt_mem_nhds hi)
  have hmNear : ∀ᶠ t in 𝓝 (0 : ℝ), M.Fits s (configurationSources s n a (u t)) := by
    have hi : M.Fits s (configurationSources s n a (u 0)) := by rwa [hbase']
    exact hcost.eventually (gt_mem_nhds hi)
  have hMNear : ∀ᶠ t in 𝓝 (0 : ℝ), ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1 := by
    have hfit : M.Fits s (configurationSources s n a (u 0)) := by rwa [hbase']
    have h₁ : ContinuousAt (fun t : ℝ => cylinderMassSource M s (configurationSources s n a (u t))) 0 :=
      (contDiffAt_cylinderMassSource M s _ hfit).continuousAt.comp' (f := configurationSources s n a ∘ u) hc
    have hi : ‖cylinderMassSource M s (configurationSources s n a (u 0))‖ < 1 := by rwa [hbase']
    exact h₁.norm.eventually (gt_mem_nhds hi)
  obtain ⟨δ, hδ, hNear⟩ := Metric.mem_nhds_iff.mp (hpNear.and (hmNear.and hMNear))
  let ε := min T δ
  have hε : 0 < ε := lt_min hT hδ
  have hval (t : ℝ) (h : t ∈ Ioo (-T) T) (j : ReducedComponent) :
      HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0, j))) t := by
    have he := (ContinuousLinearMap.proj (.inl j) : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt
        t (ht t h).2
    change HasDerivAt (fun τ => u τ (.inl j)) (cylinderCut n (u t (.inr (0, j)))) t at he
    rwa [(ht t h).1] at he
  have hgrad (t : ℝ) (h : t ∈ Ioo (-T) T) (j : ReducedComponent) (i : Axis) :
      HasDerivAt (fun τ => u τ (.inr (i.succ, j)))
        (cylinderCutDerivative Q n i (u t (.inr (0, j)))) t := by
    have he := (ContinuousLinearMap.proj (.inr (i.succ, j)) : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt
        t (ht t h).2
    change HasDerivAt (fun τ => u τ (.inr (i.succ, j)))
      (cylinderCut n (cylinderCutDerivative Q n i (u t (.inr (0, j))))) t at he
    rwa [cylinderCut_cutDerivative] at he
  have hcompat (t : ℝ) (h : t ∈ Ioo (-T) T) (j : ReducedComponent) (i : Axis) :
      u t (.inr (i.succ, j)) = cylinderCut n (v₀ (i.succ, j)) + cylinderCutDerivative Q n i (u t (.inl j)) := by
    let D := (cylinderCutDerivative Q n i).restrictScalars ℝ
    let w (τ : ℝ) := u τ (.inr (i.succ, j)) - D (u τ (.inl j))
    have hzero (τ : ℝ) (hτ : τ ∈ Ioo (-T) T) : HasDerivAt w 0 τ :=
      ((hgrad τ hτ j i).sub (D.hasFDerivAt.comp_hasDerivAt τ (hval τ hτ j))).congr_deriv (sub_self _)
    have he : EqOn w (fun _ => cylinderCut n (v₀ (i.succ, j))) (Ioo (-T) T) := by
      apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      · exact fun τ hτ => (hzero τ hτ).differentiableAt.differentiableWithinAt
      · exact (differentiable_const _).differentiableOn
      · intro τ hτ
        rw [(hzero τ hτ).deriv, deriv_const]
      · exact ⟨neg_lt_zero.mpr hT, hT⟩
      · simp [w, hval₀, hrate₀]
    exact eq_add_of_sub_eq (he h)
  refine ⟨ε, hε, u, hval₀, hrate₀, fun t h => ?_⟩
  have hlarge : t ∈ Ioo (-T) T :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt h.1, h.2.trans_le (min_le_left _ _)⟩
  have hsmall : t ∈ ball 0 δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_le_neg (min_le_right _ _)).trans_lt h.1, h.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hp, hm', hM'⟩ := hNear hsmall
  let m := cylinderMassSource M s (configurationSources s n a (u t))
  let G (j : ReducedComponent) := cylinderBeforeDivision P M s n Q a (u t) j
  let v (j : ReducedComponent) := Ring.inverse (cylinderTimeBlock n m) (cylinderCut n (G j))
  have hv (j : ReducedComponent) : HasDerivAt (fun τ => u τ (.inr (0, j))) (v j) t := by
    have hd := (ContinuousLinearMap.proj (.inr (0, j)) : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt
      t (ht t hlarge).2
    change HasDerivAt (fun τ => u τ (.inr (0, j))) (cylinderCut n (v j)) t at hd
    rwa [(cylinderTimeBlock_inverse_projected n m hM' (G j)).1] at hd
  refine ⟨hp, hm', hM', (ht t hlarge).1, hval t hlarge, hcompat t hlarge, hv, fun j => ?_⟩
  rw [(hv j).deriv]
  exact (cylinderTimeBlock_inverse_projected n m hM' (G j)).2

end QG.Scalar.Geometry.AuxiliaryPrice
