import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedAdmission
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail

/-! The cutoff entrance approximates the same physical reopened Cauchy jet. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private cutPrice_finite cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private sourceEvalCLM from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

/-- The error from cutting any Cauchy rate is bounded using its actual
ordinary cylindrical (L²) budget. It vanishes uniformly over all phases
and spatial points for a fixed admitted entrance. -/
theorem exists_reopenedReduced_cutoff_cauchy_rate_error :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {c : Constants}
      {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
      {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W} (R : CarrierReopenedReducedInputs E),
      W < ∞ → ∀ (n : ℕ) (k : ReducedRate) (θ : ℝ) (x : Space3),
      ‖cylinderCutReadout n Q θ x (R.velocity k) -
        (d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) : ℂ)‖ₑ ≤
        C * ENNReal.ofReal ((1 + (n : ℝ)^2)⁻¹) * W := by
  obtain ⟨C,hC,hTail⟩ := exists_evalMode_cylinderCut_jet_tail_bound
  refine ⟨C,hC,?_⟩
  intro c Q t τ v Z a B W E R hW n k θ x
  let f := R.velocity k
  let cut : ModeDensity := fun l ξ => cylinderCut n f (l,ξ)
  let tail : ModeDensity := fun l ξ => (cylinderCut n f - f) (l,ξ)
  let g := E.rate k
  have hCut : ∀ l, Measurable (cut l) := cutDensity_measurable n f
  have hg : ∀ l, Measurable (g l) := E.rate_measurable k
  have hg₁ : modeSourceNorm 0 1 g < ∞ :=
    ((modeSourceNorm_order_mono (by decide : 0 ≤ 20) 1 _).trans (E.rate_bound k 1 (Or.inl rfl))).trans_lt hW
  have hNeg₁ : modeSourceNorm 0 1 (-g) < ∞ := by
    rw [show -g = (fun l ξ => (-1 : ℂ) * g l ξ) by funext l ξ; simp, modeSourceNorm_const_mul]
    simpa only [enorm_neg,enorm_one,one_mul] using hg₁
  have he : ∀ l, tail l =ᵐ[volume] (cut + -g) l := by
    intro l
    filter_upwards [cylinder_ae_section (Lp.coeFn_sub (cylinderCut n f) f) l,
      cylinder_ae_section (R.rate_ae k) l] with ξ hSub hgξ
    change (cylinderCut n f - f) (l,ξ) = cylinderCut n f (l,ξ) + -g l ξ
    change f (l,ξ) = g l ξ at hgξ
    rw [hSub,Pi.sub_apply,hgξ,sub_eq_add_neg]
  have hRead : evalMode Q tail θ x = cylinderCutReadout n Q θ x f - evalMode Q g θ x := by
    rw [evalMode_congr_ae Q θ x he, evalMode_add (f := cut) (g := -g) Q θ x
      (fun l => (hCut l).aestronglyMeasurable) (fun l => ((hg l).neg).aestronglyMeasurable)
      (cutPrice_finite 0 n f).1 hNeg₁, cylinderCutReadout_apply,
      show -g = (fun l ξ => (-1 : ℂ) * g l ξ) by funext l ξ; simp, evalMode_const_mul]
    simp [cut,sub_eq_add_neg]
  have hW₃ := R.rate_price 1 zero_le_one le_rfl 3 (by decide) k
  change eLpNorm (cylinderRescaledMode 1 3 (fun l ξ => f (l, ξ))) 2 phaseFrequencyMeasure ≤ W at hW₃
  have hWeight : cylinderRescaledMode 1 3 (fun l ξ => f (l,ξ)) =
      cylinderWeightedMode 3 (fun l ξ => f (l,ξ)) := by
    funext p
    obtain ⟨l,ξ⟩ := p
    simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]
  rw [hWeight] at hW₃
  have hT := hTail (m := 0) (fun i => Fin.elim0 i) ∅ 0 1 n (by simp) f Q θ x
  have hJet : (fun l ξ => cylinderEnvelopeJet (m := 0) (fun i => Fin.elim0 i) ∅
      (⇑(cylinderCut n f - f)) (l,ξ)) = tail := by
    funext l ξ
    simp only [cylinderEnvelopeJet, Finset.prod_empty, one_mul, tail]
  dsimp only at hT
  rw [hJet, hRead, show evalMode Q g θ x = _ from E.rate_read θ x k] at hT
  simpa only [zero_add,pow_one] using hT.trans (mul_le_mul' le_rfl hW₃)

/-- For a fixed cutoff, a sharp physical bound at the entrance propagates
to a signed neighborhood with any prescribed positive error. The change
in the true spatial gradient is exactly the change in its cutoff row. -/
theorem reopenedReduced_local_physical_rates_of_entrance {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {Q t τ : ℝ}
    {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W} (R : CarrierReopenedReducedInputs E)
    (hB : B < ∞) (n : ℕ) (u : ℝ → CylinderReducedState)
    (h₀ : u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (R.velocity k)))
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt u (cylinderCompressedField P M 2 n Q R.configuration (u s)) s ∧
      (∀ (i : Axis) j, u s (.inr (i.succ,j)) = cylinderCut n (R.velocity (i.succ,j)) +
        cylinderCutDerivative Q n i (u s (.inl j))))
    {L e : ℝ} (he : 0 < e)
    (hTime : ∀ j θ x, ‖(cylinderCutReadout n Q θ x (R.velocity (0,j))).re‖ ≤ L)
    (hSpace : ∀ (i : Axis) j θ x, ‖d4 (carrierField (E.extension θ) j) i.succ (τ,x)‖ ≤ L) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      (∀ θ x, ∃ d : ReducedComponent → ℝ, ‖d‖ ≤ L+e ∧
        HasDerivAt (fun y => reachedConfigurationReadout 2 n Q θ x R.configuration (u y)) d s) ∧
      (∀ i j θ x, ∃ d : ℝ, ‖d‖ ≤ L+e ∧
        HasLineDerivAt ℝ (fun y => reachedConfigurationReadout 2 n Q θ y R.configuration (u s) j)
          d x (axis i)) := by
  let C := |auxFourierNormalization| * ‖cylinderCutToSource 0 n (Or.inl rfl)‖
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hRead : ∀ θ x f, ‖(cylinderCutReadout n Q θ x f).re‖ ≤ C * ‖f‖ := by
    intro θ x f
    have hEval : ‖sourceEvalCLM 0 Q θ x‖ ≤ |auxFourierNormalization| :=
      LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _
    refine (Complex.abs_re_le_norm _).trans ?_
    change ‖sourceEvalCLM 0 Q θ x (cylinderCutToSource 0 n (Or.inl rfl) f)‖ ≤ _
    refine ((sourceEvalCLM 0 Q θ x).le_opNorm _).trans ?_
    exact (mul_le_mul hEval ((cylinderCutToSource 0 n (Or.inl rfl)).le_opNorm _)
      (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp only [C]; ring)
  have hCont := hu.self_of_nhds.1.continuousAt
  have hCn : ContinuousAt (fun s => C * ‖u s - u 0‖) 0 :=
    (hCont.sub (continuousAt_const (y := u 0))).norm.const_mul C
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), C * ‖u s - u 0‖ < e := by
    exact hCn.eventually (gt_mem_nhds (show C * ‖u 0 - u 0‖ < e by
      simpa only [sub_self,norm_zero,mul_zero] using he))
  have hErr (s : ℝ) (hs : C * ‖u s-u 0‖ < e) (k : ReducedRate) (θ : ℝ) (x : Space3) :
      ‖(cylinderCutReadout n Q θ x (u s (.inr k))).re -
        (cylinderCutReadout n Q θ x (R.velocity k)).re‖ ≤ e := by
    have hcut : cylinderCutReadout n Q θ x (u 0 (.inr k)) =
        cylinderCutReadout n Q θ x (R.velocity k) := by
      rw [h₀,Sum.elim_inr,cylinderCutReadout_apply,cylinderCut_idem,← cylinderCutReadout_apply]
    rw [← hcut,← Complex.sub_re,← map_sub]
    exact (hRead θ x _).trans ((mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (u s-u 0) (.inr k)) hC).trans hs.le)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hTime (.inr ()) 0 0)
  filter_upwards [hu,hNear] with s hs hSmall
  constructor
  · intro θ x
    refine ⟨fun j => (cylinderCutReadout n Q θ x (u s (.inr (0,j)))).re,?_,
      hasDerivAt_reachedConfigurationReadout 2 n Q θ x R.configuration u s
        (fun j => hasDerivAt_pi.mp hs.1 (.inl j))⟩
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hL he.le)).mpr
    intro j
    let v := (cylinderCutReadout n Q θ x (u s (.inr (0,j)))).re
    let v₀ := (cylinderCutReadout n Q θ x (R.velocity (0,j))).re
    change ‖v‖ ≤ L+e
    rw [show v = (v-v₀)+v₀ by ring]
    exact (norm_add_le _ _).trans (by
      simpa only [add_comm] using add_le_add (hErr s hSmall (0,j) θ x) (hTime j θ x))
  · intro i j θ x
    have hMoment : modeSourceNorm 1 1 (sourceDensity 2 (R.configuration j)) < ∞ :=
      ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans (R.config_price j)).trans_lt hB
    refine ⟨_,?_,hasLineDerivAt_reachedConfigurationReadout 2 n Q θ x R.configuration (u s)
      i j (R.velocity (i.succ,j)) hMoment (hs.2 i j)⟩
    rw [← evalMode_congr_ae Q θ x (R.spatial_rate i j),R.rate_read,Complex.ofReal_re]
    rw [show ∀ a b d : ℝ, a + (b-d) = (a-d)+b by intro a b d; ring]
    exact (norm_add_le _ _).trans (by
      simpa only [add_comm] using add_le_add (hErr s hSmall (i.succ,j) θ x) (hSpace i j θ x))

end QG.Scalar.Geometry.AuxiliaryPrice
