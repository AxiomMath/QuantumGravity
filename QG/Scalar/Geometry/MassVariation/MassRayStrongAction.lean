import QG.Scalar.Geometry.MassVariation.MassRayEntranceAction
import QG.Scalar.Geometry.MassVariation.MassRayBoundedComposition
import Mathlib.MeasureTheory.Function.Holder

/-! The finite canonical action is smooth in the full order-six entrance
parameters. Its spatial integral is a bounded triple pairing of a
coefficient in Lebesgue L∞ with two physical rates in Lebesgue L². -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private strongRayValue_eq auxValueSlot freeMetricValues_jets boundedOfTop from
  QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
open private freeMetricValues from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private integrable_bounded_coefficient from QG.Scalar.Geometry.Dirichlet.FieldFinite
open private boundedFieldToLpTop from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition

private theorem continuation_strongRay_value_representative
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ H : StrongRayParameter → (Space3 →ᵇ ValueCoordinates),
      ContDiff ℝ ∞ H ∧ ∀ z x, H z x =
        (baseDensityValues units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) x).coords := by
  have hA := continuation_centre_value_spatialJetMemLp A t
  have hW := (freeMetricValues_jets hw).1
  let B := boundedOfTop (hA.smooth 0).continuous (hA.memLp [])
  let W := boundedOfTop (hW.smooth 0).continuous (hW.memLp [])
  let L (q : AuxiliarySlot) : StrongRayParameter →L[ℝ] (Space3 →ᵇ ValueCoordinates) :=
    (auxValueSlot q).compLeftContinuousBounded Space3 ∘L dirichletValue 4 ∘L
      ContinuousLinearMap.proj q ∘L ContinuousLinearMap.snd ℝ ℝ (AuxiliarySlot → ScalarCompletion 6)
  have hL (q : AuxiliarySlot) : ContDiff ℝ ∞ (fun z : StrongRayParameter => L q z) := by
    change ContDiff ℝ ∞ (⇑(L q))
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := StrongRayParameter)
      (F := Space3 →ᵇ ValueCoordinates) (L q)
  refine ⟨fun z => B + z.1 • W + ∑ q, L q z,
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (ContDiff.sum fun q _ => hL q), fun z x => ?_⟩
  have he := congrFun (strongRayValue_eq (A.lift t).2.1 hw (A.a t) z) x
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply] at he
  rw [he]
  simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sum_apply, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply, nativeAuxiliaryIncrement_slot]
  rfl

private theorem continuation_strongRay_rate_representative
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (i : RateIndex) :
    ∃ D : StrongRayParameter → RealL2, ContDiff ℝ ∞ D ∧ ∀ z,
      ⇑(D z) =ᵐ[volume] fun x =>
        (baseDensityRates units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) x).entry i := by
  have hy := (A.lift t).2.1
  have hf := freeMassRate_memLp hy i
  have hg := freeMassRate_memLp hw i
  have hA (l : AuxiliarySlot × Axis) :=
    (((A.lift t).2.2.2.2.2.1).regular _ (auxiliarySlot_mem (A.a t) l.1)).2.2 l.2
  let D₀ := hf.toLp _
  let D₁ := hg.toLp _
  let D₂ (l : AuxiliarySlot × Axis) : RealL2 := (hA l).toLp _
  let L (l : AuxiliarySlot × Axis) : StrongRayParameter →L[ℝ] RealL2 :=
    rateValue ∘L gradientRate l.2 ∘L dirichletForget (by decide : 2 ≤ 6) ∘L
      ContinuousLinearMap.proj l.1 ∘L ContinuousLinearMap.snd ℝ ℝ (AuxiliarySlot → ScalarCompletion 6)
  let T (l : AuxiliarySlot × Axis) (z : StrongRayParameter) : RealL2 :=
    rateGradientEntry l i • (D₂ l + L l z)
  have hT_cont (l : AuxiliarySlot × Axis) : ContDiff ℝ ∞ (fun z : StrongRayParameter => T l z) := by
    have hL : ContDiff ℝ ∞ (⇑(L l)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := StrongRayParameter) (F := RealL2) (L l)
    exact (contDiff_const.add hL).const_smul (rateGradientEntry l i)
  refine ⟨fun z => (D₀ + z.1 • D₁) + ∑ l, T l z,
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (ContDiff.sum fun l _ => hT_cont l), fun z => ?_⟩
  let b := nativeAuxiliaryIncrement z.2
  let y := A.y t + z.1 • w
  let a := strongRayAuxiliary (A.a t) z
  have hG (l : AuxiliarySlot × Axis) :
      ⇑(L l z) =ᵐ[volume] partialD (auxiliarySlot b l.1) l.2 := by
    rw [show auxiliarySlot b l.1 = ⇑(dirichletValue 4 (z.2 l.1)) from nativeAuxiliaryIncrement_slot _ _]
    exact gradientRate_ae l.2 (dirichletForget (by decide) (z.2 l.1))
  have hT (l : AuxiliarySlot × Axis) : ⇑(T l z) =ᵐ[volume] fun x =>
      rateGradientEntry l i * (partialD (auxiliarySlot (A.a t) l.1) l.2 x +
        partialD (auxiliarySlot b l.1) l.2 x) := by
    filter_upwards [Lp.coeFn_smul (rateGradientEntry l i) (D₂ l + L l z),
      Lp.coeFn_add (D₂ l) (L l z), (hA l).coeFn_toLp, hG l] with x h₁ h₂ h₃ h₄
    simp only [T, h₁, Pi.smul_apply, h₂, Pi.add_apply, D₂, h₃, h₄, smul_eq_mul]
  have hs := continuation_strongRay_auxiliary_dirichlet A t z
  have hdiff (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot (A.a t) q) :=
    (((A.lift t).2.2.2.2.2.1).regular _ (auxiliarySlot_mem (A.a t) q)).1 1 |>.differentiable one_ne_zero
  have hd (f : Function3) (hf : f ∈ auxFields a) : Differentiable ℝ f :=
    (hs f hf).1.differentiable (by decide)
  filter_upwards [Lp.coeFn_add (D₀ + z.1 • D₁) (∑ l, T l z), Lp.coeFn_add D₀ (z.1 • D₁),
    Lp.coeFn_smul z.1 D₁, hf.coeFn_toLp, hg.coeFn_toLp,
    Lp.coeFn_finsetSum Finset.univ (fun l => T l z), ae_all_iff.mpr hT] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change _ = (baseDensityRates units y a x).entry i
  simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, D₀, D₁, h₄, h₅, smul_eq_mul, h₆,
    Finset.sum_apply, h₇]
  rw [baseDensityRates_eq_free_add (fun n => x_add (hy n) (x_smul _ (hw n))) hd,
    freeMassRate_affine hy hw, congrFun (rateDirection_eq_sum a i) x, Finset.sum_apply]
  apply congrArg ((freeMassRate (A.y t) i x + z.1 * freeMassRate w i x) + ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [auxiliarySlot_strongRayAuxiliary]
  have hDb : Differentiable ℝ (auxiliarySlot b l.1) :=
    ((nativeAuxiliaryIncrement_dirichlet z.2 l.1).1).differentiable (by decide)
  change rateGradientEntry l i * (_ + _) = rateGradientEntry l i *
    partialD (auxiliarySlot (A.a t) l.1 + auxiliarySlot b l.1) l.2 x
  simp only [partialD]
  rw [fderiv_add (hdiff l.1 x) (hDb x)]
  rfl

/-- On one ball about the actual entrance the zero-source canonical action
is Cⁿ in the independent free ray and eight Dirichlet increments. -/
theorem continuation_strongRay_action_contDiff
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ r > (0 : ℝ), ContDiffOn ℝ n (fun z : StrongRayParameter =>
      Energy.action units (A.y t + z.1 • w) 0 (strongRayAuxiliary (A.a t) z)) (Metric.ball 0 r) := by
  classical
  obtain ⟨r₀,hr₀,m,M,hm,hM,hdet⟩ := continuationStrongRay_det_range A t w hw
  obtain ⟨r₁,hr₁,hfin⟩ := continuation_strongRay_action_finite A t w hw
  obtain ⟨r₂,hr₂,hmargin⟩ := continuation_strongRay_margins A t w hw
  obtain ⟨H,hH,hHref⟩ := continuation_strongRay_value_representative A t w hw
  choose D hD hDref using fun i => continuation_strongRay_rate_representative A t w hw i
  choose F hF hFref using fun i j => rateEntry_smooth_extension units i j hm hM
  let r := min r₀ (min r₁ r₂)
  let C (i j : RateIndex) (z : StrongRayParameter) : Space3 →ᵇ ℝ :=
    boundedComposition (F i j) ((hF i j 0).continuous) (H z)
  let L (i j : RateIndex) (z : StrongRayParameter) : Lp ℝ ∞ (volume : Measure Space3) :=
    (C i j z).memLp_top.toLp _
  let mult := ContinuousLinearMap.mul ℝ ℝ
  let T (i j : RateIndex) (z : StrongRayParameter) : ℝ :=
    mult.lpPairing volume 2 2 (mult.holderL volume ∞ 2 2 (L i j z) (D i z)) (D j z)
  have hC (i j : RateIndex) : ContDiff ℝ n (C i j) :=
    (boundedComposition_contDiff (hF i j) n).comp (hH.of_le (by simp))
  have hL (i j : RateIndex) : ContDiff ℝ n (L i j) :=
    (boundedFieldToLpTop.contDiff.comp (hC i j))
  have hT (i j : RateIndex) : ContDiff ℝ n (T i j) := by
    have hd (k : RateIndex) : ContDiff ℝ n (D k) := (hD k).of_le (by simp)
    have hm₁ := (mult.holderL volume ∞ 2 2).contDiff.comp (hL i j)
    have hm₂ := hm₁.clm_apply (hd i)
    exact ((mult.lpPairing volume 2 2).contDiff.comp hm₂).clm_apply (hd j)
  have hsum : ContDiff ℝ n (fun z : StrongRayParameter => ∑ i, ∑ j, T i j z) :=
    ContDiff.sum (s := Finset.univ) fun i _ => ContDiff.sum (s := Finset.univ) fun j _ => hT i j
  refine ⟨r,lt_min hr₀ (lt_min hr₁ hr₂),hsum.contDiffOn.congr ?_⟩
  intro z hz
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  let y := A.y t + z.1 • w
  let a := strongRayAuxiliary (A.a t) z
  let E (i j : RateIndex) (x : Space3) :=
    rateEntry units (baseDensityValues units y a x) i j *
      (baseDensityRates units y a x).entry i * (baseDensityRates units y a x).entry j
  have he (i j : RateIndex) (x : Space3) : C i j z x =
      rateEntry units (baseDensityValues units y a x) i j := by
    have h := hdet z (hz'.trans_le (min_le_left _ _)) x
    exact (congrArg (F i j) (hHref z x)).trans (hFref i j _ h.1 h.2)
  have hI (i j : RateIndex) : Integrable (E i j) := by
    simp only [E, ← he]
    exact integrable_bounded_coefficient ((Lp.memLp (D i z)).ae_eq (hDref i z))
      ((Lp.memLp (D j z)).ae_eq (hDref j z)) (C i j z).continuous (C i j z).norm_coe_le_norm
  have hEq (i j : RateIndex) : T i j z = ∫ x, E i j x := by
    dsimp only [T]
    rw [mult.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [mult.coeFn_holder (r := 2) (L i j z) (D i z),
      (C i j z).memLp_top.coeFn_toLp, hDref i z, hDref j z] with x h₁ h₂ h₃ h₄
    simp only [ContinuousLinearMap.holderL_apply_apply, h₁, mult, ContinuousLinearMap.mul_apply',
      L, h₂, h₃, h₄, E, he]
    rfl
  have hy : SmoothEnergy y := fun k => x_add ((A.lift t).2.1 k) (x_smul z.1 (hw k))
  have haux := continuation_strongRay_auxiliary_dirichlet A t z
  have hr := regularPoint_of_contDiff_two_fields hy (fun f hf => (haux f hf).1)
    (hmargin z (hz'.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hf := hfin z (hz'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  change Energy.action units y 0 a = ∑ i, ∑ j, T i j z
  calc
    Energy.action units y 0 a = ∫ x, ∑ i, ∑ j, E i j x := by
      rw [Energy.action_eq_first hr hf]
      apply integral_congr_ae
      exact .of_forall fun x => by
        change Hamiltonian.firstDensity units (Energy.data y) (Energy.potentials a)
          (Energy.multipliers a) x + Energy.source units y 0 a x = ∑ i, ∑ j, E i j x
        rw [Energy.source_off units y 0 a x rfl, add_zero, firstDensity_eq_ratePair,
          densityRatePair_expand]
        rfl
    _ = ∑ i, ∑ j, T i j z := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hI i j)]
      exact Finset.sum_congr rfl fun j _ => (hEq i j).symm

/-- The stationary entrance construction gives a genuine C⁴ reduced
canonical action on the same physical free ray. -/
theorem continuation_entrance_reduced_action
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t + s • w) 0
        (strongRayAuxiliary (A.a t) (s,Z s))) ∧
      ContDiffAt ℝ 4 (fun s : ℝ =>
        Energy.action units (A.y t + s • w) 0 (strongRayAuxiliary (A.a t) (s,Z s))) 0 := by
  obtain ⟨Z,hZ₀,hZ,hs,_,_⟩ := continuation_entrance_action_germ A t w hw
  obtain ⟨r,hr,hA⟩ := continuation_strongRay_action_contDiff A t w hw 4
  have hcurve : ContDiffAt ℝ 4 (fun s : ℝ => (s,Z s)) 0 := contDiffAt_id.prodMk hZ
  have hbase : (0,Z 0) ∈ Metric.ball (0 : StrongRayParameter) r := by
    rw [hZ₀]
    exact Metric.mem_ball_self hr
  have houter := hA.contDiffAt (Metric.isOpen_ball.mem_nhds hbase)
  refine ⟨Z,hZ₀,hZ,hs,?_⟩
  simpa only [Function.comp_def] using houter.comp 0 hcurve

end QG.Scalar.Geometry.Dirichlet
