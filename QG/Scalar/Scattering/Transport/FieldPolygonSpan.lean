import QG.Canonical.BlackHoles.EmissionSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! A common finite radial span for the polygon slots at each fixed shape. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {b : Radius} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape} {p : Packed s}
  {price : Body.Calibration b} {initial : ℕ} {τ C : ℝ}
  {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H}

private def fieldPolygonDate : Arm → Option ℕ
  | .live _ => none
  | .spent _ t => t

private def fieldPolygonConj (rev : Bool) (a : ℂ) : ℂ :=
  if rev then conj a else a

private def fieldPolygonRadialGenerator (A : Chart s μ shape) (p : Packed s) (d : Mesh s)
    (y : Shape41) : (Fin p.bins ⊕ Fin p.n) × Bool → ℝ → ℂ
  | (.inl i, rev), ζ => fieldPolygonConj rev (p.pulse i ζ)
  | (.inr j, rev), ζ =>
    let y' := if rev then A.mirror y else y
    fieldPolygonConj rev (clockLeave d (fieldPolygonDate (A.armAt y')) ζ * p.key j ζ)

/-- The resident pulses and the dated key factors in both time orientations
span the radial sections for every copy depth. -/
def fieldPolygonSpan (_D : EmissionSpace.Copies price initial τ C d M IZ) (y : Shape41) :
    Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (Set.range (fieldPolygonRadialGenerator A p d y))

instance fieldPolygonSpan_finiteDimensional
    (D : EmissionSpace.Copies price initial τ C d M IZ) (y : Shape41) :
    FiniteDimensional ℂ (fieldPolygonSpan D y) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- A live slot uses only the common packing pulses. For a departed slot to
be nonzero its date must match the arm at the shape read in that orientation. -/
theorem fieldPolygonSpan_signed_mem (D : EmissionSpace.Copies price initial τ C d M IZ)
    (y : Shape41) (k : ℕ) (z : QG.ScalarModel.BH.IdleLaw.Slot) (e : PartnerFrame.Signs)
    (j : Fin p.n) (rev : Bool) :
    (fun ζ => EmissionSpace.signed (D.shapes k) d z e j rev ζ y) ∈ fieldPolygonSpan D y := by
  let y' := if rev then A.mirror y else y
  have hGenerator (i : (Fin p.bins ⊕ Fin p.n) × Bool) :
      fieldPolygonRadialGenerator A p d y i ∈ fieldPolygonSpan D y :=
    Submodule.subset_span (Set.mem_range_self i)
  have hSigned : (fun ζ => EmissionSpace.signed (D.shapes k) d z e j rev ζ y) =
      fun ζ => fieldPolygonConj rev (EmissionRadial.slotWave (D.shapes k) d z e j ζ y') := by
    funext ζ
    cases rev <;> rfl
  rw [hSigned]
  cases z with
  | resident axis tag number =>
    let coeff (i : Fin p.bins) (l : Fin (p.size i)) :=
      fieldPolygonConj rev (waveGram (p.v i l) (p.key j) * (D.shapes k).live axis e i l y')
    have hExpand :
        (fun ζ => fieldPolygonConj rev
          (EmissionRadial.slotWave (D.shapes k) d (.resident axis tag number) e j ζ y')) =
          ∑ i, ∑ l, coeff i l • fieldPolygonRadialGenerator A p d y (.inl i,rev) := by
      funext ζ
      cases rev <;>
        simp only [EmissionRadial.slotWave, Shapes.liveWave, coeff, fieldPolygonRadialGenerator,
          fieldPolygonConj, Bool.false_eq_true, ite_false, ite_true, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, map_sum, map_mul] <;>
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ac_rfl))
    rw [hExpand]
    exact (fieldPolygonSpan D y).sum_mem fun i _ =>
      (fieldPolygonSpan D y).sum_mem fun l _ => (fieldPolygonSpan D y).smul_mem _ (hGenerator _)
  | departed axis t =>
    by_cases hZero : (D.shapes k).spent axis e t y' = 0
    · have hEq : (fun ζ => fieldPolygonConj rev
          (EmissionRadial.slotWave (D.shapes k) d (.departed axis t) e j ζ y')) = 0 := by
        funext ζ
        cases rev <;> simp [EmissionRadial.slotWave, fieldPolygonConj, hZero]
      rw [hEq]
      exact (fieldPolygonSpan D y).zero_mem
    · have hArm := ((D.shapes k).spentLaw axis e t).2.2.2 y' (subset_tsupport _ hZero) |>.1
      have hDate : fieldPolygonDate (A.armAt y') = t := by rw [hArm]; rfl
      have hExpand :
          (fun ζ => fieldPolygonConj rev
            (EmissionRadial.slotWave (D.shapes k) d (.departed axis t) e j ζ y')) =
          fieldPolygonConj rev ((D.shapes k).spent axis e t y') •
            fieldPolygonRadialGenerator A p d y (.inr j,rev) := by
        funext ζ
        change fieldPolygonConj rev (clockLeave d t ζ * p.key j ζ * (D.shapes k).spent axis e t y') =
          fieldPolygonConj rev ((D.shapes k).spent axis e t y') *
            fieldPolygonConj rev (clockLeave d (fieldPolygonDate (A.armAt y')) ζ * p.key j ζ)
        rw [hDate]
        cases rev <;> simp [fieldPolygonConj, map_mul, mul_assoc, mul_comm]
      rw [hExpand]
      exact (fieldPolygonSpan D y).smul_mem _ (hGenerator _)

private theorem fieldPolygonIntegral_measurable (ν : Measure ℝ) [SFinite ν] (w : ℝ → ℂ) :
    Measurable (fun ζ : ℝ => ∫ v, cis (-v * ζ) * w v ∂ν) := by
  have hPhase : Measurable (fun z : ℝ × ℝ => cis (-z.2 * z.1)) := by
    unfold cis
    fun_prop
  by_cases hw : AEStronglyMeasurable w ν
  · have hMeas : Measurable (fun z : ℝ × ℝ => cis (-z.2 * z.1) * (hw.mk w) z.2) :=
      hPhase.mul (hw.stronglyMeasurable_mk.measurable.comp measurable_snd)
    have hEq : (fun ζ : ℝ => ∫ v, cis (-v * ζ) * w v ∂ν) =
        fun ζ : ℝ => ∫ v, cis (-v * ζ) * (hw.mk w) v ∂ν := by
      funext ζ
      exact integral_congr_ae (hw.ae_eq_mk.mono fun v hv => congrArg (cis (-v * ζ) * ·) hv)
    rw [hEq]
    exact hMeas.stronglyMeasurable.integral_prod_right'.measurable
  · have hZero (ζ : ℝ) : (∫ v, cis (-v * ζ) * w v ∂ν) = 0 := by
      apply integral_undef
      intro hInt
      have hInv : Measurable (fun v : ℝ => (cis (-v * ζ))⁻¹) :=
        (hPhase.comp (measurable_const.prodMk measurable_id)).inv
      apply hw
      refine (hInv.aestronglyMeasurable.mul hInt.aestronglyMeasurable).congr <|
        Eventually.of_forall fun v => ?_
      change (cis (-v * ζ))⁻¹ * (cis (-v * ζ) * w v) = w v
      have hNonzero : cis (-v * ζ) ≠ 0 := Complex.exp_ne_zero _
      rw [← mul_assoc, inv_mul_cancel₀ hNonzero, one_mul]
    simp only [hZero]
    exact measurable_const

private theorem fieldPolygonKey_aemeasurable (p : Packed s) (j : Fin p.n) :
    AEMeasurable (p.key j) volume := by
  let w := Driven.Bplus (fun h => p.χ (h / reserve s) * p.key j h)
  have hRadial : Measurable (radialCap s p.χ (p.key j)) := by
    have hCut := (p.window.1 0).continuous.measurable.comp (measurable_id.div_const (reserve s))
    have hFourier : Measurable (fun ζ : ℝ => (∫ v in -(r s.1^4)..r s.1^4, cis (-v * ζ) * w v)) := by
      unfold intervalIntegral
      exact (fieldPolygonIntegral_measurable _ w).sub (fieldPolygonIntegral_measurable _ w)
    exact hCut.complex_ofReal.mul (hFourier.div_const _)
  obtain ⟨θ, hθ, hKey⟩ := p.cutoff j
  have hPos : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine ((measurable_const (a := (θ : ℂ)⁻¹)).mul hRadial).aemeasurable.congr ?_
  filter_upwards [hKey] with ζ hζ
  change (θ : ℂ)⁻¹ * radialCap s p.χ (p.key j) ζ = p.key j ζ
  change radialCap s p.χ (p.key j) ζ = (θ : ℂ) * p.key j ζ at hζ
  rw [hζ, ← mul_assoc, inv_mul_cancel₀ hPos, one_mul]

private theorem fieldPolygonSigned_aemeasurable (S : Shapes A p) (d : Mesh s)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (e : PartnerFrame.Signs) (j : Fin p.n) (rev : Bool) :
    AEMeasurable (Function.uncurry (EmissionSpace.signed S d z e j rev))
      ((volume : Measure ℝ).prod (volume : Measure Shape41)) := by
  have hSlot (Y : Shape41 → Shape41) (hY : Measurable Y) :
      AEMeasurable (fun a : ℝ × Shape41 => EmissionRadial.slotWave S d z e j a.1 (Y a.2))
        ((volume : Measure ℝ).prod (volume : Measure Shape41)) := by
    cases z with
    | resident axis tag number =>
      simp only [EmissionRadial.slotWave, Shapes.liveWave]
      apply Finset.aemeasurable_fun_sum
      intro i _
      apply Finset.aemeasurable_fun_sum
      intro l _
      have hPulse : Measurable (fun a : ℝ × Shape41 => p.pulse i a.1) :=
        ((p.middle i).1.1.1 0).continuous.measurable.comp measurable_fst
      have hShape : Measurable (fun a : ℝ × Shape41 => S.live axis e i l (Y a.2)) :=
        ((S.liveLaw axis e i l).1 0).continuous.measurable.comp (hY.comp measurable_snd)
      exact ((measurable_const.mul hPulse).mul hShape).aemeasurable
    | departed axis date =>
      have hPhase : Measurable (clockLeave d date) := by
        unfold clockLeave cis
        fun_prop
      simp only [EmissionRadial.slotWave]
      exact (((hPhase.comp measurable_fst).aemeasurable.mul
        (fieldPolygonKey_aemeasurable p j).comp_fst).mul
        (((S.spentLaw axis e date).1 0).continuous.measurable.comp (hY.comp measurable_snd)).aemeasurable)
  cases rev
  · exact hSlot id measurable_id
  · exact Complex.continuous_conj.measurable.comp_aemeasurable (hSlot _ A.mirrorVolume.measurable)

/-- The slot range has a jointly a.e. measurable representative with sections
in the common span at every shape. The original iterated a.e. order is retained. -/
theorem fieldPolygonSpan_inRange (D : EmissionSpace.Copies price initial τ C d M IZ)
    {k : ℕ} {z : QG.ScalarModel.BH.IdleLaw.Slot} {f : ℝ → Shape41 → ℂ}
    (hf : EmissionRadial.InRange (D.shapes k) d z f) :
    ∃ h : ℝ → Shape41 → ℂ,
      (∀ y, (fun ζ => h ζ y) ∈ fieldPolygonSpan D y) ∧
      (∀ᵐ ζ : ℝ ∂volume, ∀ᵐ y : Shape41 ∂volume, h ζ y = f ζ y) ∧
      AEMeasurable (Function.uncurry h) ((volume : Measure ℝ).prod (volume : Measure Shape41)) := by
  obtain ⟨a, b, hf⟩ := hf
  let h (ζ : ℝ) (y : Shape41) :=
    (∑ i, a i * EmissionSpace.signed (D.shapes k) d z i.1 i.2 false ζ y) +
      ∑ i, b i * EmissionSpace.signed (D.shapes k) d z i.1 i.2 true ζ y
  refine ⟨h, fun y => ?_, ?_, ?_⟩
  · have hEq : (fun ζ => h ζ y) =
        (∑ i, a i • fun ζ => EmissionSpace.signed (D.shapes k) d z i.1 i.2 false ζ y) +
          ∑ i, b i • fun ζ => EmissionSpace.signed (D.shapes k) d z i.1 i.2 true ζ y := by
      funext ζ
      simp only [h, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEq]
    exact (fieldPolygonSpan D y).add_mem
      ((fieldPolygonSpan D y).sum_mem fun i _ =>
        (fieldPolygonSpan D y).smul_mem _ (fieldPolygonSpan_signed_mem D y k z i.1 i.2 false))
      ((fieldPolygonSpan D y).sum_mem fun i _ =>
        (fieldPolygonSpan D y).smul_mem _ (fieldPolygonSpan_signed_mem D y k z i.1 i.2 true))
  · exact hf.mono fun ζ hζ => hζ.mono fun y hy => hy.symm
  · exact (Finset.aemeasurable_fun_sum _ fun i _ => aemeasurable_const.mul
      (fieldPolygonSigned_aemeasurable (D.shapes k) d z i.1 i.2 false)).add
      (Finset.aemeasurable_fun_sum _ fun i _ => aemeasurable_const.mul
        (fieldPolygonSigned_aemeasurable (D.shapes k) d z i.1 i.2 true))

end QG.Scalar.Scattering
