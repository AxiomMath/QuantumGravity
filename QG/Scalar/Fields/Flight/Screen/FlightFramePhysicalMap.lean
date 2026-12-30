import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
import QG.Scalar.Geometry.Dirichlet.Plancherel

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

open scoped ENNReal BoundedContinuousFunction

theorem flight_frame_physical_map :
    ∃ C : (Space3 →ᵇ ℝ) →L[ℝ] FourierLp →L[ℝ] FourierLp,
      ∀ (p : Space3 →ᵇ ℝ) (u : FourierLp), ∀ᵐ x ∂volume,
        (𝓕⁻ (C p u)) x = (p ((2*Real.pi) • x) : ℂ) * conj ((𝓕⁻ u) x) := by

  let w (p : Space3 →ᵇ ℝ) (x : Space3) : ℝ := p ((2 * Real.pi) • x)
  have hBound (p : Space3 →ᵇ ℝ) (x : Space3) : ‖w p x‖ ≤ ‖p‖ :=
    p.norm_coe_le_norm _
  have hMem (p : Space3 →ᵇ ℝ) : MemLp (w p) ∞ volume := by
    have hScale : Continuous (fun x : Space3 => (2 * Real.pi) • x) := by fun_prop
    have hc : Continuous (w p) := p.continuous.comp hScale
    exact memLp_top_of_bound hc.aestronglyMeasurable ‖p‖ (.of_forall (hBound p))
  let L : (Space3 →ᵇ ℝ) →ₗ[ℝ] Lp ℝ ∞ (volume : Measure Space3) :=
    { toFun := fun p => (hMem p).toLp (w p)
      map_add' := fun p q => by
        apply Lp.ext
        filter_upwards [(hMem (p+q)).coeFn_toLp, (hMem p).coeFn_toLp, (hMem q).coeFn_toLp,
          Lp.coeFn_add ((hMem p).toLp (w p)) ((hMem q).toLp (w q))]
          with x hpq hp hq hAdd
        rw [hpq, hAdd, Pi.add_apply, hp, hq]
        exact BoundedContinuousFunction.add_apply p q _
      map_smul' := fun a p => by
        apply Lp.ext
        filter_upwards [(hMem (a • p)).coeFn_toLp, (hMem p).coeFn_toLp,
          Lp.coeFn_smul a ((hMem p).toLp (w p))] with x hap hp hSmul
        rw [RingHom.id_apply, hap, hSmul, Pi.smul_apply, hp]
        exact BoundedContinuousFunction.smul_apply a p _ }
  let P := L.mkContinuous 1 (fun p => by
    change ‖(hMem p).toLp (w p)‖ ≤ 1 * ‖p‖
    rw [one_mul, Lp.norm_toLp, eLpNorm_exponent_top (hMem p).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (μ := volume) (.of_forall (hBound p)))).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg p)))
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  let forward : FourierLp →L[ℝ] FourierLp :=
    F.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let backward : FourierLp →L[ℝ] FourierLp :=
    F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let conjMap : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let J : FourierLp →L[ℝ] FourierLp := conjMap.compLpL 2 volume ∘L backward
  let mulMap := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  let M := mulMap.holderL (volume : Measure Space3) ∞ 2 2
  let C : (Space3 →ᵇ ℝ) →L[ℝ] FourierLp →L[ℝ] FourierLp :=
    (ContinuousLinearMap.compL ℝ FourierLp FourierLp FourierLp forward).comp
      (M.bilinearComp P J)
  refine ⟨C, fun p u => ?_⟩
  change ∀ᵐ x ∂volume, (F.symm (F (M (P p) (J u)))) x =
    (p ((2 * Real.pi) • x) : ℂ) * conj ((𝓕⁻ u) x)
  rw [F.symm_apply_apply]
  filter_upwards [mulMap.coeFn_holder (r := 2) (P p) (J u), (hMem p).coeFn_toLp,
    conjMap.coeFn_compLpL (𝓕⁻ u)] with x hMul hp hu
  change M (P p) (J u) x = mulMap (P p x) (J u x) at hMul
  rw [hMul]
  change (hMem p).toLp (w p) x • (conjMap.compLpL 2 volume (𝓕⁻ u)) x =
    (p ((2 * Real.pi) • x) : ℂ) * conj ((𝓕⁻ u) x)
  rw [hp, hu]
  exact Complex.real_smul

end QG.Scalar.Fields
