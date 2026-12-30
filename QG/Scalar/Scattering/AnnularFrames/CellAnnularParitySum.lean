import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity

/-! Orthogonal recombination of the two physical scalar parities. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame

open private parityScalar from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : H ≃ₗᵢ[ℂ] H) (hT : Involutive T) (P : Bool → Submodule ℂ H)
  (hP : ∀ b v, v ∈ P b ↔ T v = parityScalar b • v)

/-- The usual orthogonal projection onto one scalar parity, with codomain restricted. -/
def signPart (b : Bool) : H →L[ℂ] P b :=
  ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ H + parityScalar b •
    T.toLinearIsometry.toContinuousLinearMap)).codRestrict (P b) (fun v => by
      apply (hP b _).mpr
      change T ((2 : ℂ)⁻¹ • (v + parityScalar b • T v)) =
        parityScalar b • ((2 : ℂ)⁻¹ • (v + parityScalar b • T v))
      rw [map_smul, map_add, map_smul, hT v]
      cases b <;> simp only [parityScalar, ite_true, Bool.false_eq_true, ite_false] <;> module)

theorem signPart_val (b : Bool) (v : H) :
    (signPart T hT P hP b v).val = (2 : ℂ)⁻¹ • (v + parityScalar b • T v) := rfl

private theorem signPart_sum (v : H) :
    (signPart T hT P hP true v).val + (signPart T hT P hP false v).val = v := by
  simp only [signPart_val, parityScalar, ite_true, Bool.false_eq_true, ite_false]
  module

include T hP in
private theorem signPart_inner_zero (v : P true) (w : P false) : ⟪v.val, w.val⟫_ℂ = 0 := by
  have h := T.inner_map_map v.val w.val
  rw [(hP true v.val).mp v.prop, (hP false w.val).mp w.prop] at h
  simp only [parityScalar, ite_true, Bool.false_eq_true, ite_false, neg_one_smul, one_smul, inner_neg_left] at h
  exact (neg_eq_self.mp h)

/-- Addition identifies the two orthogonal scalar parities with the original space. -/
def signSumEquiv : PiLp 2 (fun b : Bool => P b) ≃ₗᵢ[ℂ] H := by
  let S : PiLp 2 (fun b : Bool => P b) →ₗᵢ[ℂ] H :=
    { toFun := fun v => (v.ofLp true).val + (v.ofLp false).val
      map_add' := fun v w => by
        change (v.ofLp true).val + (w.ofLp true).val + ((v.ofLp false).val + (w.ofLp false).val) = _
        abel
      map_smul' := fun a v => by
        change a • (v.ofLp true).val + a • (v.ofLp false).val = _
        rw [RingHom.id_apply, smul_add]
      norm_map' := fun v => by
        let u := (v.ofLp true).val
        let w := (v.ofLp false).val
        change ‖u+w‖ = ‖v‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w
          (signPart_inner_zero T P hP (v.ofLp true) (v.ofLp false))
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
        change ‖u+w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
        simpa only [← pow_two] using h }
  exact LinearIsometryEquiv.ofSurjective S fun v =>
    ⟨WithLp.toLp 2 (fun b => signPart T hT P hP b v), signPart_sum T hT P hP v⟩

theorem signSumEquiv_symm_part (b : Bool) (v : H) :
    ((signSumEquiv T hT P hP).symm v).ofLp b = signPart T hT P hP b v := by
  have h : (signSumEquiv T hT P hP) (WithLp.toLp 2 (fun b => signPart T hT P hP b v)) = v :=
    signPart_sum T hT P hP v
  exact congrArg (fun q : PiLp 2 (fun b : Bool => P b) => q.ofLp b)
    ((signSumEquiv T hT P hP).symm_apply_eq.mpr h.symm)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private def signLpInclude (b : Bool) : Lp (P b) 2 μ →L[ℂ] Lp H 2 μ :=
  (P b).subtypeL.compLpL 2 μ

private theorem ae_signLpInclude (b : Bool) (f : Lp (P b) 2 μ) :
    ⇑(signLpInclude P μ b f) =ᵐ[μ] fun u => (f u).val :=
  (P b).subtypeL.coeFn_compLpL f

private theorem signLpInclude_norm (b : Bool) (f : Lp (P b) 2 μ) :
    ‖signLpInclude P μ b f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  exact (ae_signLpInclude P μ b f).mono fun u h => congrArg norm h

include T hP in
private theorem signLpInclude_inner_zero (v : Lp (P true) 2 μ) (w : Lp (P false) 2 μ) :
    ⟪signLpInclude P μ true v, signLpInclude P μ false w⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_signLpInclude P μ true v, ae_signLpInclude P μ false w] with u hv hw
  rw [hv, hw]
  exact signPart_inner_zero T P hP (v u) (w u)

/-- The direct sum of both parity L² spaces is the uncut range with full coefficients. -/
def signLpSumEquiv : PiLp 2 (fun b : Bool => Lp (P b) 2 μ) ≃ₗᵢ[ℂ] Lp H 2 μ := by
  let S : PiLp 2 (fun b : Bool => Lp (P b) 2 μ) →ₗᵢ[ℂ] Lp H 2 μ :=
    { toFun := fun v => signLpInclude P μ true (v.ofLp true) + signLpInclude P μ false (v.ofLp false)
      map_add' := fun v w => by
        change signLpInclude P μ true (v.ofLp true + w.ofLp true) +
          signLpInclude P μ false (v.ofLp false + w.ofLp false) = _
        simp only [map_add]
        abel
      map_smul' := fun a v => by
        change signLpInclude P μ true (a • v.ofLp true) + signLpInclude P μ false (a • v.ofLp false) = _
        simp only [RingHom.id_apply, map_smul, smul_add]
      norm_map' := fun v => by
        let u := signLpInclude P μ true (v.ofLp true)
        let w := signLpInclude P μ false (v.ofLp false)
        change ‖u+w‖ = ‖v‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w
          (signLpInclude_inner_zero T P hP μ (v.ofLp true) (v.ofLp false))
        simp only [← pow_two] at h
        rw [h, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
        exact congrArg₂ (fun a b : ℝ => a^2 + b^2)
          (signLpInclude_norm P μ true (v.ofLp true)) (signLpInclude_norm P μ false (v.ofLp false)) }
  refine LinearIsometryEquiv.ofSurjective S ?_
  intro f
  let g (b : Bool) := (signPart T hT P hP b).compLpL 2 μ f
  refine ⟨WithLp.toLp 2 g, ?_⟩
  apply Lp.ext
  change ⇑(signLpInclude P μ true (g true) + signLpInclude P μ false (g false)) =ᵐ[μ] f
  filter_upwards [Lp.coeFn_add (signLpInclude P μ true (g true)) (signLpInclude P μ false (g false)),
    ae_signLpInclude P μ true (g true), ae_signLpInclude P μ false (g false),
    (signPart T hT P hP true).coeFn_compLpL f, (signPart T hT P hP false).coeFn_compLpL f]
    with u ha hv hw hp hq
  rw [ha, Pi.add_apply, hv, hw, hp, hq]
  exact signPart_sum T hT P hP (f u)

theorem ae_signLpSumEquiv (f : PiLp 2 (fun b : Bool => Lp (P b) 2 μ)) :
    ∀ᵐ u ∂μ, signLpSumEquiv T hT P hP μ f u = (f.ofLp true u).val + (f.ofLp false u).val := by
  change ∀ᵐ u ∂μ, (signLpInclude P μ true (f.ofLp true) + signLpInclude P μ false (f.ofLp false)) u = _
  filter_upwards [Lp.coeFn_add (signLpInclude P μ true (f.ofLp true)) (signLpInclude P μ false (f.ofLp false)),
    ae_signLpInclude P μ true (f.ofLp true), ae_signLpInclude P μ false (f.ofLp false)] with u ha hv hw
  rw [ha, Pi.add_apply, hv, hw]

include hP in
/-- On a parity coefficient, multiplication by its sign agrees almost everywhere
with applying the original involution to its pointwise value. -/
theorem ae_signPart_smul (b : Bool) (f : Lp (P b) 2 μ) :
    ∀ᵐ u ∂μ, ((parityScalar b • f) u : H) = T (f u).val := by
  filter_upwards [Lp.coeFn_smul (parityScalar b) f] with u hu
  exact (congrArg Subtype.val hu).trans ((hP b _).mp (f u).prop).symm

end QG.Scalar.Scattering.AnnularFrame
