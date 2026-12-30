import QG.Boson.PlaneSquare
import QG.Boson.Basis
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! A fixed square-integrable plane kernel gives a real white Riesz row. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Module
set_option synthInstance.maxSize 2048
open private tensor tensor_mem tensor_sq spinTriple_reparam spinTriple_inner_of_firstLeg
  from QG.Boson.PlaneSquare

private theorem spinTriple_integrable_of_firstLeg (a b d : Component)
    {K : Shell 3 → ℂ} {f g h : Amp} (hm : MemLp (firstLeg a K f) 2 volume)
    (hg : Amplitude g) (hh : Amplitude h) :
    Integrable (spinTriple a b d K f g h) := by
  have hp : MeasurePreserving (fun p : Space3 × Space3 => (p.2, -p.1 - p.2)) volume volume :=
    plane_pair 1 2 (by decide)
  rw [spinTriple_reparam]
  exact hp.integrable_comp_of_integrable (hm.integrable_mul (tensor_mem (hg.1 b) (hh.1 d)))

private theorem realRiesz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Φ : E →L[ℝ] ℝ) : ∃ u : E, ∀ v : E, ⟪v, u⟫_ℝ = Φ v := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm Φ, fun v => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Riesz representer of a spin kernel with one fixed input and one fixed
outgoing white mode. The second leg is the variable in the pairing. -/
theorem spinPlaneRow_exists (a b d : Component)
    {K : Shell 3 → ℂ} {f h : Amp} (hm : MemLp (firstLeg a K f) 2 volume)
    (hh : Amplitude h) :
    ∃ u : realFrameSpace, ∀ v : realFrameSpace,
      ⟪v, u⟫_ℝ = (∫ p, spinTriple a b d K f (frameRep v) h p).re := by
  let S (v : realFrameSpace) := ∫ p, spinTriple a b d K f (frameRep v) h p
  have hb (v : realFrameSpace) : Integrable (spinTriple a b d K f (frameRep v) h) :=
    spinTriple_integrable_of_firstLeg a b d hm (frameRep_real v).1 hh
  have hAdd (v w : realFrameSpace) : S (v + w) = S v + S w := by
    change (∫ p, spinTriple a b d K f (frameRep (v + w)) h p) = S v + S w
    rw [integral_congr_ae (spinTriple_congr _ _ _ _ EventuallyEq.rfl
      ((frameRep_add v w).mono fun p hp => congrFun hp b) EventuallyEq.rfl)]
    have hEq (p : Space3 × Space3) : spinTriple a b d K f (frameRep v + frameRep w) h p =
        spinTriple a b d K f (frameRep v) h p + spinTriple a b d K f (frameRep w) h p := by
      simp only [spinTriple, Pi.add_apply, mul_add, add_mul]
    simp_rw [hEq]
    exact integral_add (hb v) (hb w)
  have hSmul (r : ℝ) (v : realFrameSpace) : S (r • v) = (r : ℂ) * S v := by
    change (∫ p, spinTriple a b d K f (frameRep (r • v : realFrameSpace)) h p) = _
    rw [integral_congr_ae (spinTriple_congr _ _ _ _ EventuallyEq.rfl
      ((frameRep_real_smul r v).mono fun p hp => congrFun hp b) EventuallyEq.rfl)]
    change (∫ p, spinTriple a b d K f ((r : ℂ) • frameRep v) h p) = _
    have hEq (p : Space3 × Space3) : spinTriple a b d K f ((r : ℂ) • frameRep v) h p =
        (r : ℂ) * spinTriple a b d K f (frameRep v) h p := by
      simp only [spinTriple, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hEq]
    exact integral_const_mul (r : ℂ) _
  let Λ : realFrameSpace →ₗ[ℝ] ℝ :=
    { toFun v := (S v).re
      map_add' v w := by change (S (v + w)).re = _; rw [hAdd, Complex.add_re]
      map_smul' r v := by
        change (S (r • v)).re = r * (S v).re
        rw [hSmul, Complex.mul_re]
        simp }
  let W := sqRep volume (star (firstLeg a K f))
  have hbound (v : realFrameSpace) :
      ‖Λ v‖ ≤ (‖W‖ * normAmp h) * ‖v‖ := by
    have hv := (frameRep_real v).1
    have hV : normAmp (frameRep v) = ‖v‖ := by
      rw [normAmp, realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hTensor :
        ‖sqRep volume (tensor (fun k => frameRep v k b) (fun k => h k d))‖ ≤
          ‖v‖ * normAmp h := by
      rw [← Real.sqrt_sq (norm_nonneg (sqRep volume _)), sqNorm (tensor_mem (hv.1 b) (hh.1 d)),
        tensor_sq, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      simpa only [← hV] using mul_le_mul
        (Real.sqrt_le_sqrt (component_sq_le b hv) |>.trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
        (Real.sqrt_le_sqrt (component_sq_le d hh) |>.trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      ‖Λ v‖ ≤ ‖S v‖ := Complex.abs_re_le_norm _
      _ ≤ ‖W‖ * (‖v‖ * normAmp h) := by
        rw [show S v = _ from spinTriple_inner_of_firstLeg a b d hm hv hh]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hTensor (norm_nonneg _))
      _ = _ := by ring
  let Φ : StrongDual ℝ realFrameSpace := Λ.mkContinuous _ hbound
  exact realRiesz Φ

end QG.Scalar.Laboratory
