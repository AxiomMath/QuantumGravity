import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Agreement of the interaction construction with bounded operator exponentiation. -/

noncomputable section

open NormedSpace
open scoped ComplexConjugate

namespace QG.Scalar.Scattering.BoundedInteraction.Group
open ScalarModel StrongVolterra

variable {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem signedExp_add (A : Op H) (s t : ℝ) (v : H.E) :
    exp (s • (Complex.I • A)) (exp (t • (Complex.I • A)) v) =
      exp ((s+t) • (Complex.I • A)) v := by
  rw [add_smul, exp_add_of_commute (((Commute.refl (Complex.I • A)).smul_left s).smul_right t)]
  rfl

private def exponentialIsometry (A : Op H) (hA : IsSelfAdjoint A) (t : ℝ) : Iso H H where
  toFun v := exp (t • (Complex.I • A)) v
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' v := by
    have hskew : t • (Complex.I • A) ∈ skewAdjoint (Op H) := by
      rw [skewAdjoint.mem_iff, star_smul, star_smul, hA.star_eq]
      simp [Complex.conj_I]
    exact ((exp (t • (Complex.I • A))).norm_map_iff_adjoint_comp_self.mpr
      (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hskew)).1) v

/-- Positive Stone sign for the unitary group of a bounded self-adjoint operator. -/
def exponentialGroup (A : Op H) (hA : IsSelfAdjoint A) : Group H where
  U t := LinearIsometryEquiv.ofSurjective (exponentialIsometry A hA t) fun v =>
    ⟨exp ((-t) • (Complex.I • A)) v, by
      change exp (t • (Complex.I • A)) (exp ((-t) • (Complex.I • A)) v) = v
      rw [signedExp_add, add_neg_cancel, zero_smul, exp_zero, one_apply_eq_self]⟩
  add := signedExp_add A
  continuous v := (NormedSpace.exp_continuous.comp
    (continuous_id.smul continuous_const)).clm_apply continuous_const

theorem exponentialGroup_apply (A : Op H) (hA : IsSelfAdjoint A) (t : ℝ) (v : H.E) :
    (exponentialGroup A hA).U t v = exp (t • (Complex.I • A)) v := rfl

private theorem exponential_hasDerivAt (A : Op H) (v : H.E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • (Complex.I • A)) v)
      (Complex.I • A (exp (t • (Complex.I • A)) v)) t := by
  have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • A) t
  have he := ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, mul_apply_eq_comp, smul_apply] using he

private theorem derivative_of_zero (G : Group H) (K : Op H)
    (h0 : ∀ v, HasDerivAt (fun r => G.U r v) (K v) 0) (t : ℝ) (v : H.E) :
    HasDerivAt (fun r => G.U r v) (K (G.U t v)) t := by
  have hd := HasDerivAt.scomp_of_eq t (h0 (G.U t v)) ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simpa only [Function.comp_def, id_eq, one_smul, G.add, sub_add_cancel] using hd

/-- For bounded generators the strong interaction evolution is exactly the
exponential of the sum, including at negative times. -/
theorem orbit_exponentialGroup (A B : Op H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (t : ℝ) (v : H.E) :
    (exponentialGroup A hA).orbit B t v = exp (t • (Complex.I • (A+B))) v := by
  let G := exponentialGroup A hA
  let W := G.perturb B hB
  let K : Op H := Complex.I • (A+B)
  let C : Coefficient H := ⟨fun _ => K, ‖K‖₊, fun _ => le_rfl, fun _ => continuous_const⟩
  have h0 (w : H.E) : HasDerivAt (fun r => W.U r w) (K w) 0 := by
    change HasDerivAt (fun r => G.orbit B r w) (Complex.I • ((A+B) w)) 0
    apply (G.orbit_hasDerivAt_zero_iff B w ((A+B) w)).mpr
    rw [add_apply, add_sub_cancel_right]
    change HasDerivAt (fun r : ℝ => exp (r • (Complex.I • A)) w) (Complex.I • A w) 0
    simpa only [zero_smul, exp_zero, one_apply_eq_self] using
      exponential_hasDerivAt A w 0
  have he := C.solution_unique (t₀ := 0) (W.derivative_of_zero K h0 (v := v))
    (fun r => exponential_hasDerivAt (A+B) v r) (by
      rw [W.zero, zero_smul, exp_zero, one_apply_eq_self])
  exact congrFun he t

end QG.Scalar.Scattering.BoundedInteraction.Group
