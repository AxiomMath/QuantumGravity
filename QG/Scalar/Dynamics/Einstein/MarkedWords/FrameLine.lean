import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
import QG.Scalar.Fields.Returns.Closing.RareReturnWord
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Spectral.SparseDisplacement

/-! A centred physical Stone line pulled through a fixed unitary frame. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open Barriers (hasDerivAt_cis norm_cis)
open private pullOp_adjoint from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
open private fieldLine_zero fieldLine_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The physical kick pulled through the frame, with its centering phase. -/
def responseFrameLine (w : Field x) (U : Unitary x.H x.H) (g : Amp) (a t : ℝ) : Op x.H :=
  cis (-(t * a)) • pullOp U (unitaryOp (w.W (t • g)))

/-- The centred line starts at the identity, reverses by taking the adjoint,
and acts isometrically and strongly continuously on every vector. -/
theorem response_frame_line (w : Field x) (U : Unitary x.H x.H) {g : Amp}
    (hg : Amplitude g) (a : ℝ) :
    let A := responseFrameLine w U g a
    A 0 = 1 ∧ (∀ t, (A t).adjoint = A (-t)) ∧
      (∀ t v, ‖A t v‖ = ‖v‖) ∧ (∀ v, Continuous (fun t => A t v)) := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change cis (-(0 * a)) • U.symm (w.W ((0 : ℝ) • g) (U v)) = v
    rw [fieldLine_zero w hg, U.symm_apply_apply]
    simp [cis]
  · intro t
    have hphase : star (cis (-(t * a))) = cis (-(-t * a)) := by
      change conj (cis (-(t * a))) = cis (-(-t * a))
      simp [cis, ← Complex.exp_conj, mul_neg]
    change (responseFrameLine w U g a t).adjoint = responseFrameLine w U g a (-t)
    rw [responseFrameLine, ← ContinuousLinearMap.star_eq_adjoint, star_smul, hphase,
      ContinuousLinearMap.star_eq_adjoint, pullOp_adjoint,
      ← field_unitaryOp_neg w (line_valid hg t), ← neg_smul]
    rfl
  · intro t v
    change ‖cis (-(t * a)) • U.symm (w.W (t • g) (U v))‖ = ‖v‖
    simp only [norm_smul, norm_cis, one_mul, LinearIsometryEquiv.norm_map]
  · intro v
    change Continuous (fun t : ℝ => cis (-(t * a)) • U.symm (w.W (t • g) (U v)))
    have hphase : Continuous (fun t : ℝ => cis (-(t * a))) := by
      unfold cis
      fun_prop
    exact hphase.smul (U.symm.continuous.comp (fieldLine_continuous w hg (U v)))

/-- On the physical generator graph the derivative is the pulled-back
Stone generator minus the scalar used to centre the line. -/
theorem response_frame_line_deriv (w : Field x) (U : Unitary x.H x.H) {g : Amp}
    (hg : Amplitude g) (a : ℝ) {v k : x.H.E}
    (h : Graph (w.Φ g).operator (U v) k) (t : ℝ) :
    let A := responseFrameLine w U g a
    HasDerivAt (fun s => A s v) (A t (Complex.I • (U.symm k - (a : ℂ) • v))) t := by
  have harg (s : ℝ) : -a * s = -(s * a) := by ring
  have hphase : HasDerivAt (fun s => cis (-(s * a)))
      (Complex.I * (-(a : ℂ)) * cis (-(t * a))) t := by
    simpa only [harg, Complex.ofReal_neg] using hasDerivAt_cis (-a) t
  have hW := ((unitaryOp U.symm).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (stoneAlong (w.physical g hg) h t).2
  change HasDerivAt (fun s => U.symm (w.W (s • g) (U v)))
    (U.symm (Complex.I • w.W (t • g) k)) t at hW
  change HasDerivAt (fun s => cis (-(s * a)) • U.symm (w.W (s • g) (U v)))
    (cis (-(t * a)) • U.symm (w.W (t • g) (U (Complex.I • (U.symm k - (a : ℂ) • v))))) t
  convert hphase.smul hW using 1
  simp only [map_smul, map_sub, U.apply_symm_apply, smul_sub, smul_smul]
  module

end QG.Scalar.Fields
