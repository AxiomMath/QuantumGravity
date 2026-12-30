import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationField

/-! A tested mean value on the actual chord of two energy
centres. The middle point can depend on the output test. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

private theorem gradient_chord {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {G : H → ℝ} (hG : ContDiff ℝ ∞ G) (x y v : H) :
    ∃ t ∈ Ioo (0:ℝ) 1, (fderiv ℝ G x - fderiv ℝ G y) v =
      fderiv ℝ (fderiv ℝ G) (t • x + (1-t) • y) (x-y) v := by
  let a (t : ℝ) := t • x + (1-t) • y
  let f (z : H) := fderiv ℝ G z v
  have hf : ContDiff ℝ ∞ f := (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have ha (t : ℝ) : HasDerivAt a (x-y) t := by
    simpa only [a,one_smul, neg_smul, sub_eq_add_neg] using
      (((hasDerivAt_id' t).smul_const x).fun_add (((hasDerivAt_id' t).const_sub 1).smul_const y))
  have hd (t : ℝ) : HasDerivAt (f ∘ a) (fderiv ℝ f (a t) (x-y)) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (ha t)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (f ∘ a) _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn (fun t _ => hd t)
  simp only [Function.comp_apply,a,one_smul,sub_self,zero_smul,add_zero,sub_zero,zero_add,
    div_one] at h
  refine ⟨t,ht,h.symm.trans ?_⟩
  exact orbit_second_apply hG _ v (x-y)

theorem orbit_point_sub {x y : Amp} (hx : Amplitude x) (hy : Amplitude y) :
    orbitPoint (amplitude_sub hx hy) = orbitPoint hx - orbitPoint hy :=
  Subtype.ext (ampLp_sub hx hy)

namespace OrbitBank

theorem chord (S : OrbitBank) (c : Constants) {x y : Amp}
    (hx : Amplitude x) (hy : Amplitude y) (v : E) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      (fderiv ℝ (S.energy c) (orbitPoint hx) - fderiv ℝ (S.energy c) (orbitPoint hy)) v =
        fderiv ℝ (fderiv ℝ (S.energy c))
          (orbitPoint (amplitude_add (Fields.line_valid hx t) (Fields.line_valid hy (1-t))))
          (orbitPoint (amplitude_sub hx hy)) v := by
  obtain ⟨t,ht,h⟩ := gradient_chord (S.smooth c) (orbitPoint hx) (orbitPoint hy) v
  refine ⟨t,ht,?_⟩
  rw [orbit_point_add (Fields.line_valid hx t) (Fields.line_valid hy (1-t)),
    orbit_point_smul _ hx (Fields.line_valid hx t),orbit_point_smul _ hy (Fields.line_valid hy (1-t)),
    orbit_point_sub hx hy]
  exact h

end OrbitBank

end QG.Scalar.Dynamics.Einstein
