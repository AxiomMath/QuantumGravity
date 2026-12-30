import QG.Scalar.Scattering.Products.MarkLineMotion
import QG.Scalar.Scattering.Products.MarkCutBound
import QG.Scalar.Scattering.Products.MarkComplexMotion
import QG.Scalar.Scattering.Products.MarkLineRotation
import QG.Scalar.Scattering.Radial.RadialMotionProduct

/-! Continuity and equivariance of the cut mark and the assigned spectral product. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private RadialMotion.of_equivariant from QG.Scalar.Scattering.Radial.RadialMotionProduct

variable {c : Constants} {x : Realized c}

theorem cutMark_extend (p : Packets x) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) (z : ℕ → Amp) (y : Amp)
    (h : L2Limit atTop z y) :
    Tendsto (fun i => x.J (cutMark (lateShear c) S B j (z i))) atTop
      (𝓝 (x.J (cutMark (lateShear c) S B j y))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun i => (17/16 : ℝ) * normAmp (z i - y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.2.2.const_mul (17/16 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [h.2.1] with i hi
  have hsub : cutMark (lateShear c) S B j (z i - y) =
      cutMark (lateShear c) S B j (z i) - cutMark (lateShear c) S B j y := by
    simpa only [neg_one_smul, sub_eq_neg_add] using
      cutMark_linear (lateShear c) S B j y (z i) h.1 hi (-1)
  rw [x.J.isometry.dist_eq, dist_eq_norm, ← hsub]
  exact cutMark_norm p S B hF j (amplitude_sub hi h.1)

theorem cutMark_motion (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (M : RadialMotion) (j : MarkKind)
    {g : Amp} (hg : Amplitude g) :
    M.act x (cutMark A S B j g) = cutMark A S B j (M.label g) := by
  refine markComplex_motion M (cutLine A S B) (cutLine_linear A S B)
    (cutLine_congr A S B) ?_ j hg
  have hd (f : Amp) (hf : Amplitude f) :
      HasDerivAt (fun t : ℝ => A.W S B (t • f) S.vac) (cutLine A S B f) 0 :=
    (cutLine_spec A S B hf).1
  cases M with
  | sign => exact markLine_sign A S B hx _ hd
  | mate => exact markLine_mate A S B hx _ hd
  | spatial y => exact markLine_space A S B hx _ hd y
  | rotate R hR =>
    have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
    exact fun f hf => cutLine_rotation A R hR S B hF hf

theorem spectralProduct_motion {f : Factors x} (ha : Assigned x f) (M : RadialMotion)
    (v : x.H.E) : M.act x (x.energyMap (x.J v)) = x.energyMap (x.J (M.act x v)) := by
  have hcomm (T : Unitary x.H x.H) (hT : T ∈ [f.particle, f.radial, f.regular, f.placement,
      f.binding, f.clockRotation, f.occupied, f.emission]) (u : x.H.E) :
      M.act x (T u) = T (M.act x u) :=
    (RadialMotion.of_equivariant M (f.symmetries T hT) u).symm
  have hclock (u : x.H.E) : M.act x (f.clockRotation.symm u) = f.clockRotation.symm (M.act x u) := by
    apply f.clockRotation.injective
    rw [← hcomm f.clockRotation (by simp), LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [ha.1, ha.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hcomm f.radial (by simp), hcomm f.regular (by simp), hcomm f.placement (by simp),
    hcomm f.binding (by simp), hclock, hcomm f.occupied (by simp), hcomm f.emission (by simp)]

end QG.Scalar.Scattering
