import QG.Boson.Shear

/-! The white polarization gives the primitive also for shifted amplitudes. All evaluations
on the momentum plane respect L² classes. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Boson
open ScalarModel

variable {c : Constants} {cut : ShearCut} {f g : Amp}

theorem cutDensity_congr (c : Constants) (cut : ShearCut) (he : f =ᵐ[volume] g) :
    cutDensity c cut f =ᵐ[volume] cutDensity c cut g := by
  have h : ∀ᵐ p ∂volume, ∀ i, f (planeTriple p i) = g (planeTriple p i) :=
    ae_all_iff.mpr (plane_leg_congr he)
  filter_upwards [h] with p hp
  change (cut.weight (planeTriple p) : ℂ) * cubicKernel c f (planeTriple p) =
    (cut.weight (planeTriple p) : ℂ) * cubicKernel c g (planeTriple p)
  have hw (i : Fin 3) : waveTensor f (planeTriple p i) = waveTensor g (planeTriple p i) := by
    funext x
    simp only [waveTensor, hp]
  simp only [cubicKernel, hp, hw]

theorem primitive_congr (c : Constants) (cut : ShearCut) (he : f =ᵐ[volume] g) :
    primitive c cut f = primitive c cut g :=
  congrArg Complex.re (integral_congr_ae (cutDensity_congr c cut he))

theorem frameRep_sub (u v : realFrameSpace) :
    frameRep (u - v : realFrameSpace) =ᵐ[volume] frameRep u - frameRep v := by
  filter_upwards [Lp.coeFn_sub (u : RealFrameAmbient) (v : RealFrameAmbient)] with k hk
  exact congrArg WithLp.ofLp hk

section Algebra
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealTrilinear E)
    (h₁ : ∀ u v w, A u v w = A v u w)
    (h₂ : ∀ u v w, A u v w = A u w v)
include h₁ h₂

private theorem expand_diag (u d : E) :
    A (u+d) (u+d) (u+d) =
      A u u u + 3 * A d u u + 3 * A d d u + A d d d := by
  simp only [map_add, add_apply]
  rw [h₂ u u d, h₁ u d u, h₁ u d d, h₂ d u d]
  ring

private theorem even_diag (d u : E) :
    A (d+u) (d+u) (d+u) + A (d-u) (d-u) (d-u) - 2 * A d d d = 6 * A d u u := by
  rw [expand_diag A h₁ h₂, sub_eq_add_neg d u, expand_diag A h₁ h₂]
  simp only [map_neg, neg_apply]
  rw [h₂ u u d, h₁ u d u]
  ring

end Algebra

namespace Shear
variable (a : Shear c)

theorem shifted_integrable (z : Label) (f : Amp) (hf : Amplitude f) :
    Integrable (cutDensity c a.cut (white c.hbar f + commutingShift z)) := by
  have h := a.integrable _ (amplitude_add hf (shift_real (amplitude_valid c.quantum z)).1)
  rw [white_add] at h
  exact h.congr (cutDensity_congr _ _ (EventuallyEq.rfl.add (white_shift c.quantum z)))

theorem diag_of_ae {u : realFrameSpace} (h : white c.hbar (frameRep u) =ᵐ[volume] f) :
    primitive c a.cut f = a.A u u u :=
  (primitive_congr _ _ h.symm).trans (a.diagonal u)

theorem diag_add {u v : realFrameSpace}
    (hu : white c.hbar (frameRep u) =ᵐ[volume] f)
    (hv : white c.hbar (frameRep v) =ᵐ[volume] g) :
    primitive c a.cut (f+g) = a.A (u+v) (u+v) (u+v) := by
  apply a.diag_of_ae
  refine (white_congr c.hbar (frameRep_add u v)).trans ?_
  rw [white_add]
  exact hu.add hv

theorem diag_sub {u v : realFrameSpace}
    (hu : white c.hbar (frameRep u) =ᵐ[volume] f)
    (hv : white c.hbar (frameRep v) =ᵐ[volume] g) :
    primitive c a.cut (f-g) = a.A (u-v) (u-v) (u-v) := by
  apply a.diag_of_ae
  refine (white_congr c.hbar (frameRep_sub u v)).trans ?_
  rw [white_sub]
  exact hu.sub hv

theorem expand (u d : realFrameSpace) :
    a.A (u+d) (u+d) (u+d) =
      a.A u u u + 3 * a.A d u u + 3 * a.A d d u + a.A d d d :=
  expand_diag a.A a.swap₁ a.swap₂ u d

theorem even (d u : realFrameSpace) :
    a.A (d+u) (d+u) (d+u) + a.A (d-u) (d-u) (d-u) - 2 * a.A d d d = 6 * a.A d u u :=
  even_diag a.A a.swap₁ a.swap₂ d u

set_option maxHeartbeats 700000 in
theorem centered {d u : realFrameSpace}
    (hd : white c.hbar (frameRep d) =ᵐ[volume] f)
    (hu : white c.hbar (frameRep u) =ᵐ[volume] g) :
    primitive c a.cut (f + g) + primitive c a.cut (f - g) - 2 * primitive c a.cut f =
      6 * a.A d u u := by
  rw [a.diag_add hd hu, a.diag_sub hd hu, a.diag_of_ae hd, a.even]

end Shear
end QG.Boson
