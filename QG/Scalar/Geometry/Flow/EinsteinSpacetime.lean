import QG.Scalar.Geometry.Spacetime.ADMScalarEquation
import QG.Scalar.Geometry.Spacetime.EinsteinScalar
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! Pointwise ADM constraints and the spacetime scalar equation on the
same signed development and with the same auxiliary lift. -/

noncomputable section
open Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet QG.Geometry

variable {c : Constants} (F : EinsteinFlow c) {y : Amp} {δ : ℝ}

theorem adm_constraints (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size)
    {t : ℝ} (ht : t ∈ Icc (-(4 * F.time / δ)) (4 * F.time / δ)) :
    (Energy.data (F.flow y t)).AdmEquations c (Energy.potentials (F.base.lift (F.flow y t))) := by
  obtain ⟨hb, hs, _⟩ := (F.solved y hy δ hd (F.public_size hδ)).1.2 t ht
  exact stationary_adm_equations hs
    ((F.base.constrained (F.flow y t) ⟨hb.1, hb.2.trans_le (F.subset.trans F.gradient.subset)⟩ hs).1)

theorem box_equation (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 F.size)
    {t : ℝ} (ht : t ∈ Ioo (-(4 * F.time / δ)) (4 * F.time / δ)) (r : Space3) :
    box (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,r) = 0 :=
  F.gradient.solves_box F.subset (F.solved y hy δ hd (F.public_size hδ)).1
    (F.smooth_fields hy hd hδ) ht r

end QG.Scalar.Geometry.EinsteinFlow
