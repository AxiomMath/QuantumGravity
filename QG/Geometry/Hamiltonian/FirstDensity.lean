import QG.Geometry.Constraints.HamiltonianChange

/-! Volume I, `sp:I:cl:functional`. Integrate the nonlinear curvature divergence once, pair
the lapse gradient against the full connection flux and use the Lie derivative for the
shift. Every term uses at most one spatial derivative of each configuration, potential or
multiplier. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry.Hamiltonian
open ScalarModel

def connectionFlux (h : Metric3) (i : Axis) (x : Space3) :=
  connFlux (densInv h x) (gamma3 h x) i

def firstDensity (c : Constants) (z : Fields) (p m : Potentials) (x : Space3) : ℝ :=
  let h := z.metric c p
  (1 + m.u x) * (z.kinetic c p x - connBulk (densInv h x) (gamma3 h x) / c.gamma) +
    (∑ i, connectionFlux h i x * partialD m.u i x) / c.gamma +
    dot3 (metricLie h m.Y x) (z.momentum c p x) + advection m.Y z x

def firstBoundary (c : Constants) (z : Fields) (p m : Potentials) : Vector3 :=
  let h := z.metric c p
  c.gamma⁻¹ • (excessFlux h + transport (connectionFlux h) m.u) +
    (2 : ℝ) • shiftFlux h (z.momentum c p) m.Y

variable {c : Constants} {z : Fields} {p m : Potentials} {h : Metric3}

theorem connectionFlux_current (H : RegularMetric h) : Current (connectionFlux h) := by
  have hJ : Current (connectionFlux h - admVector h) := excessFlux_current H.smooth H.pos
  simpa only [sub_add_cancel] using hJ.add H.adm.1

theorem curvature_split (H : RegularMetric h) (x : Space3) :
    curvatureRemainder h x =
      divergence (excessFlux h) x + connBulk (densInv h x) (gamma3 h x) := by
  rw [curvatureRemainder, ← H.adm.2, curvatureVolume_eq_div_connFlux_add_connBulk
    H.smooth H.symm H.pos, show excessFlux h = connectionFlux h - admVector h from rfl,
    (connectionFlux_current H).div_sub H.adm.1]
  unfold connectionFlux
  ring

variable (H : RegularState c z p) (hn : ContDiff ℝ 1 m.u) (hv : Current m.Y)
include H hn hv

theorem firstBoundary_current : Current (firstBoundary c z p m) :=
  (((excessFlux_current H.metric.smooth H.metric.pos).add
    (transport_smooth (connectionFlux_current H.metric) hn)).scale _).add
      ((shiftFlux_smooth (H.metric.smooth.of_le (by decide)) H.momentum hv).scale _)

/-- The sign here includes the positive ADM correction. The residual
flux is subtracted from the first-derivative integral on a ball. -/
theorem firstDensity_eq (x : Space3) :
    firstDensity c z p m x =
      z.hamiltonianDensity c p m x + divergence (firstBoundary c z p m) x := by
  have hJ := excessFlux_current H.metric.smooth H.metric.pos
  have hF := connectionFlux_current H.metric
  have hT := transport_smooth hF hn
  have hS := shiftFlux_smooth (H.metric.smooth.of_le (by decide)) H.momentum hv
  rw [firstBoundary, ((hJ.add hT).scale _).div_add (hS.scale _), div_scale, div_scale,
    hJ.div_add hT, transport_div _ hF hn, ← density_eq, density, shift_identity H hv]
  have hR : curvatureVolume (z.metric c p) x = divergence (connectionFlux (z.metric c p)) x +
      connBulk (densInv (z.metric c p) x) (gamma3 (z.metric c p) x) :=
    curvatureVolume_eq_div_connFlux_add_connBulk H.metric.smooth H.metric.symm H.metric.pos x
  have hr := curvature_split H.metric x
  unfold curvatureRemainder at hr
  simp only [firstDensity, CurvatureChange.density, Pi.add_apply, Pi.one_apply, div_eq_mul_inv]
  linear_combination c.gamma⁻¹ * (hr + m.u x * hR)

theorem first_integral_eq (hf : Integrable (firstDensity c z p m))
    (hg : Integrable (z.hamiltonianDensity c p m))
    (hJ : ∀ i, Falls 10 (firstBoundary c z p m i)) :
    (∫ x, firstDensity c z p m x) = ∫ x, z.hamiltonianDensity c p m x := by
  have hd : divergence (firstBoundary c z p m) =
      fun x => firstDensity c z p m x - z.hamiltonianDensity c p m x :=
    funext fun x => by rw [firstDensity_eq H hn hv, add_sub_cancel_left]
  have he := divergence_zero (firstBoundary_current H hn hv) hJ (by rw [hd]; exact hf.sub hg)
  rw [hd, integral_sub hf hg] at he
  exact sub_eq_zero.mp he

end QG.Geometry.Hamiltonian
