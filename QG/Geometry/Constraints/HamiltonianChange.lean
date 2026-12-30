import QG.Geometry.Constraints.ShiftBoundary
import QG.Geometry.Constraints.LapseBoundary
import QG.Geometry.Constraints.BulkHamiltonian

/-! Exact difference of ADM-subtracted Hamiltonian densities with
the multipliers fixed. No equations of motion enter the identity. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

def scalarFlow (g : Metric3) (w : Fields) (N : Function3) (V : Vector3) (i : Axis) (x : Space3) :=
  N x * (∑ j, densInv g x i j * partialD w.phi j x) + V i x * w.pi x

def scalarTerm (V U : Vector3) (z : Fields) (x : Space3) :=
  advection V z x - ((∑ i, U i x * partialD z.phi i x) + divergence U x * z.phi x)

def difference (c : Constants) (z w : Fields) (p q : Potentials) (N : Function3) (V : Vector3)
    (x : Space3) : ℝ :=
  let h := z.metric c p
  let g := w.metric c q
  let P := z.momentum c p
  let Q := w.momentum c q
  let U := scalarFlow g w N V
  N x * (z.kinetic c p x - w.kinetic c q x) - CurvatureChange.difference h g N x / c.gamma +
    dot3 (metricLie h V x) (P x - Q x) - dot3 (momentumLie Q V x) (h x - g x) +
    (scalarTerm V U z x - scalarTerm V U w x)

def boundary (c : Constants) (z w : Fields) (p q : Potentials) (N : Function3) (V : Vector3) :=
  let h := z.metric c p
  let g := w.metric c q
  let P := z.momentum c p
  let Q := w.momentum c q
  let U := scalarFlow g w N V
  shiftBoundary h g P Q V + (transport U z.phi - transport U w.phi) -
    c.gamma⁻¹ • CurvatureChange.boundary h g N

def density (c : Constants) (z : Fields) (p : Potentials) (N : Function3) (V : Vector3)
    (x : Space3) :=
  N x * z.kinetic c p x - CurvatureChange.density (z.metric c p) N x / c.gamma +
    shiftDensity c z p V x

theorem density_eq (c : Constants) (z : Fields) (p m : Potentials) (x : Space3) :
    density c z p (1 + m.u) m.Y x = z.hamiltonianDensity c p m x := by
  simp only [density, Pi.add_apply, Pi.one_apply, CurvatureChange.density, shiftDensity,
    Fields.hamiltonianDensity, Fields.scalarResidual_eq, curvatureRemainder]
  ring

variable {c : Constants} {z w : Fields} {p q : Potentials} {N : Function3} {V : Vector3}
  (H : RegularState c z p) (G : RegularState c w q) (hn : ContDiff ℝ 2 N) (hv : Current V)

include G hn hv in
theorem scalarFlow_smooth : Current (scalarFlow (w.metric c q) w N V) :=
  fun i => ((hn.of_le (by norm_num)).mul
    (ContDiff.sum fun j _ => (densInv_smooth G.metric.smooth G.metric.pos i j).mul
      (partialD_smooth (m := 1) G.scalar j))).add ((hv i).mul G.pi)

include H G hn hv

theorem boundary_smooth : Current (boundary c z w p q N V) :=
  ((shiftBoundary_smooth H G hv).add
    ((transport_smooth (scalarFlow_smooth G hn hv) (H.scalar.of_le (by norm_num))).sub
     (transport_smooth (scalarFlow_smooth G hn hv) (G.scalar.of_le (by norm_num))))).sub
    ((CurvatureChange.boundary_smooth H.metric G.metric hn).scale _)

theorem density_sub (x : Space3) :
    density c z p N V x - density c w q N V x =
      difference c z w p q N V x + divergence (boundary c z w p q N V) x := by
  have hS := shiftBoundary_smooth H G hv
  have hU := scalarFlow_smooth G hn hv
  have h₁ : ContDiff ℝ 1 z.phi := H.scalar.of_le (by norm_num)
  have h₂ : ContDiff ℝ 1 w.phi := G.scalar.of_le (by norm_num)
  have hT := transport_smooth hU h₁
  have gT := transport_smooth hU h₂
  have hR := CurvatureChange.boundary_smooth H.metric G.metric hn
  simp only [boundary, density, difference, scalarTerm]
  rw [(hS.add (hT.sub gT)).div_sub (hR.scale _), hS.div_add (hT.sub gT), div_scale,
    hT.div_sub gT, transport_div _ hU h₁, transport_div _ hU h₂]
  have he := shift_sub H G hv x
  have hc := CurvatureChange.density_sub H.metric G.metric hn x
  simp only [div_eq_mul_inv]
  linear_combination he - c.gamma⁻¹ * hc

end QG.Geometry.Hamiltonian
