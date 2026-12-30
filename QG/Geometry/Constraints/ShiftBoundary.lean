import QG.Geometry.Constraints.LiePair
import QG.Geometry.Constraints.LapseFlux
import QG.Geometry.Constraints.SimilarityMomentum

/-! Exact shift density before solving the momentum constraint.
The divergence uses the outgoing momentum current with factor −2. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity

structure RegularState (c : Constants) (z : Fields) (p : Potentials) : Prop where
  metric : RegularMetric (z.metric c p)
  symmetric : ∀ x, (z.momentum c p x).IsSymm
  momentum : MatSmooth 1 (z.momentum c p)
  scalar : ContDiff ℝ 2 z.phi
  pi : ContDiff ℝ 1 z.pi

theorem transport_smooth {V : Vector3} {f : Function3} (hv : Current V) (hf : ContDiff ℝ 1 f) :
    Current (transport V f) := fun i => (hv i).mul hf

def shiftFlux (h P : Metric3) (V : Vector3) (k : Axis) (x : Space3) :=
  ∑ i, V i x * momentumVector h P i k x

variable {V : Vector3} {c : Constants} {z w : Fields} {p q : Potentials}
  {h P : Metric3}

theorem shiftFlux_smooth (hh : MatSmooth 1 h) (hp : MatSmooth 1 P) (hv : Current V) :
    Current (shiftFlux h P V) :=
  fun k => ContDiff.sum fun i _ => (hv i).mul
    (ContDiff.sum fun j _ => (hh i j).mul (hp j k))

theorem shiftFlux_div (hh : MatSmooth 1 h) (hp : MatSmooth 1 P) (hv : Current V) (x : Space3) :
    divergence (shiftFlux h P V) x =
      (∑ i, V i x * divergence (momentumVector h P i) x) + stretch h P V x := by
  have hi (i k : Axis) : ContDiff ℝ 1 (momentumVector h P i k) :=
    ContDiff.sum fun j _ => (hh i j).mul (hp j k)
  have hd (k : Axis) : partialD (shiftFlux h P V k) k x =
      ∑ i, (V i x * partialD (momentumVector h P i k) k x +
        momentumVector h P i k x * partialD (V i) k x) := by
    unfold shiftFlux
    rw [partialD_sum _ (f := fun i y => V i y * momentumVector h P i k y)
      (fun i _ => ((hv i).mul (hi i k)).differentiable one_ne_zero x)]
    exact Finset.sum_congr rfl fun i _ =>
      partialD_mul ((hv i).differentiable one_ne_zero x) ((hi i k).differentiable one_ne_zero x) _
  simp only [divergence, hd, Finset.mul_sum, stretch, ← Finset.sum_add_distrib]
  exact Finset.sum_comm

def shiftDensity (c : Constants) (z : Fields) (p : Potentials) (V : Vector3) (x : Space3) :=
  ∑ i, V i x * momentumResidual c z p x i

def advection (V : Vector3) (z : Fields) (x : Space3) :=
  ∑ i, V i x * (z.pi x * partialD z.phi i x)

theorem shift_identity (H : RegularState c z p) (hv : Current V) (x : Space3) :
    let h := z.metric c p
    let P := z.momentum c p
    shiftDensity c z p V x = dot3 (metricLie h V x) (P x) + advection V z x -
      2 * divergence (shiftFlux h P V) x := by
  intro h P
  have hh : MatSmooth 1 h := H.metric.smooth.of_le (by decide)
  have he (i : Axis) :
      momentumResidual c z p x i =
        (∑ a, ∑ b, P x a b * entryD h i a b x) + z.pi x * partialD z.phi i x -
        2 * divergence (momentumVector h P i) x := by
    rw [momentumVector_div (isUnit_iff_ne_zero.mpr (H.metric.pos x).ne')
      (fun k l => (H.symmetric x).apply l k) (fun a b => hh.differentiable le_rfl a b x)
      (fun a b => H.momentum.differentiable le_rfl a b x)]
    simp only [momentumResidual, P, h, entryD]
    ring
  rw [metricLie_pair (H.metric.symm x) (H.symmetric x), shiftFlux_div hh H.momentum hv]
  simp only [shiftDensity, he, advection, mul_sub, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_left_comm (V _ x) 2, ← Finset.mul_sum]
  ring

def shiftBoundary (h g P Q : Metric3) (V : Vector3) : Vector3 :=
  (transport V (fun y => dot3 (Q y) (h y)) - transport V (fun y => dot3 (Q y) (g y))) -
    (2 : ℝ) • (shiftFlux h P V - shiftFlux g Q V)

variable (H : RegularState c z p) (G : RegularState c w q) (hv : Current V)
include H G hv

theorem shiftBoundary_smooth :
    Current (shiftBoundary (z.metric c p) (w.metric c q) (z.momentum c p) (w.momentum c q) V) := by
  have hh := H.metric.smooth.of_le (m := 1) (by decide)
  have hg := G.metric.smooth.of_le (m := 1) (by decide)
  exact ((transport_smooth hv (dot_smooth hh G.momentum)).sub
    (transport_smooth hv (dot_smooth hg G.momentum))).sub
    (((shiftFlux_smooth hh H.momentum hv).sub (shiftFlux_smooth hg G.momentum hv)).scale _)

theorem shift_sub (x : Space3) :
    let h := z.metric c p
    let P := z.momentum c p
    let g := w.metric c q
    let Q := w.momentum c q
    shiftDensity c z p V x - shiftDensity c w q V x =
      dot3 (metricLie h V x) (P x - Q x) - dot3 (momentumLie Q V x) (h x - g x) +
      (advection V z x - advection V w x) + divergence (shiftBoundary h g P Q V) x := by
  intro h P g Q
  have hh : MatSmooth 1 h := H.metric.smooth.of_le (by decide)
  have hg : MatSmooth 1 g := G.metric.smooth.of_le (by decide)
  have hT := transport_smooth hv (dot_smooth hh G.momentum)
  have gT := transport_smooth hv (dot_smooth hg G.momentum)
  have hS := shiftFlux_smooth hh H.momentum hv
  have gS := shiftFlux_smooth hg G.momentum hv
  rw [shift_identity H hv, shift_identity G hv, shiftBoundary,
    (hT.sub gT).div_sub ((hS.sub gS).scale _), div_scale, hS.div_sub gS,
    hT.div_sub gT, ← lie_pair (H.metric.symm x) (G.symmetric x) V hh G.momentum hv,
    ← lie_pair (G.metric.symm x) (G.symmetric x) V hg G.momentum hv]
  have hd (A B C : Mat3) : dot3 A (B-C) = dot3 A B - dot3 A C := by
    simp only [dot3, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [hd, h, g, P, Q]
  ring

end QG.Geometry.Hamiltonian
