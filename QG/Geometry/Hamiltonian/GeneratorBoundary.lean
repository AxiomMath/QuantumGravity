import QG.Geometry.Hamiltonian.GeneratorBounds

/-! Uniform control of every residual surface term, including
parameter derivatives, before and after solving. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : E → Vector3}

theorem SurfaceDecay.add (hu : SurfaceDecay u) (hv : SurfaceDecay v) :
    SurfaceDecay (fun y => u y + v y) :=
  fun i => (hu i).add (hv i)

theorem SurfaceDecay.sub (hu : SurfaceDecay u) (hv : SurfaceDecay v) :
    SurfaceDecay (fun y => u y - v y) :=
  fun i => (hu i).sub (hv i)

theorem SurfaceDecay.scale (hu : SurfaceDecay u) (r : ℝ) :
    SurfaceDecay (fun y => r • u y) := by
  intro i
  have h := (Decay.const (E := E) r).mul (hu i)
  exact h

namespace Hamiltonian

variable {s : ℕ} {z w : E → Fields} {p q : E → Potentials}
  {N : E → Function3} {V : E → Vector3}
  (H : FieldBounds s z p) (G : FieldBounds s w q) (c : Constants)
  (hn : WithConstant (s+2) N) (hv : ∀ i, SobGerm (s+2) 0 false (fun y => V y i))

include H hv in
theorem shiftFlux_decay :
    SurfaceDecay (fun y => shiftFlux ((z y).metric c (p y)) ((z y).momentum c (p y)) (V y)) := by
  intro k
  unfold shiftFlux momentumVector
  apply Decay.sum
  intro i _
  apply Decay.mul (d := 3) (e := 7) (hv i).decay
  exact Decay.sum _ fun j _ => (((H.metric c).entry i j).down.mul_left (H.momentum c j k)).decay

include H G hv

theorem transport_decay :
    SurfaceDecay (fun y => transport (V y) (fun x =>
      dot3 ((w y).momentum c (q y) x) ((z y).metric c (p y) x))) := by
  intro k
  unfold transport dot3
  apply Decay.mul (d := 3) (e := 7) (hv k).decay
  exact Decay.sum _ fun i _ => Decay.sum _ fun j _ =>
    ((G.momentum c i j).mul_right ((H.metric c).entry i j).down).decay

theorem shiftBoundary_decay : SurfaceDecay (fun y =>
    shiftBoundary ((z y).metric c (p y)) ((w y).metric c (q y))
      ((z y).momentum c (p y)) ((w y).momentum c (q y)) (V y)) :=
  ((transport_decay H G c hv).sub (transport_decay G G c hv)).sub
    (((shiftFlux_decay H c hv).sub (shiftFlux_decay G c hv)).scale 2)

include hn

set_option maxHeartbeats 400000 in
theorem boundary_decay (h₀ : ∀ x, N 0 x = 1)
    (hs : ∀ᶠ y in 𝓝 0, ∀ x, ((z y).metric c (p y) x).IsSymm)
    (gs : ∀ᶠ y in 𝓝 0, ∀ x, ((w y).metric c (q y) x).IsSymm) :
    SurfaceDecay (fun y => boundary c (z y) (w y) (p y) (q y) (N y) (V y)) := by
  let U := fun y => scalarFlow ((w y).metric c (q y)) (w y) (N y) (V y)
  have hU := scalarFlow_germ G c hn hv
  have h₁ : SurfaceDecay (fun y => transport (U y) (z y).phi) :=
    fun i => Decay.mul (d := 7) (e := 3) (hU i).decay H.phi.decay
  have h₂ : SurfaceDecay (fun y => transport (U y) (w y).phi) :=
    fun i => Decay.mul (d := 7) (e := 3) (hU i).decay G.phi.decay
  have hR := CurvatureChange.boundary_decay (H.metric c) (G.metric c) hn h₀ hs gs
  exact ((shiftBoundary_decay H G c hv).add (h₁.sub h₂)).sub (hR.scale c.gamma⁻¹)

end Hamiltonian
end QG.Geometry
