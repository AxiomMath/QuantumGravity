import QG.Geometry.Hamiltonian.FirstDensity
import QG.Geometry.Hamiltonian.GeneratorBoundary

/-! Weighted bounds for the integrated first-derivative functional. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h : E → Metric3} {z : E → Fields} {p m : E → Potentials}

theorem connectionFlux_decay (H : MetricGerm s h) (k : Axis) :
    Decay 7 (fun y => connectionFlux (h y) k) :=
  connFlux_decay (C := fun y => densInv (h y)) (A := fun y => gamma3 (h y))
    (d := 0) (e := 7) (fun i j => (H.densInv_entry i j).decay)
    (fun a i j => (H.connection a i j).decay) k

theorem connBulk_decay (H : MetricGerm s h) :
    Decay 14 (fun y x => connBulk (densInv (h y) x) (gamma3 (h y) x)) := by
  have hc (a i j : Axis) : Decay 7 (fun y x => gamma3 (h y) x a i j) :=
    (H.connection a i j).decay
  unfold connBulk
  apply Decay.sum
  intro i _
  apply Decay.sum
  intro j _
  apply Decay.mul (d := 0) (e := 14) (H.densInv_entry i j).decay
  apply Decay.sum
  intro k _
  apply Decay.sum
  intro l _
  exact ((hc k j l).mul (hc l i k)).sub ((hc k k l).mul (hc l i j))

theorem excessFlux_decay (H : MetricGerm s h)
    (hs : ∀ᶠ y in 𝓝 0, ∀ x, (h y x).IsSymm) :
    SurfaceDecay (fun y => excessFlux (h y)) := by
  intro k
  have ha := connFlux_decay (C := fun y x => densInv (h y) x - 1) (A := fun y => gamma3 (h y))
    (d := 3) (e := 7) (fun i j => (H.densInv_delta i j).decay)
    (fun a i j => (H.connection a i j).decay) k
  have hb := connFlux_decay (C := fun _ _ i j => kr i j)
    (A := fun y x a i j => gammaError (h y) a i j x) (d := 0) (e := 10)
    (fun _ _ => Decay.const _) (fun a i j => (H.connection_error a i j).improved) k
  apply (ha.add hb).congr
  filter_upwards [H.regular, hs] with y hy hsy
  funext x
  have he (i j : Axis) : (1 : Mat3) i j = kr i j := rfl
  simp only [excessFlux, ← flat_connFlux ((hy hsy).smooth.of_le (by decide)) hsy,
    connFlux, gammaError, Matrix.sub_apply, he, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

variable (H : FieldBounds s z p) (c : Constants)
  (hn : SobGerm (s+2) 0 false (fun y => (m y).u))
  (hv : ∀ i, SobGerm (s+2) 0 false (fun y => (m y).Y i))

include H hn hv

theorem firstBoundary_decay (hs : ∀ᶠ y in 𝓝 0, ∀ x, ((z y).metric c (p y) x).IsSymm) :
    SurfaceDecay (fun y => firstBoundary c (z y) (p y) (m y)) := by
  have hT : SurfaceDecay (fun y => transport (connectionFlux ((z y).metric c (p y))) (m y).u) :=
    fun i => Decay.mul (d := 7) (e := 3) (connectionFlux_decay (H.metric c) i) hn.decay
  exact (((excessFlux_decay (H.metric c) hs).add hT).scale c.gamma⁻¹).add
    ((shiftFlux_decay H c hv).scale 2)

omit H hn hv in
private theorem div_constant {d : ℕ} {f : E → Function3} (hf : Decay d f) (r : ℝ) :
    Decay d (fun y x => f y x / r) := by
  simp only [div_eq_mul_inv]
  exact Decay.mul (d := d) (e := 0) hf (Decay.const r⁻¹)

set_option maxHeartbeats 400000 in
theorem firstDensity_decay :
    Decay 14 (fun y x => firstDensity c (z y) (p y) (m y) x) := by
  have hM := H.metric c
  have hN : Decay 0 (fun y x => 1 + (m y).u x) :=
    (Decay.const _).add (hn.decay.weaken (by decide))
  have hK : Decay 14 (fun y => (z y).kinetic c (p y)) := (H.kinetic c).improved
  have hB := Decay.mul (d := 0) (e := 14) hN (hK.sub (div_constant (connBulk_decay hM) c.gamma))
  have hQ : Decay 14 (fun y x => ∑ i, connectionFlux ((z y).metric c (p y)) i x *
      partialD (m y).u i x) := by
    apply Decay.sum
    intro i _
    exact Decay.mul (d := 7) (e := 7) (connectionFlux_decay hM i) (hn.diff i).decay
  have hL : Decay 14 (fun y x => dot3 (metricLie ((z y).metric c (p y)) (m y).Y x)
      ((z y).momentum c (p y) x)) := by
    unfold dot3
    apply Decay.sum
    intro i _
    apply Decay.sum
    intro j _
    exact ((metricLie_germ H c hv i j).mul (H.momentum c i j)).improved
  have hA : Decay 14 (fun y => advection (m y).Y (z y)) := by
    unfold advection
    apply Decay.sum
    intro i _
    exact ((hv i).down.mul (H.pi.mul (H.phi.diff i))).improved
  exact ((hB.add (div_constant hQ c.gamma)).add hL).add hA

end QG.Geometry.Hamiltonian
