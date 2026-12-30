import QG.Scalar.Laboratory.Communication.Probes.PartialSlots
import QG.Scalar.Laboratory.Communication.Probes.HalfFlight
import QG.Scalar.Laboratory.Communication.Probes.ContractIntegral
import QG.Scalar.Laboratory.Communication.Probes.Expansion

/-! Two Wick kernels with one shared contraction. The internal
flags are opposite. Their phases cancel exactly on the range of
the physical projection, even on a tensor component. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open ProbeTerm Boson.TensorTests

variable {c : Constants} {H : Hilbert} {K : Shell 3 → Spins 3 → ℂ} {R : Smoothing}

def doubleFlight (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s t : Spins 3) (e d : Bool) : SplitSymbol :=
  fun n p f g =>
    let mode := fun u => labSplitWickMode c K 1 0 u (transform (labSplitBump R n p.2))
    let F := freeFlight p.1 f
    let G := freeFlight p.1 g
    ∫ q : MomentumPair,
      (∫ k, mode s e false (q.1,k) * mode t d true (q.2,k) * screenCoordinate (t 2) k (s 2)) *
        incident e F G q.1 (s 1) * incident d F G q.2 (t 1)

private theorem projected_factor (a b : Component) (k : Space3) (x y u v : ℂ)
    (hx : legPhase false a * x = 3 * u) (hy : legPhase true b * y = 3 * v) :
    x * y * screenCoordinate b k a = 9 * (u * v * screenCoordinate b k a) := by
  calc
    _ = x * y * (legPhase false a * legPhase true b * screenCoordinate b k a) := by
      rw [phase_screen]
    _ = (legPhase false a * x) * (legPhase true b * y) * screenCoordinate b k a := by ring
    _ = _ := by rw [hx, hy]; ring

private theorem double_slot (s t : Spins 3) (e d : Bool) (n : ℕ) (p : ℝ × Space3)
    (hL : ∀ u, MemLp (shearPlane c K R n p.2 u) 2 volume)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let L := shearPlane c K R n p.2
    let F := freeFlight p.1 f
    let G := freeFlight p.1 g
    (∫ k, partialPlane (L s) (fun x => slot e F G x (s 1)) k *
      partialPlane (L t) (fun x => slot d F G x (t 1)) (-k) * screenCoordinate (t 2) k (s 2)) =
        9 * doubleFlight c K R s t e d n p f g := by
  intro L F G
  have hF := freeFlight_valid p.1 hf
  have hG := freeFlight_valid p.1 hg
  dsimp only [doubleFlight]
  rw [← contract_integral (wickMode_mem e false (hL s)) (wickMode_mem d true (hL t))
    (incident_mem e hF hG (s 1)) (incident_mem d hF hG (t 1)) (s 2) (t 2),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [halfFlight_eq c K R s e false n p.2 F G,
    halfFlight_eq c K R t d true n p.2 F G] with k hx hy
  exact projected_factor (s 2) (t 2) k _ _ _ _ hx hy

theorem double_expansion (hL : ∀ n r s, MemLp (shearPlane c K R n r s) 2 volume) :
    Expansion (planeDouble (shearPlane c K R))
      (fun q : Spins 3 × Spins 3 × Bool × Bool =>
        legCoefficient q.2.2.1 * legCoefficient q.2.2.2 * 9)
      (fun q => doubleFlight c K R q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro n p f g hf hg
  have hF := freeFlight_valid p.1 hf
  have hG := freeFlight_valid p.1 hg
  dsimp only [planeDouble, openLeg]
  rw [planes_projected (hL n p.2) (polar_mem hF hG)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [partial_slots (hL n p.2 s) (hL n p.2 t) hF hG (s 1) (t 1) (s 2) (t 2)]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  rw [double_slot s t e d n p (hL n p.2) hf hg]
  simp only [mul_assoc]

end QG.Scalar.Measurements.Laboratory
