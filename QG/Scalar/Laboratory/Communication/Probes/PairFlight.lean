import QG.Scalar.Laboratory.Communication.Probes.PolarSlots
import QG.Scalar.Fields.SplitStress.LabSplitWickMode

/-! Both signs of a Wick kernel after reflection of the open coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open ProbeTerm
open private phasedPlane from QG.Boson.Removal.Pair

def pairFlight (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s : Spins 3) (e b : Bool) : SplitSymbol :=
  fun n p f g => ∫ q : MomentumPair,
    labSplitWickMode c K 1 0 s (transform (labSplitBump R n p.2)) e b q *
      incident e (freeFlight p.1 f) (freeFlight p.1 g) q.1 (s 1) *
      incident b (freeFlight p.1 f) (freeFlight p.1 g) q.2 (s 2)

theorem pairFlight_eq {c : Constants} {K : Shell 3 → Spins 3 → ℂ} {R : Smoothing}
    (s : Spins 3) (n : ℕ) (p : ℝ × Space3)
    {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    (hR : ∀ᵐ q ∂volume, realPlane L q =
      3 * realPlane (labSplitWickProfile c K 1 0 s (transform (labSplitBump R n p.2))) q)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ q, realPlane L q * openLeg p.1 f g q.1 (s 1) * openLeg p.1 f g q.2 (s 2)) =
      ∑ e : Bool, ∑ b : Bool, (3 * legCoefficient e * legCoefficient b) *
        pairFlight c K R s e b n p f g := by
  let F := freeFlight p.1 f
  let G := freeFlight p.1 g
  have hF : Amplitude F := freeFlight_valid p.1 hf
  have hG : Amplitude G := freeFlight_valid p.1 hg
  have hPair (e b : Bool) :
      (∫ q, realPlane L q * slot e F G q.1 (s 1) * slot b F G q.2 (s 2)) =
        3 * pairFlight c K R s e b n p f g := by
    let integrand (q : MomentumPair) :=
      realPlane L q * slot e F G q.1 (s 1) * slot b F G q.2 (s 2)
    change (∫ q, integrand q) = _
    rw [← (reflectPair_preserving e b).integral_comp' integrand, pairFlight, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(reflectPair_preserving e b).quasiMeasurePreserving.ae hR] with q hq
    change realPlane L (reflectPair e b q) =
      3 * realPlane (labSplitWickProfile c K 1 0 s (transform (labSplitBump R n p.2)))
        (reflectPair e b q) at hq
    change realPlane L (reflectPair e b q) *
      slot e F G (reflectPair e b q).1 (s 1) * slot b F G (reflectPair e b q).2 (s 2) = _
    rw [hq]
    simp only [slot, labSplitWickMode, phasedPlane, reflectPair_apply, reflectLeg_involutive, F, G]
    ring
  change (∫ q, realPlane L q * polarShift F G q.1 (s 1) * polarShift F G q.2 (s 2)) = _
  rw [polar_left hL hF hG (s 1) (polar_mem hF hG (s 2))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [polar_right hL hF hG (s 2) (slot_mem e hF hG (s 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hPair e b]
  ring

end QG.Scalar.Measurements.Laboratory
