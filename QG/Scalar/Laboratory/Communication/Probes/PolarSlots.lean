import QG.Scalar.Laboratory.Communication.Probes.PlanePrices

/-! Creation and annihilation coordinates of the two coherent labels. -/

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
open private plane_integrable from QG.Scalar.Laboratory.Communication.Probes.ProbePlane

def legCoefficient (e : Bool) : ℂ := if e then Complex.I else -Complex.I

def incident (e : Bool) (f g : Amp) : Amp :=
  fun k i => if e then conj (f k i) else g k i

def slot (e : Bool) (f g : Amp) : Amp :=
  fun k i => legPhase e i * incident e f g (reflectLeg e k) i

theorem incident_mem (e : Bool) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (i : Component) : MemLp (fun k => incident e f g k i) 2 volume := by
  cases e with
  | false => exact hg.1 i
  | true => exact (hf.1 i).star

theorem slot_mem (e : Bool) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (i : Component) : MemLp (fun k => slot e f g k i) 2 volume := by
  exact ((incident_mem e hf hg i).comp_measurePreserving (reflectLeg_preserving e)).const_mul _

theorem polar_sum (f g : Amp) (k : Space3) (i : Component) :
    polarShift f g k i = ∑ e : Bool, legCoefficient e * slot e f g k i := by
  simp [polarShift, legCoefficient, slot, incident, reflectLeg]
  ring

theorem polar_mem {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (i : Component) : MemLp (fun k => polarShift f g k i) 2 volume := by
  simp_rw [polar_sum]
  exact memLp_finsetSum Finset.univ fun e _ => (slot_mem e hf hg i).const_mul (legCoefficient e)

theorem polar_left {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (i : Component)
    {G : Space3 → ℂ} (hG : MemLp G 2 volume) :
    (∫ p, realPlane L p * polarShift f g p.1 i * G p.2) =
      ∑ e : Bool, legCoefficient e * ∫ p, realPlane L p * slot e f g p.1 i * G p.2 := by
  have h (p : MomentumPair) :
      realPlane L p * polarShift f g p.1 i * G p.2 =
        ∑ e : Bool, legCoefficient e * (realPlane L p * slot e f g p.1 i * G p.2) := by
    rw [polar_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp_rw [h, integral_finsetSum Finset.univ (fun e _ =>
    (plane_integrable hL (slot_mem e hf hg i) hG).const_mul (legCoefficient e)),
    integral_const_mul]

theorem polar_right {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (i : Component)
    {F : Space3 → ℂ} (hF : MemLp F 2 volume) :
    (∫ p, realPlane L p * F p.1 * polarShift f g p.2 i) =
      ∑ e : Bool, legCoefficient e * ∫ p, realPlane L p * F p.1 * slot e f g p.2 i := by
  have h (p : MomentumPair) :
      realPlane L p * F p.1 * polarShift f g p.2 i =
        ∑ e : Bool, legCoefficient e * (realPlane L p * F p.1 * slot e f g p.2 i) := by
    rw [polar_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp_rw [h, integral_finsetSum Finset.univ (fun e _ =>
    (plane_integrable hL hF (slot_mem e hf hg i)).const_mul (legCoefficient e)),
    integral_const_mul]

end QG.Scalar.Measurements.Laboratory
