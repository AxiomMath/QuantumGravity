import QG.Scalar.Laboratory.Communication.Probes.PolarSlots
import QG.Scalar.Laboratory.Communication.Probes.ShearMode

/-! One open coordinate tested on the signed free label before the internal projection. -/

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
open private realPlane_memLp from QG.Boson.Removal.Pair.Plane

def halfFlight (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s : Spins 3) (e b : Bool) (n : ℕ) (r : Space3) (f g : Amp) (k : Space3) : ℂ :=
  ∫ x, labSplitWickMode c K 1 0 s (transform (labSplitBump R n r)) e b (x,k) *
    incident e f g x (s 1)

theorem halfFlight_eq (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s : Spins 3) (e b : Bool) (n : ℕ) (r : Space3) (f g : Amp) :
    ∀ᵐ k ∂volume, legPhase b (s 2) *
      partialPlane (shearPlane c K R n r s) (fun x => slot e f g x (s 1)) (reflectLeg b k) =
        3 * halfFlight c K R s e b n r f g k := by
  let L := shearPlane c K R n r s
  let P := labSplitWickProfile c K 1 0 s (transform (labSplitBump R n r))
  have hReflect : ∀ᵐ q ∂volume, realPlane L (reflectPair e b q) =
      3 * realPlane P (reflectPair e b q) :=
    (reflectPair_preserving e b).quasiMeasurePreserving.ae (shearPlane_real c K R n r s)
  rw [Measure.volume_eq_prod] at hReflect
  have hSlice := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hReflect)
  filter_upwards [hSlice] with k hk
  let integrand (x : Space3) := realPlane L (x, reflectLeg b k) * slot e f g x (s 1)
  change legPhase b (s 2) * (∫ x, integrand x) = _
  rw [← (reflectLeg_preserving e).integral_comp' integrand, halfFlight,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  change realPlane L (reflectPair e b (x, k)) = 3 * realPlane P (reflectPair e b (x, k)) at hx
  change legPhase b (s 2) *
    (realPlane L (reflectPair e b (x, k)) * slot e f g (reflectLeg e x) (s 1)) = _
  rw [hx]
  simp only [P, labSplitWickMode, phasedPlane, slot, reflectLeg_involutive]
  ring

theorem wickMode_mem {c : Constants} {K : Shell 3 → Spins 3 → ℂ} {R : Smoothing}
    {s : Spins 3} (e b : Bool) {n : ℕ} {r : Space3}
    (h : MemLp (shearPlane c K R n r s) 2 volume) :
    MemLp (labSplitWickMode c K 1 0 s (transform (labSplitBump R n r)) e b) 2 volume := by
  let P := labSplitWickProfile c K 1 0 s (transform (labSplitBump R n r))
  have hReal : MemLp (realPlane P) 2 volume := by
    refine ((realPlane_memLp h).const_mul (3 : ℂ)⁻¹).ae_eq ?_
    filter_upwards [shearPlane_real c K R n r s] with q hq
    change (3 : ℂ)⁻¹ * realPlane (shearPlane c K R n r s) q = realPlane P q
    rw [hq, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_mul]
  exact ((hReal.comp_measurePreserving (reflectPair_preserving e b)).mul_const
    (legPhase e (s 1))).mul_const (legPhase b (s 2))

end QG.Scalar.Measurements.Laboratory
