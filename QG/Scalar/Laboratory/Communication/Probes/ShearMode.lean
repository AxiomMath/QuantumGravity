import QG.Scalar.Laboratory.Communication.Probes.ShearPlane
import QG.Scalar.Fields.SplitStress.LabSplitWickMode

/-! The time probe in the supported kernel, at the actual finite spatial cutoff.
The equality is a.e. before reflection and after real symmetrization. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private firstLeg_apply from QG.Boson.Removal.Spin

theorem shearPlane_real (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (n : ℕ) (r : Space3) (s : Spins 3) :
    ∀ᵐ p ∂volume, realPlane (shearPlane c K R n r s) p =
      3 * realPlane (labSplitWickProfile c K 1 0 s (transform (labSplitBump R n r))) p := by
  let L := labSplitWickProfile c K 1 0 s (transform (labSplitBump R n r))
  have he : ∀ᵐ p ∂volume, shearPlane c K R n r s p = 3 * L p := by
    filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae
      (labSplitWhiteShift c 1 (labSplitBump R n r) 0)] with p hp
    rw [show planeTriple p 2 = -p.1 - p.2 from rfl] at hp
    dsimp only [shearPlane, L, labSplitWickProfile, labSplitWickPair]
    rw [firstLeg_apply, hp (s 0), mul_assoc]
  filter_upwards [he, (reflectPair_preserving true true).quasiMeasurePreserving.ae he] with p hp hq
  rw [realPlane, hp, hq, map_mul, map_ofNat]
  change _ = 3 * ((L p + conj (L (reflectPair true true p))) / 2)
  ring

end QG.Scalar.Measurements.Laboratory
