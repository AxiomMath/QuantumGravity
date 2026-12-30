import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandPairing
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTesting

/-! Uniform testing of the divided soft-shift error on the observed band. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- After anisotropic testing and division, the physical error against a
supported unit packet is bounded by the Cartesian norm of the band error. -/
theorem softBand_test_le (c : Constants) {a : ℝ} (ha : 0 < a)
    {P : Set (Shell 3)} {v : Sector 3} (hv : supported P v) {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) (hV : normSector (cartesian c v) ≤ 1)
    (w z : Sector 3) :
    let u : Sector 3 := fun k i => (a : ℂ) ^ 7 * w ![a • k 0, a • k 1, a ^ 6 • k 2] i
    (∀ i, MemLp (fun k => cartesian c (P.indicator (u - z)) k i) 2 volume) →
    (∀ i, MemLp (fun k => cartesian c (P.indicator z) k i) 2 volume) →
    ‖(∫ k, (onShell k : ℂ) * ∑ i, conj (softPacket a v k i) * w k i) /
        ((Real.sqrt 3 * a : ℝ) : ℂ) -
        (∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) * z k i)‖ ≤
      normSector (cartesian c (P.indicator (u - z))) := by
  intro u herror hz
  let F (f : Sector 3) (k : Shell 3) := (onShell k : ℂ) * ∑ i, conj (v k i) * f k i
  have hIerror : Integrable (F (u - z)) volume :=
    softBand_pairing_integrable c hv hδ hleg herror
  have hIz : Integrable (F z) volume := softBand_pairing_integrable c hv hδ hleg hz
  have hsub (k : Shell 3) : F u k - F z k = F (u - z) k := by
    simp only [F, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hIu : Integrable (F u) volume := by
    refine (hIerror.add hIz).congr (Eventually.of_forall fun k => ?_)
    change F (u - z) k + F z k = F u k
    rw [← hsub, sub_add_cancel]
  rw [softPacket_test_divided ha]
  change ‖(∫ k, F u k) - ∫ k, F z k‖ ≤ _
  rw [← integral_sub hIu hIz]
  simp_rw [hsub]
  exact softBand_pairing_le c hv hδ hleg hV herror

end QG.Scalar.Scattering
