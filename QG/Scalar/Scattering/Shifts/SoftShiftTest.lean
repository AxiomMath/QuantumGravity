import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandExchange
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTest
import QG.Scalar.Scattering.Shifts.SoftShiftAverage
import QG.Scalar.Scattering.Shifts.SoftShiftCompact
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

/-! Testing the timed raising section against the entire ordered
unit ball in the anisotropic band. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private softHard_band softHard_smaller from QG.Scalar.Scattering.Shifts.SoftShiftAverage
open private softBand_memLp_sub from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle

private theorem softShift_test_identity (c : Constants) (a : ℝ) (v w : Sector 3) :
    (∫ k, (onShell k : ℂ) * ∑ i, conj (softPacket a v k i) * ((3:ℂ) • w) k i) /
      ((Real.sqrt 3 * a : ℝ) : ℂ) =
    (Real.sqrt 3 : ℂ) * sectorInner (cartesian c (softPacket a v)) (cartesian c w) / a := by
  rw [(softBand_pairing_exact c _ _).1, cartesian_smul_sector, sectorInner_const_smul_right,
    Complex.ofReal_mul, ← div_div]
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h' : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  congr 1
  rw [div_eq_iff h', mul_right_comm, ← pow_two, h]

/-- The physical normalization includes both square roots of three.
There is no symmetry or smoothness restriction on the outgoing test. -/
theorem hardShift_soft_test {c : Constants} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {U V : Set (Shell 2)} (hUV : Hard U V) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {F : Set (Sector 2)} (hF : PacketCompact c F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ u : Sector 2, symmetrize u ∈ F →
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        let T := hardShiftFreeMarked c B c.mass t (rescalePacket a (symmetrize u))
        let Z := softShiftProfile c a t (symmetrize u)
        ‖(Real.sqrt 3 : ℂ) * sectorInner (cartesian c (softPacket a v))
            (cartesian c (symmetrize T)) / a -
          (∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) * Z k i)‖ < ε := by
  let P := {k : Shell 3 | firstTwo k ∈ permutedShellSet V ∧ ‖k 2‖ ∈ Icc r R}
  have h := hard_permutedShellSet hUV
  obtain ⟨δ,hδ,hleg⟩ := (softBand_data (R := R) h hr).2.1
  obtain ⟨_,_,himage⟩ := hardShift_soft_schur c h hr hrR
  obtain ⟨_,_,hprofile⟩ := hardShift_soft_profile c h hr R
  filter_upwards [self_mem_nhdsWithin,softHard_smaller (R := R) h hr,himage,
    hardShift_soft_compact hB hb (planck_pos c) h hr hrR hF hε]
    with a ha hsmall hT hlimit t u hu v hv hV T Z
  have hv' : supported P v := by
    refine ⟨hv.1,?_⟩
    filter_upwards [hv.2] with k hk hnot
    exact hk fun hm => hnot ⟨⟨Equiv.refl _,hm.1⟩,hm.2⟩
  have hZ := (hprofile a t (hF.1 _ hu)).1
  have hE := softBand_memLp_sub c P (hT hB hb c.mass t (hF.1 _ hu)).1 hZ
  let Y : Sector 3 := fun k j =>
    (a:ℂ)^7 * ((3:ℂ) • symmetrize T) ![a • k 0, a • k 1, a^6 • k 2] j
  have hav := softBand_exchange c (Equiv.swap 0 1) (P := P) softHard_band (z := Y - Z) hE
    (fun k hk j => softShift_average c hB hb a t u k (hsmall k hk.1 hk.2) j)
  rw [← softShift_test_identity]
  exact (softBand_test_le c ha hv' hδ hleg hV _ Z hav.1 hZ).trans_lt
    (hav.2.trans_lt (hlimit t _ hu))

end QG.Scalar.Scattering
