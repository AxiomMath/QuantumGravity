import QG.Scalar.Scattering.SoftLimits.Packets.SoftRaising
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSchur

/-! The divided raising pairing on the full ordered soft test ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private softHard_band softHard_smaller softHard_profile
  from QG.Scalar.Scattering.Shifts.SoftShiftAverage
open private softShift_test_identity from QG.Scalar.Scattering.Shifts.SoftShiftTest

variable {c : Constants} {x : Realized c} {B : ℝ}

/-- The observed soft pairing of the actual gated raising column is bounded
uniformly in the signed date by the norm of the injected hard packet. -/
theorem softShift_dual (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    {U V Q : Set (Shell 2)} (hUV : Hard U V) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hQ : IsCompact Q) {δ : ℝ} (hδ : 0 < δ) (hleg : ∀ k ∈ Q, ∀ i, δ ≤ ‖k i‖) :
    ∃ C ≥ (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ {u : Sector 2}, supported Q u →
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        ‖⟪p.inject 3 (softPacket a v),
          delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)⟫_ℂ / a‖ ≤
          C * ‖p.inject 2 u‖ := by
  let P := {k : Shell 3 | firstTwo k ∈ permutedShellSet V ∧ ‖k 2‖ ∈ Icc r R}
  have hHard := hard_permutedShellSet hUV
  obtain ⟨hP, ⟨d, hd, hlegs⟩, _, ⟨D, hD, hEnergy⟩⟩ := softBand_data (R := R) hHard hr
  obtain ⟨C, hC, himage⟩ := hardShift_soft_schur c hHard hr hrR
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, softHard_smaller (R := R) hHard hr, himage,
    fastTrial_free_cut p (by decide : 2 ≤ 2) hQ hδ hleg hB, softPacket_cut p hB hD hEnergy]
    with a ha hsmall hImage hin hout t u hu v hv hv₁
  have ha' : 0 < a := ha
  have hOrd := ordered_cartesian_supported c hQ
    (fun k hk i => norm_pos_iff.mp (hδ.trans_le (hleg k hk i))) hu
  have hv' : supported P v := by
    refine ⟨hv.1, ?_⟩
    filter_upwards [hv.2] with k hk hnot
    exact hk fun hm => hnot ⟨⟨Equiv.refl _, hm.1⟩, hm.2⟩
  have hV := ordered_cartesian_supported c hP
    (fun k hk i => norm_pos_iff.mp (hd.trans_le (hlegs k hk i))) hv'
  have hCut := (hin u hu hOrd 0).2.2 3 (by decide) |>.2
  rw [lowerClock_free_zero] at hCut
  change LowerClock.cut x B 3 (p.trial a u) = p.trial a u at hCut
  let T := hardShiftFreeMarked c B c.mass t (rescalePacket a (symmetrize u))
  let W := softShiftImage c B c.mass a t (symmetrize u)
  let Y : Sector 3 := fun k j =>
    (a:ℂ)^7 * ((3:ℂ) • symmetrize T) ![a • k 0, a • k 1, a^6 • k 2] j
  have hSym : Ordered (cartesian c (symmetrize u)) := by
    rw [fastTimed_cartesian_symmetrize]
    have hs := ordered_symmetrize hOrd
    exact ⟨hs.1, hs.2.2⟩
  have hNorm : normSector (cartesian c (symmetrize u)) = ‖p.inject 2 u‖ := by
    rw [fastTimed_cartesian_symmetrize, normSector, ← inject_inner p hOrd hOrd]
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm
  have hW := hImage hB hb c.mass t hSym
  have hY := softBand_exchange c (Equiv.swap 0 1) (P := P) softHard_band
    (w := W) (z := Y) hW.1 (by
      intro k hk j
      let Z := softShiftProfile c a t (symmetrize u)
      have h := softShift_average c hB hb a t u k (hsmall k hk.1 hk.2) j
      change Y k j - Z k j =
        (W k j - Z k j + (W (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1) -
          Z (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1)))/2 at h
      rw [show Z (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1) = Z k j from
        softHard_profile c a t u k j] at h
      linear_combination h)
  have hz : ∀ j, MemLp (fun k => cartesian c (P.indicator (0 : Sector 3)) k j) 2 volume := by
    intro j
    simpa only [indicator_zero', cartesian, Pi.zero_apply, zero_div] using
      (MemLp.zero' : MemLp (fun _ : Shell 3 => (0 : ℂ)) 2 volume)
  have hTest := softBand_test_le c ha' hv' hd hlegs hv₁ ((3:ℂ) • symmetrize T) (0 : Sector 3)
    (by simpa only [sub_zero, Y] using hY.1) hz
  have hComm : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  rw [Packets.trial, softRaising_entry p hB hb t (ordered_rescale c a ha' u hOrd)
    (ordered_softPacket c ha' v hV) hCut (hout v hv' hV), hComm]
  change ‖(Real.sqrt 3 : ℂ) * sectorInner (cartesian c (softPacket a v))
    (cartesian c (symmetrize T)) / a‖ ≤ _
  rw [← softShift_test_identity]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero] at hTest
  exact hTest.trans (hY.2.trans (hW.2.trans_eq (congrArg (C * ·) hNorm)))

end QG.Scalar.Scattering
