import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketFamily
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRaisingEntry
import QG.Scalar.Scattering.Shifts.SoftShiftTest

/-! The actual gated raising column on the two hard labels and the soft
observation band. The input can be a precompact family of hard images. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

variable {c : Constants} {x : Realized c} (p : Packets x)
  {B : ℝ} {U V : Set (Shell 2)} {r R : ℝ}

/-- Both count-three cuts are automatic at small dilation. The
normalized comparison is uniform in signed time, the family of ordered
inputs and the full supported Cartesian unit ball. -/
theorem hardShift_soft_raising (hB : 0 < B) (hb : B ≤ c.mass / 2)
    (hUV : Hard U V) (hr : 0 < r) (hrR : r ≤ R)
    {Q : Set (Shell 2)} (hQ : IsCompact Q) {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ k ∈ Q, ∀ i, δ ≤ ‖k i‖)
    {F : Set (Sector 2)} (hF : ∀ u ∈ F, supported Q u)
    (hK : ∃ G, PacketCompact c G ∧ symmetrize '' F ⊆ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ u ∈ F,
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        ‖⟪p.inject 3 (softPacket a v),
            delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)⟫_ℂ / a -
          (∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) *
            softShiftProfile c a t (symmetrize u) k i)‖ < ε := by
  have hOrd (u) (hu : u ∈ F) := ordered_cartesian_supported c hQ
    (fun k hk i => norm_pos_iff.mp (hδ.trans_le (hleg k hk i))) (hF u hu)
  obtain ⟨G,hG,henclose⟩ := hK
  obtain ⟨hP,⟨d,hd,hlegs⟩,_,⟨C,hC,hEnergy⟩⟩ := softBand_data (R := R) hUV hr
  filter_upwards [self_mem_nhdsWithin,hardShift_soft_test hB hb hUV hr hrR hG hε,
    fastTrial_free_cut p (by decide : 2 ≤ 2) hQ hδ hleg hB,
    softPacket_cut p hB hC hEnergy] with a ha htest hin hout t u hu v hv hv₁
  have ha' : 0 < a := ha
  have h₀ := (hin u (hF u hu) (hOrd u hu) 0).2.2 3 (by decide) |>.2
  rw [lowerClock_free_zero] at h₀
  change LowerClock.cut x B 3 (p.trial a u) = p.trial a u at h₀
  have hV := ordered_cartesian_supported c hP
    (fun k hk i => norm_pos_iff.mp (hd.trans_le (hlegs k hk i))) hv
  rw [Packets.trial, softRaising_entry p hB hb t (ordered_rescale c a ha' u (hOrd u hu))
    (ordered_softPacket c ha' v hV) h₀ (hout v hv hV)]
  have hComm : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  rw [hComm]
  exact htest t u (henclose (mem_image_of_mem _ hu)) v hv hv₁

/-- In particular the exact smooth incident family of the soft
experiment satisfies the divided raising comparison. -/
theorem hardShift_soft_incident (hB : 0 < B) (hb : B ≤ c.mass / 2)
    (hUV : Hard U V) (hr : 0 < r) (hrR : r ≤ R)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ u ∈ F,
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        ‖⟪p.inject 3 (softPacket a v),
            delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)⟫_ℂ / a -
          (∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) *
            softShiftProfile c a t (symmetrize u) k i)‖ < ε := by
  obtain ⟨δ,hδ,hlegs,_⟩ := hUV.2.2
  have h₁ k hk := (hlegs k hk).1
  exact hardShift_soft_raising p hB hb hUV hr hrR hUV.1 hδ h₁
    (fun u hu => (hF.1 u hu).1) (softPacket_smooth p hUV.1 hδ h₁ hF) hε

end QG.Scalar.Scattering
