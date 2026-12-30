import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardCompact
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRaising

/-! The outgoing timed shift applied to the normalized hard tree section. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {r R B : ℝ}

/-- The entire permutation orbit is kept before passing through the physical injection. -/
def softHardOutput (c : Constants) (V : Set (Shell 2)) (u : Sector 2) : Sector 2 :=
  (permutedShellSet V).indicator (softHardSection c u)

theorem softHard_enclosure (hUV : Hard U V) : Hard U (permutedShellSet V) := by
  obtain ⟨_,hV,δ,hδ,hU,hV',hlegs⟩ := hard_permutedShellSet hUV
  exact ⟨hUV.1,hV,δ,hδ,fun k hk => hU k ⟨Equiv.refl _,hk⟩,hV',
    fun k hk => hlegs k ⟨Equiv.refl _,hk⟩⟩

theorem softHardOutput_ordered (hUV : Hard U V) (hF : SmoothPackets c F U)
    {u : Sector 2} (hu : u ∈ F) :
    supported (permutedShellSet V) (softHardOutput c V u) ∧
      Ordered (cartesian c (softHardOutput c V u)) := by
  have h := softHard_enclosure hUV
  have hs := softHard_output_supported h hF hu
  exact ⟨hs,(hard_cartesian c h (hF.1 u hu).1 hs).2⟩

theorem softHardOutput_eq (c : Constants) (u : Sector 2) {q : Shell 2} (hq : q ∈ V) :
    softHardOutput c V u q = softHardSection c u q :=
  indicator_of_mem (show q ∈ permutedShellSet V from ⟨Equiv.refl _,hq⟩) _

/-- No restriction on the ratio of the signed soft clock to the log width
is needed. The test may vary arbitrarily inside the ordered unit ball. -/
theorem hardShift_soft_outgoing (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hUV : Hard U V) (hr : 0 < r) (hrR : r ≤ R)
    (hF : SmoothPackets c F U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ u ∈ F,
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        let w := softHardOutput c V u
        ‖⟪p.inject 3 (softPacket a v),
            delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a w)⟫_ℂ / a -
          (∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) * softShiftProfile c a t w k i)‖ < ε := by
  let G := softHardOutput c V '' F
  have hH := softHard_enclosure hUV
  obtain ⟨δ,hδ,_,hleg,_⟩ := hH.2.2
  have hs (w : Sector 2) (hw : w ∈ G) :
      supported (permutedShellSet V) w ∧ Ordered (cartesian c w) := by
    obtain ⟨u,hu,rfl⟩ := hw
    exact softHardOutput_ordered hUV hF hu
  have hK := softPacket_family p (F := G) (fun w hw => (hs w hw).2)
    (softHard_output_compact p hH hF)
  filter_upwards [hardShift_soft_raising p hB hb hUV hr hrR hH.2.1 hδ
    (fun k hk => (hleg k hk).1) (fun w hw => (hs w hw).1) hK hε] with a ha t u hu
  have h := ha t (softHardOutput c V u) (mem_image_of_mem _ hu)
  rw [show symmetrize (softHardOutput c V u) = softHardOutput c V u from
    softHard_output_symmetrize c V u] at h
  exact h

end QG.Scalar.Scattering
