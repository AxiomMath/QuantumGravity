import QG.Scalar.Scattering.Trees.Vertices.FastFiveSplice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Shifts.HardShiftGatedSupport

/-! Reading the soft angular series on the free packet states. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.LogMass Canonical.ActiveBands

open private fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : Canonical.ActiveBands.Data} {B : ℝ}
  {U V : Set (Shell 2)} {F : Set (Sector 2)} {r : ℝ}

/-- At small positive dilation, the two free packet states lie in the
three-particle cut, and the insertion derivatives read the angular series
with the forward and skew-adjoint signs. -/
theorem softFree_splice (D : Canonical.LowerClock.Data p A ϑ d B)
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] 0, ∀ u ∈ F, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v → ∀ t y,
      let X := x.F.free t (p.trial a u)
      let Y := x.F.free t (p.inject 3 (softPacket a v))
      HasSum (fun j => Canonical.RadialForms.active p ϑ (some (width d j)) (block d A c j 2 3)
        (labTimedSector (t / c.hbar) (rescalePacket a (symmetrize u)))
        (labTimedSector (t / c.hbar) (symmetrize (softPacket a v)))) y →
      ∃ g f, HasDerivAt (fun s => D.insert.run s X) g 0 ∧
        HasDerivAt (fun s => D.insert.run s Y) f 0 ∧ ⟪Y, g⟫_ℂ = y ∧ ⟪X, f⟫_ℂ = -conj y := by
  obtain ⟨δ, hδ, hU, _, _⟩ := h.2.2
  have hLegU (k : Shell 2) (hk : k ∈ U) (j : Fin 2) : δ ≤ ‖k j‖ := (hU k hk).1 j
  have hB := D.shifts.small.1
  have hLeft := fastTrial_free_cut p le_rfl h.1 hδ hLegU hB
  obtain ⟨hQ, ⟨η, hη, hLegQ⟩, _, ⟨E, hE, hEnergy⟩⟩ := softBand_data (R := R) h hr
  have hRight := softPacket_cut p hB hE hEnergy
  obtain ⟨_, _, hTimed⟩ := fastTimed_uniform_norm p h.1 hδ hLegU hF
  filter_upwards [self_mem_nhdsWithin, hLeft, hRight] with a ha hLeftA hRightA
  intro u hu v hv t y X Y hy
  have ha' : 0 < a := ha
  obtain ⟨hX, hX₀, hCutX⟩ := hLeftA u (hF.1 u hu).1 (hF.1 u hu).2.1 t
  have hOrd := ordered_cartesian_supported c hQ
    (fun k hk j => norm_pos_iff.mp (hη.trans_le (hLegQ k hk j))) hv
  let w := softPacket a v
  have hRaw : Ordered (cartesian c w) := ordered_softPacket c ha' v hOrd
  have hSym : Ordered (cartesian c (symmetrize w)) := by
    rw [fastTimed_cartesian_symmetrize]
    have hS := ordered_symmetrize hRaw
    exact ⟨hS.1, hS.2.2⟩
  have hWave : x.F.wave 3 (p.inject 3 w) =ᵐ[volume] cartesian c (symmetrize w) := by
    rw [fastTimed_cartesian_symmetrize]
    exact p.same 3 w hRaw
  have hY : x.F.wave 3 Y =ᵐ[volume] cartesian c (labTimedSector (t / c.hbar) (symmetrize w)) := by
    have hTime : c.hbar * (t / c.hbar) = t := by
      rw [mul_comm c.hbar, div_mul_cancel₀ _ c.quantum.ne']
    simpa only [Y, w, hTime] using fastRadial_lab_wave hWave (t / c.hbar)
  have hY₀ (m : ℕ) (hm : 3 ≠ m) : x.F.wave m Y =ᵐ[volume] 0 := by
    filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) m (p.inject 3 w),
      p.others 3 w hRaw m hm] with k hFree hZero
    change x.F.wave m Y k =
      forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave m (p.inject 3 w) k at hFree
    change x.F.wave m (p.inject 3 w) k = 0 at hZero
    change x.F.wave m Y k = 0
    simpa only [hZero, smul_zero] using hFree
  have hCutY : Canonical.LowerClock.cut x B 3 Y = Y := by
    change Canonical.LowerClock.cut x B 3 (x.F.free t (p.inject 3 w)) =
      x.F.free t (p.inject 3 w)
    rw [lowerClock_cut_free, hRightA v hv hOrd]
  have hCountY : finiteCount x 3 Y :=
    (finiteCount_iff 3 Y).mpr fun m hm => hY₀ m (ne_of_lt hm)
  exact fastSplice_derivative D (by decide) X Y ((hTimed a ha' u hu).2 (t / c.hbar)).1
    (ordered_cartesian_labTimed c (t / c.hbar) hSym) hX hY hX₀ hY₀
    (hCutX 3 (by decide)) ⟨hCountY, hCutY⟩ hy

end QG.Scalar.Scattering
