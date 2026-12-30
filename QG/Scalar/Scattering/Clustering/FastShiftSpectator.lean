import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.Radial.RadialMotionActive

/-! The one-spectator active lift between soft tensor legs and hard tensor triples. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private physical_eq_of_cartesian_eq cartesian_zero ordered_cartesian_zero
  from QG.Scalar.Scattering.Radial.RadialMotionActive

variable {c : Constants} {x : Realized c}

private theorem fastShift_spectator_ae_zero (U : x.H.E) (a : Spins 1)
    (P : Shell 1 → Spins 1 → Prop)
    (h : ∀ᵐ k : Shell 3 ∂volume, ∀ i : Spins 3, x.F.wave 3 U k i ≠ 0 →
      P (fun j => k (Fin.natAdd 2 j)) (fun j => i (Fin.natAdd 2 j))) :
    ∀ᵐ k : Shell 1 ∂volume, ¬ P k a →
      spectator (r := 2) x U k a =ᵐ[volume] 0 := by
  have hs := Measure.ae_ae_of_ae_prod
    ((append_swap_volume_preserving 2 1).quasiMeasurePreserving.ae h)
  filter_upwards [hs] with k hk
  intro hP
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
    (inv_ne_zero c.quantum.ne')
  filter_upwards [hscale.ae hk] with q hq
  funext i
  change (jac c q : ℂ) * x.F.wave 3 U (Fin.append (c.hbar⁻¹ • q) k) (Fin.append i a) = 0
  suffices hzero : x.F.wave 3 U (Fin.append (c.hbar⁻¹ • q) k) (Fin.append i a) = 0 by
    rw [hzero, mul_zero]
  by_contra hne
  exact hP (by simpa only [Fin.append_right] using hq (Fin.append i a) hne)

private theorem fastShift_transform_ae_zero (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {u : Sector 2} (hu : Ordered (cartesian c u))
    (he : u =ᵐ[volume] 0) : transform ϑ w u =ᵐ[volume] 0 := by
  have hzero := ordered_cartesian_zero c 2
  have hpacket : u =ᵐ[occupationPacketMeasure 0] 0 :=
    he.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have htransform := occupationRadialTransform_congr c ϑ hw hu hzero hpacket
  have hzeroTransform :
      cartesian c (transform ϑ w (0 : Sector 2)) =ᵐ[volume] cartesian c (0 : Sector 2) := by
    simpa only [zero_smul, cartesian_zero] using
      occupationRadialTransform_smul c ϑ hw (n := 0) (0 : ℂ) hzero
  exact physical_eq_of_cartesian_eq (htransform.trans hzeroTransform)

/-- The one-spectator lift vanishes when every tensor leg of the first triple
is soft and all three legs of the second triple are hard tensors. -/
theorem fastShift_spectator_zero (p : Packets x) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) (K : KernelRS 2 2) (U V : x.H.E) {r : ℝ}
    (hU : ∀ᵐ k : Shell 3 ∂volume, ∀ i : Spins 3, x.F.wave 3 U k i ≠ 0 →
      ∀ j, i j ≠ sc → ‖c.hbar • k j‖ < r)
    (hV : ∀ᵐ k : Shell 3 ∂volume, ∀ i : Spins 3, x.F.wave 3 V k i ≠ 0 →
      ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖)
    (hsec : Canonical.RadialForms.Sections x (Canonical.RadialForms.active p ϑ w K)
      (Canonical.RadialForms.activeDomain p ϑ w K) 1 U V) :
    Canonical.RadialForms.lifted x (Canonical.RadialForms.active p ϑ w K) 1 U V = 0 := by
  classical
  let soft (k : Shell 1) (a : Spins 1) := a 0 ≠ sc → ‖c.hbar • k 0‖ < r
  let hard (k : Shell 1) (a : Spins 1) := a 0 ≠ sc ∧ r ≤ ‖c.hbar • k 0‖
  have hU' (a : Spins 1) := fastShift_spectator_ae_zero U a soft
    (hU.mono fun _ hk i hi => hk i hi (Fin.natAdd 2 (0 : Fin 1)))
  have hV' (a : Spins 1) := fastShift_spectator_ae_zero V a hard
    (hV.mono fun _ hk i hi => hk i hi (Fin.natAdd 2 (0 : Fin 1)))
  have hcoarea := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hcoarea (local_marginals hcoarea)
  have hEntry {u v : Sector 2} (h : u =ᵐ[volume] 0 ∨ v =ᵐ[volume] 0) :
      Canonical.RadialForms.entry p K u v = 0 := by
    apply integral_eq_zero_of_ae
    rcases h with h | h
    · filter_upwards [hL.ae h] with q hq
      simp [contraction, hq]
    · filter_upwards [hR.ae h] with q hq
      simp [contraction, hq]
  unfold Canonical.RadialForms.lifted
  refine mul_eq_zero.mpr (.inr ?_)
  apply Finset.sum_eq_zero
  intro a _
  apply integral_eq_zero_of_ae
  filter_upwards [hU' a, hV' a, (hsec a).1] with k hUk hVk hDomain
  unfold Canonical.RadialForms.active
  by_cases h : hard k a
  · have hleft := hUk (fun hs => (not_lt_of_ge h.2) (hs h.1))
    have hleftRadial := fastShift_transform_ae_zero ϑ hw hDomain.1 hleft
    simp only [hEntry (.inl hleft), hEntry (.inl hleftRadial), sub_self, zero_div, Pi.zero_apply]
  · have hright := hVk h
    have hrightRadial := fastShift_transform_ae_zero ϑ hw hDomain.2.1 hright
    simp only [hEntry (.inr hrightRadial), hEntry (.inr hright), sub_self, zero_div, Pi.zero_apply]

end QG.Scalar.Scattering
