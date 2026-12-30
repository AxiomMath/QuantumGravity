import QG.Scalar.Laboratory.Communication.Apertures.ModulatedHigh
import QG.Scalar.Laboratory.Communication.Controllers.Preplacement

/-! A fixed finite family of modulations has one common high-slot radius. -/

noncomputable section

open Filter
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (Forty resolvedSlot)
open Canonical.InstalledSupply (packetAmp)

set_option autoImplicit false

private theorem resolvedHigh_mono {c : Constants} {j : ℕ} {R R' : ℝ}
    {f : Amp} {i : Fin 40} (h : resolvedSlot c j R f (some i)) (hR : R ≤ R') :
    resolvedSlot c j R' f (some i) :=
  ⟨h.1, fun z hz => ⟨((h.2 z hz).1).trans hR, (h.2 z hz).2⟩⟩

/-- The unmodulated packet supplies a nonzero column in each slot. All
the requested modulations resolve in those same slots at a common radius
chosen independently of the physical index. -/
theorem eventually_resolved_modulated_list {c : Constants} (x : Realized c)
    {k : ℕ} (b : Budget k) (freqs : Finset Forty) :
    ∃ R₀ ≥ (1 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ R ≥ R₀,
      (∀ i, resolvedSlot c j R (packetAmp c b.packet j i) (some i) ∧
        ampLp (packetAmp c b.packet j i) ≠ 0) ∧
      (∀ p ∈ freqs, ∀ i, resolvedSlot c j R
        (packetAmp c (modulatedEnvelopes b.packet p) j i) (some i)) := by
  classical
  obtain ⟨C, _, hBase⟩ := QG.Scalar.Laboratory.eventually_labAperture_highModes x
  choose Rmod hRmod hMod using fun p : Forty => eventually_modulated_packet_high x b.pos p
  let Rbase := max 1 (C / b.width)
  let R₀ := Rbase + ∑ p ∈ freqs, Rmod p
  have hRbase : Rbase ≤ R₀ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => zero_le_one.trans (hRmod p))
  have hModAll := (eventually_all_finite freqs.finite_toSet).mpr (fun p _ => hMod p)
  have hWidth : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ b.width :=
    b.eventually_ready.mono fun _ hj => hj.2.1
  refine ⟨R₀, (le_max_left _ _).trans hRbase, ?_⟩
  filter_upwards [hBase (fun _ => b.width) (fun _ => b.pos) hWidth, hModAll] with
    j hBaseJ hModJ R hR
  refine ⟨fun i => ⟨resolvedHigh_mono (hBaseJ.1 i) (hRbase.trans hR), ?_⟩,
    fun p hp i => ?_⟩
  · have hAmp : Amplitude (packetAmp c b.packet j i) := (hBaseJ.1 i).1.1
    have hPair : pairAmp (packetAmp c b.packet j i) (packetAmp c b.packet j i) = 1 :=
      (hBaseJ.2 i i).trans (ite_eq_left rfl)
    intro hZero
    have hInner := ampLp_inner hAmp hAmp
    rw [hZero, inner_zero_left, hPair] at hInner
    exact zero_ne_one hInner
  · have hRad : Rmod p ≤ R₀ :=
      (Finset.single_le_sum (fun a _ => zero_le_one.trans (hRmod a)) hp).trans
        (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _)))
    exact resolvedHigh_mono ((hModJ p hp).1 i) (hRad.trans hR)

end QG.Scalar.Measurements.Laboratory
