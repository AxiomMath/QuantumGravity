import QG.Scalar.Laboratory.Communication.Apertures.CompactTests
import QG.Scalar.Laboratory.Communication.Apertures.PacketNumber
import QG.Scalar.Laboratory.Communication.Apertures.MonitoredAperture
import QG.Scalar.Laboratory.Communication.Apertures.ApertureDilation
import QG.Scalar.Laboratory.Communication.Apertures.ApertureFailureGraph

/-! One priced aperture performs the finite position tests for every
admissible band reader, before choosing the physical placement. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing
open ScalarModel.Lab (Aperture Program pricedMesh)
open Canonical.InstalledSupply (packetAmp)

set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- The graph bound first fixes the ratio of dimension to squared radius.
The aperture uses a single low list and all high modulation labels. -/
theorem UnitController.eventually_packetTests (K : UnitController E₀ install₀ F₀ P R η r)
    (b : Budget k) (I : Finset (PacketTest x)) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    ∃ (radius : ℝ) (bound : ℕ), ∀ᶠ j : ℕ in atTop, ∀ E : Equipment w (physicalS j) (linkCount k),
      ∃ (d : ℕ) (Z : Aperture w j d),
        Z.R = radius ∧ d ≤ bound ∧ pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧
        Canonical.Timing.approximates Z E.modes
          (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank) τ ∧
        ∀ {T : x.H.E →L[ℂ] FrameSpace x.H}, BandReader x E₀.B j T →
        ∀ (H : Hilbert) (V : x.H.E →L[ℂ] H.E),
          (∀ v, ev v (apertureFailure Z) = ((‖V v‖ ^ 2 : ℝ) : ℂ)) →
          ∀ i ∈ I, ‖V (x.J (insertPacket T (modulatedEnvelopes b.packet i.freq) j
            (E₀.B.scaling (physicalS j) i.v)))‖ ≤ γ := by
  have hF := PresetScale.unit_fock E₀
  obtain ⟨C, hC, hGraph⟩ := aperture_failure_number_graph_price E₀.a E₀.B E₀.b E₀.hx w
  have hSet := (I.finite_toSet.image PacketTest.v).isCompact
  obtain ⟨l, g, hg, hLeak⟩ :=
    exists_aperture_dilated_packet_bound (w := w) E₀.B hF hSet (half_pos hγ)
  let low := Finset.univ.image g
  have hLow : ∀ u ∈ low, Annular u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hg i
  let D := 1 + ∑ i ∈ I, (80 * ‖i.z‖)^2
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let α := (γ / 2)^2 / (C * D)
  have hα : 0 < α := by unfold α; positivity
  let freqs := I.image PacketTest.freq
  obtain ⟨radius,bound,hA⟩ := K.eventually_monitoredAperture (w := w) b freqs low hLow hτ hα
  choose R₀ _ hAll using fun p => eventually_modulated_packet_high x b.pos p
  have hHigh := (eventually_all_finite freqs.finite_toSet).mpr (fun p _ => hAll p)
  refine ⟨radius, bound, ?_⟩
  filter_upwards [hA, hLeak, hHigh] with j hA hLeak hHigh E
  obtain ⟨d, Z, hRadius, hBoundD, hMesh, hApprox, _, hFixed, hFixedLow, hPrice⟩ := hA E
  refine ⟨d, Z, hRadius, hBoundD, hMesh, hApprox, fun {T} hT H V hV i hi => ?_⟩
  let A := modulatedEnvelopes b.packet i.freq
  let v := insertPacket T A j (E₀.B.scaling (physicalS j) i.v)
  have hi' : i.freq ∈ freqs := Finset.mem_image_of_mem _ hi
  have hPlane : ‖(1 - Z.P) v‖ ≤ γ / 2 :=
    hLeak A hT Z (hHigh _ hi').2 (fun u => ((hHigh _ hi').1 u).1.1)
      (fun u => hFixedLow (g u) (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      (hFixed _ hi') i.v ⟨i, hi, rfl⟩
  have hN := i.graph
  rw [hF] at hN
  obtain ⟨z, hz, hz'⟩ := hT.scaled_insertPacket_graph A hN
  rw [← hF] at hz
  have hBound : ‖z‖ ^ 2 ≤ D := (pow_le_pow_left₀ (norm_nonneg _) hz' 2).trans
    ((Finset.single_le_sum (f := fun u : PacketTest x => (80 * ‖u.z‖)^2)
      (fun _ _ => sq_nonneg _) hi).trans (le_add_of_nonneg_left zero_le_one))
  have hTail : C * d * ‖z‖ ^ 2 / Z.R ^ 2 ≤ (γ / 2)^2 := calc
    _ = ((d : ℝ) / Z.R ^ 2) * (C * ‖z‖ ^ 2) := by ring
    _ ≤ α * (C * D) := mul_le_mul hPrice (mul_le_mul_of_nonneg_left hBound hC.le)
      (by positivity) hα.le
    _ = _ := div_mul_cancel₀ _ (mul_pos hC hD).ne'
  apply le_of_sq_le_sq _ hγ.le
  exact (hGraph j d Z H V hV hz).trans
    ((add_le_add (pow_le_pow_left₀ (norm_nonneg _) hPlane 2) hTail).trans (by nlinarith))

end QG.Scalar.Measurements.Laboratory
