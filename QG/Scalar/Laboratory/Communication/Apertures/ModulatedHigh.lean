import QG.Scalar.Laboratory.Communication.Apertures.ModulatedPacket
import QG.Scalar.Laboratory.Controls.LabApertureHigh

/-! A fixed position modulation preserves the forty strict high-slot
supports on the physical-stage tail, with a larger fixed radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (Envelopes Forty bandSlot resolvedSlot tone)
open Canonical.InstalledSupply (lowEdge packetAmp)
open private normalizedPacket_amp normalizedPacket_smooth from QG.Scalar.Laboratory.Controls.PacketEnvelopes

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem modulated_packetAmp_amplitude {ξ : ℝ} (hξ : 0 < ξ)
    (p : Forty) (j : ℕ) (i : Fin 40) :
    Amplitude (packetAmp c (modulatedEnvelopes (QG.Scalar.Laboratory.packetEnvelopes ξ hξ) p) j i) := by
  let E := QG.Scalar.Laboratory.packetEnvelopes ξ hξ
  refine ⟨fun a => ?_, .of_forall fun k => by simp [Screen, packetAmp, sc, tt]⟩
  rw [packetAmp_modulated]
  let q := (physicalS j * c.length)⁻¹ • p i
  have hPres := measurePreserving_add_right (volume : Measure Space3) (-q)
  simpa only [Function.comp_def, sub_eq_add_neg, q, E] using
    ((normalizedPacket_amp c hξ j i).1 a).comp_measurePreserving hPres

private theorem modulated_packetAmp_annular {ξ : ℝ} (hξ : 0 < ξ)
    (p : Forty) (j : ℕ) (i : Fin 40)
    (hSupport : ∀ k ∈ tsupport (packetAmp c (modulatedEnvelopes (QG.Scalar.Laboratory.packetEnvelopes ξ hξ) p) j i),
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)) :
    Annular (packetAmp c (modulatedEnvelopes (QG.Scalar.Laboratory.packetEnvelopes ξ hξ) p) j i) := by
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let lo := 1 / c.length
  let hi := (2 + bandSlot j i + |(j : ℝ) ^ (-3 : ℤ)|) / c.length
  have hSlot : 0 < bandSlot j i := by unfold bandSlot carrier; positivity
  have hWidth : lo < hi := (div_lt_div_iff_of_pos_right hL).2
    (by linarith [abs_nonneg ((j : ℝ) ^ (-3 : ℤ))])
  refine ⟨modulated_packetAmp_amplitude hξ p j i, ?_, lo, hi, div_pos one_pos hL, hWidth, ?_⟩
  · intro a n
    rw [packetAmp_modulated]
    exact (normalizedPacket_smooth c hξ j i a n).comp (by fun_prop)
  · intro k hk
    by_contra hne
    obtain ⟨hlo, hhi⟩ := hSupport k (subset_closure hne)
    apply hk
    refine ⟨(div_le_iff₀ hL).2 ?_, (le_div_iff₀ hL).2 ?_⟩
    · simpa only [mul_comm] using (le_max_left _ _).trans hlo
    · linarith [(abs_lt.mp hhi).2, le_abs_self ((j : ℝ) ^ (-3 : ℤ))]

/-- The translated packet has resolved high-slot geometry at one fixed
radius and meets the topological support premise for the adjoint read. -/
theorem eventually_modulated_packet_high (x : Realized c) {ξ : ℝ} (hξ : 0 < ξ) (p : Forty) :
    let E := modulatedEnvelopes (QG.Scalar.Laboratory.packetEnvelopes ξ hξ) p
    ∃ R ≥ (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      (∀ i, resolvedSlot c j R (packetAmp c E j i) (some i)) ∧
      (∀ i k, k ∈ tsupport (packetAmp c E j i) →
        lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)) := by
  dsimp only
  let E₀ := QG.Scalar.Laboratory.packetEnvelopes ξ hξ
  let E := modulatedEnvelopes E₀ p
  obtain ⟨C, _, hHigh⟩ := QG.Scalar.Laboratory.eventually_labAperture_highModes x
  let R₀ := max 1 (C / ξ)
  let R := R₀ + ∑ i, ‖p i‖
  have hR : 1 ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hWidth : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ ξ := by
    have hLim : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact (hLim.eventually_lt_const hξ).mono fun _ h => h.le
  refine ⟨R, hR, ?_⟩
  filter_upwards [hHigh (fun _ => ξ) (fun _ => hξ) hWidth, QG.Scalar.Laboratory.eventually_packetAmp_shells x E] with
    j hBase hShell
  have hSupport (i : Fin 40) (k : Space3) (hk : k ∈ tsupport (packetAmp c E j i)) :
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) :=
    ⟨(hShell.1 i k hk).1, (hShell.1 i k hk).2.1⟩
  refine ⟨fun i => ⟨modulated_packetAmp_annular hξ p j i (hSupport i), ?_⟩, hSupport⟩
  intro k hk
  have hBand := (hSupport i k (subset_closure hk)).2
  refine ⟨?_, hBand, fun a b => by simp [packetAmp, sc, tt]⟩
  let s := physicalS j * c.length
  let q := s⁻¹ • p i
  have hs : 0 < s := mul_pos (by unfold physicalS; positivity)
    (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hk₀ : k - q ∈ Function.support (packetAmp c E₀ j i) := by
    change packetAmp c E j i k ≠ 0 at hk
    rw [show E = modulatedEnvelopes E₀ p from rfl, packetAmp_modulated] at hk
    exact hk
  have hBaseDist := ((hBase.1 i).2 (k - q) hk₀).1
  have hq : s • q = p i := by
    change s • (s⁻¹ • p i) = p i
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hCentre :
      s • k - (tone (some i) * physicalS j * carrier j) • axis 2 =
        (s • (k - q) - (tone (some i) * physicalS j * carrier j) • axis 2) + p i := by
    rw [smul_sub, hq]
    abel
  change ‖s • k - (tone (some i) * physicalS j * carrier j) • axis 2‖ ≤ R
  rw [hCentre]
  exact (norm_add_le _ _).trans (add_le_add hBaseDist
    (Finset.single_le_sum (fun l _ => norm_nonneg (p l)) (Finset.mem_univ i)))

end QG.Scalar.Measurements.Laboratory
