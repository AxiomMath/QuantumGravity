import QG.Scalar.Laboratory.Communication.Apertures.ModulatedList
import QG.Scalar.Laboratory.Communication.Offers.PresetAperture

/-! One priced aperture for the scaled controller and both finite packet families. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing
open ScalarModel.Lab (Aperture Forty Program pricedMesh projectOn resolvedSlot)
open Canonical.InstalledSupply (packetAmp)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ Rbank η : ℝ}
  {T : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- One eventual aperture projects the fixed packets, their selected modulations
and the dilated low list exactly. Its dimension is bounded before the radius
is chosen, and the same aperture approximates the carried controller. -/
theorem UnitController.eventually_monitoredAperture
    (K : UnitController E₀ install₀ F₀ T Rbank η r)
    (b : Budget k) (freqs : Finset Forty) (low : Finset Amp)
    (hLow : ∀ g ∈ low, Annular g) {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    ∃ (radius : ℝ) (bound : ℕ), ∀ᶠ j : ℕ in atTop, ∀ E : Equipment w (physicalS j) (linkCount k),
      ∃ (d : ℕ) (Z : Aperture w j d),
        Z.R = radius ∧ d ≤ bound ∧ pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧
        Canonical.Timing.approximates Z E.modes
          (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank) τ ∧
        (∀ i, projectOn Z.f (packetAmp c b.packet j i) =ᵐ[volume] packetAmp c b.packet j i) ∧
        (∀ p ∈ freqs, ∀ i, projectOn Z.f (packetAmp c (modulatedEnvelopes b.packet p) j i) =ᵐ[volume]
          packetAmp c (modulatedEnvelopes b.packet p) j i) ∧
        (∀ g ∈ low, projectOn Z.f (dilate (physicalS j) g) =ᵐ[volume] dilate (physicalS j) g) ∧
        (d : ℝ) / Z.R ^ 2 ≤ α := by
  classical
  let eLow := Fintype.equivFin ↥low
  let extra (i : Fin (Fintype.card ↥low)) := (eLow.symm i).val
  obtain ⟨mLow, Rlow, hRlow, hPreset⟩ :=
    K.eventually_presetAperture (w := w) extra
      (fun i => hLow (eLow.symm i).val (eLow.symm i).property) hτ
  obtain ⟨Rhigh, _, hHigh⟩ := eventually_resolved_modulated_list x b freqs
  let eFreq := Fintype.equivFin ↥freqs
  let nHigh (_ : Fin 40) := Fintype.card ↥freqs + 1
  let bound := mLow + Fintype.card ↥low + ∑ l, nHigh l
  let R := max (max Rlow Rhigh) (Real.sqrt ((bound : ℝ) / α))
  have hLowR : Rlow ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hHighR : Rhigh ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR : 0 < R := zero_lt_one.trans_le (hRlow.trans hLowR)
  have hQuot : (bound : ℝ) / α ≤ R ^ 2 := by
    calc
      _ = (Real.sqrt ((bound : ℝ) / α)) ^ 2 :=
        (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hα.le)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hRatio : (bound : ℝ) / R ^ 2 ≤ α :=
    (div_le_iff₀ (sq_pos_of_pos hR)).2 (by
      rw [mul_comm]
      exact (div_le_iff₀ hα).mp hQuot)
  let paid : Budget k := { b with radius := R, dimension := bound }
  refine ⟨R, bound, ?_⟩
  filter_upwards [hPreset, hHigh, paid.eventually_ready] with j hPresetJ hHighJ hPaid E
  obtain ⟨hBase, hMod⟩ := hHighJ R hHighR
  let high (i : Fin 40) : Fin (nHigh i) → Amp :=
    Fin.cases (packetAmp c b.packet j i)
      (fun a => packetAmp c (modulatedEnvelopes b.packet (eFreq.symm a).val) j i)
  have hSlot (i : Fin 40) (a : Fin (nHigh i)) : resolvedSlot c j R (high i a) (some i) := by
    refine Fin.cases ?_ (fun t => ?_) a
    · simpa only [high, Fin.cases_zero] using (hBase i).1
    · simpa only [high, Fin.cases_succ] using hMod _ (eFreq.symm t).property i
  have hNonzero (i : Fin 40) : ∃ a, ampLp (high i a) ≠ 0 :=
    ⟨0, by simpa only [high, Fin.cases_zero] using (hBase i).2⟩
  obtain ⟨P, Z, hBound, _, hRadius, _, hHighExact, hLowExact, hApprox⟩ :=
    hPresetJ E R hLowR nHigh high hSlot hNonzero
  refine ⟨P.d, Z, hRadius, hBound, paid.priced hPaid Z hRadius.le hBound, hApprox, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [high, Fin.cases_zero] using hHighExact i 0
  · intro p hp i
    simpa only [high, Fin.cases_succ, Equiv.symm_apply_apply] using
      hHighExact i (eFreq ⟨p, hp⟩).succ
  · intro g hg
    simpa only [extra, Equiv.symm_apply_apply] using hLowExact (eLow ⟨g, hg⟩)
  · rw [hRadius]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hBound) (sq_nonneg R)).trans hRatio

end QG.Scalar.Measurements.Laboratory
