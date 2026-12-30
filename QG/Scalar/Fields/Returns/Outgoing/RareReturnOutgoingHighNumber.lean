import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingSignedGenerator
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockNumberTransport

/-! The strict high-energy incident column of a soft input has high occupation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private markedEnergyOccupation_cut_support from QG.Scalar.Fields.Operators.MarkedNumberSaving
open private energy_bounded_wave from QG.Boson.JointFlight

variable {H : Hilbert}

private theorem highIncident_energy_event (S : Sectors H) (h d : ℝ) (u : H.E) :
    ((markedEnergyOccupation h).spectral S).P (Prod.fst ⁻¹' Ioi d) u =
      (S.fock h).energy.P (Ioi d) u := by
  have hd : MeasurableSet (Ioi d) := measurableSet_Ioi
  have hD : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioi d) := hd.preimage measurable_fst
  apply S.ext
  intro n
  have hE := energy_bounded_wave S (h := h) (indBB hd) n u
  rw [boundedInd _ hd] at hE
  filter_upwards [(markedEnergyOccupation h).spectral_event S _ hD n u, hE] with k hk he
  rw [hk, he]
  change (if (freeTotal h k).1 ∈ Ioi d then S.wave n u k else 0) =
    (ind (Ioi d) (freeTotal h k).1) • S.wave n u k
  by_cases hd' : (freeTotal h k).1 ∈ Ioi d <;> simp [ind, hd']

private theorem highIncident_soft (S : Sectors H) {h B : ℝ} (d : ℝ) {u : H.E}
    (hSoft : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < h * ‖k i‖) → S.wave n u k = 0) :
    ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < h * ‖k i‖) →
      S.wave n ((S.fock h).energy.P (Ioi d) u) k = 0 := by
  intro n
  have hE := energy_bounded_wave S (h := h) (indBB (measurableSet_Ioi (a := d))) n u
  rw [boundedInd _ measurableSet_Ioi] at hE
  filter_upwards [hE, hSoft n] with k he hs hk
  rw [he, hs hk, smul_zero]

/-- Above a fixed positive incident energy, the almost-everywhere
one-leg energy cap gives a uniform inverse occupation gain. Additional
inverse powers absorb a prescribed polynomial energy loss. -/
theorem rareReturn_outgoing_high_marked_number (S : Sectors H) {h B d : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hd : 0 < d) (m j : ℕ) {u : H.E}
    (hSoft : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < h * ‖k i‖) → S.wave n u k = 0) :
    let v := (S.fock h).energy.P (Ioi d) u
    let M := (markedEnergyOccupation h).spectral S
    ∃ z, Graph (M.mult (markedNumberSavingSymbol m (m+j))) v z ∧
      ‖z‖ ≤ (max 1 B)^m * (B/d)^j * ‖v‖ := by
  intro v M
  let Q : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi d
  have hQ : MeasurableSet Q := measurableSet_Ioi.preimage measurable_fst
  have hHigh : ∀ᵐ q ∂M.law v, q ∈ Q := by
    have hProj : M.P Q u = v := highIncident_energy_event S h d u
    rw [← hProj, projLaw M hQ]
    exact ae_restrict_mem hQ
  have hC : 0 ≤ (max 1 B)^m * (B/d)^j := by positivity
  have hMeas : Measurable (markedNumberSavingSymbol m (m+j)) := by
    unfold markedNumberSavingSymbol
    fun_prop
  have hDom : ∀ᵐ q ∂M.law v,
      ‖markedNumberSavingSymbol m (m+j) q‖ ≤ ((max 1 B)^m * (B/d)^j) *
        ‖(1 : ℂ)‖ := by
    filter_upwards [hHigh, markedEnergyOccupation_cut_support S hh (highIncident_soft S d hSoft)]
      with q hq ⟨he, hn, hSoft⟩
    have hdq : d < q.1 := hq
    have hBase : 1+q.1 ≤ max 1 B * (1+q.2) := by
      have h₁ := le_max_left 1 B
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right 1 B) hn
      linarith
    have hInv : 1/(1+q.2) ≤ B/d := by
      apply (div_le_div_iff₀ (by positivity) hd).mpr
      linarith
    rw [markedNumberSavingSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_one, mul_one, pow_add, div_mul_eq_div_div, ← div_pow]
    calc
      ((1+q.1)/(1+q.2))^m / (1+q.2)^j =
          ((1+q.1)/(1+q.2))^m * (1/(1+q.2))^j := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul
        (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr hBase) m)
        (pow_le_pow_left₀ (by positivity) hInv j) (by positivity) (by positivity)
  obtain ⟨z, hz, hzN⟩ := graphOfDomination hMeas measurable_const (graphOne M v) hC hDom
  exact ⟨z, hz, hzN⟩

/-- In Hilbert order the signed high column is read with the literal
bounded inverse occupation multiplier used by the clock sources. -/
theorem rareReturn_outgoing_high_inverse_number (S : Sectors H) {h B d : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hd : 0 < d) (j : ℕ) {u : H.E}
    (hSoft : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < h * ‖k i‖) → S.wave n u k = 0) :
    let v := (S.fock h).energy.P (Ioi d) u
    ‖closingInverseNumber S h j v‖ ≤ (B/d)^j * ‖v‖ := by
  intro v
  obtain ⟨z, hz, hzN⟩ := rareReturn_outgoing_high_marked_number S hh hB hd 0 j hSoft
  have hG : Graph (((markedEnergyOccupation h).spectral S).mult (markedNumberSavingSymbol 0 (0+j)))
      v (closingInverseNumber S h j v) := by
    apply ((markedEnergyOccupation h).spectral_graph S (by unfold markedNumberSavingSymbol; fun_prop) _ _).mpr
    intro n
    have hn := (S.number_graph (hbar := h) (closingInverseNumberSymbol_borel j).1 _ _).mp
      (graphBounded _ (closingInverseNumberSymbol_borel j) v) n
    simpa only [closingInverseNumber, markedNumberSavingSymbol, markedEnergyOccupation, Nat.zero_add,
      pow_zero, closingInverseNumberSymbol, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_div] using hn
  rw [graphUnique hz hG] at hzN
  simpa only [pow_zero, one_mul] using hzN

end QG.Scalar.Fields
