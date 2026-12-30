import QG.Scalar.Fields.Energy.Traces.RegularCoherentFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

/-! The active count on the actual regular plateau uses the divided-ladder estimate. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Scalar.Scattering

open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

/-- On a nonzero cut sector wave, any set of legs in the active annulus is
bounded by the actual active spectral cutoff. The remaining legs are unrestricted. -/
theorem regularActiveCount_le {H : Hilbert} (S : Sectors H) (c : Constants) (s : Schedule)
    (j n : ℕ) (wide : Plateau) (v : H.E) {L : ℝ} (hL : 0 < L) :
    let D := activeObservable c (s.band j) (r j)
    let η := wide.window (D.spectral S) j 1
    ∀ᵐ q ∂volume, ∀ p : Spins n, S.wave n (η v) q p ≠ 0 →
      ∀ I : Finset (Fin n),
        (∀ i ∈ I, L / r j ≤ frequency c (q i) ∧
          r j * frequency c (q i) ≤ (s.band j) ^ 2) →
        (I.card : ℝ) ≤ (2 * wide.edge j / L) * (r j) ^ 2 := by
  let D := activeObservable c (s.band j) (r j)
  let η := wide.window (D.spectral S) j 1
  have hr : 0 < r j := by unfold r; positivity
  change ∀ᵐ q ∂volume, ∀ p : Spins n, S.wave n (η v) q p ≠ 0 → _
  filter_upwards [D.spectral_bounded S (plateauWindow_borel wide j 1) n v]
    with q hq
  intro p hp I hI
  have hs : D.value n q ≤ 2 * wide.edge j := by
    by_contra! hn
    have hzero := (wide.smooth j).2.2.2.2.2 (D.value n q) hn.le
    apply hp
    have hq' := congrFun hq p
    simpa only [η, Plateau.window, div_one, hzero, sub_self, Complex.ofReal_zero,
      Pi.smul_apply, zero_smul] using hq'
  let w (i : Fin n) := r j * scaledEdge (s.band j) (r j) (frequency c (q i))
  have hw (i : Fin n) : 0 ≤ w i := by
    apply mul_nonneg hr.le
    unfold scaledEdge
    split
    · exact div_nonneg (frequency_nonneg c (q i)) hr.le
    · exact le_rfl
  have hI' (i : Fin n) (hi : i ∈ I) : L / r j ≤ w i := by
    unfold w scaledEdge
    rw [ite_eq_left (hI i hi).2, mul_div_cancel₀ _ hr.ne']
    exact (hI i hi).1
  have htotal : ∑ i, w i ≤ 4 * (wide.edge j / 2) * r j := by
    simp only [w, ← Finset.mul_sum]
    change r j * D.value n q ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hs hr.le]
  have hW := trialActiveCount_le I w hw hr hL hI' htotal
  exact hW.trans_eq (by ring)

end QG.Scalar.Fields
