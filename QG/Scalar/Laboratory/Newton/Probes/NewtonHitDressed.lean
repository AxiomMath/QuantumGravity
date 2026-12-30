import QG.Scalar.Laboratory.Newton.Probes.NewtonHitHidden
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSpectral
import QG.Scalar.Integration.LocalTests.RegisteredBandTests
import QG.Scalar.Integration.Placement.RegisteredVacancyColour

/-! Hidden rows and visible carrier tests preserve high selected columns. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (outerHiddenBand_measurable)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hit_columns_hidden {ι : Type} {V : Set Space3} {n k visible i : ℕ}
    {X : ι → Op completedHilbert} (hX : NewtonHitColumns V n k X)
    {c : Constants} {K : ℕ → ℕ → Op completedHilbert} {C : ℝ} (hK : Hidden c visible K C)
    (hi : visible ≤ i) (act : ActsOnHidden c (outerHiddenBand_measurable c i) n (K n i))
    (hV : ∀ p ∈ V, (r i ^ 4)⁻¹ ≤ frequency c p) :
    NewtonHitColumns V (n+1) k (fun t => K n i * X t) := by
  have hCut : newtonHitQ (n+1) * (K n i * newtonHitQ n) = K n i * newtonHitQ n := by
    ext v
    exact (hK.step i hi n (newtonHitQ n v) (newtonHitQ_count c n v)).1
  apply hX.fixed (K n i) hCut
  intro R hR
  have hComm : (K n i * R - R * K n i) * newtonHitQ n = 0 := by
    obtain ⟨d, e, he, ho, hs, rfl⟩ := hR
    refine newton_hit_occupation_tail_hidden (outerHiddenBand_measurable c i) e he ho ?_ k act
    intro s
    filter_upwards [hs s] with p hp hpHidden
    change ¬ ¬ frequency c p < (r i ^ 4)⁻¹ at hpHidden
    exact hp (fun hpV => (not_not.mp hpHidden).not_ge (hV p hpV))
  have hFlip : (K n i * R) * newtonHitQ n = (R * K n i) * newtonHitQ n :=
    sub_eq_zero.mp (by simpa only [sub_mul] using hComm)
  have hMove : K n i * (R * newtonHitQ n) =
      (R * newtonHitQ (n+1)) * (K n i * newtonHitQ n) := by
    rw [← mul_assoc, hFlip, mul_assoc R (K n i), mul_assoc R (newtonHitQ (n+1)), hCut]
  rw [hMove]
  exact (hR.uniform (ι := ι) (n+1)).mul_const (K n i * newtonHitQ n)

/-- The finite visible sum of dressed hidden rows raises the count cut
by one and preserves the selected occupation margin. -/
theorem NewtonHitColumns.dressed {ι : Type} {V : Set Space3} {n k visible j : ℕ}
    {X : ι → Op completedHilbert} (hX : NewtonHitColumns V n k X)
    {c : Constants} (stage : ℕ → ℕ) {K : ℕ → ℕ → Op completedHilbert}
    {C : ℝ} (hK : Hidden c visible K C)
    (acts : ∀ i ≥ visible, ∀ m, ActsOnHidden c (outerHiddenBand_measurable c i) m (K m i))
    (hV : V ⊆ nearBand c j) (I : Finset ℕ)
    (hI : ∀ i ∈ I, visible ≤ i ∧ (r j)^3 ≤ (r i)^4) :
    NewtonHitColumns V (n+1) k (fun t => visibleSum c visible stage K I n * X t) := by
  let P i := outerVisibleCarrierProjection completedSectors c visible i stage
  have hTerm (i : ℕ) (hi : i ∈ I) :
      NewtonHitColumns V (n+1) k (fun t => P i * (K n i * (P i * X t))) := by
    obtain ⟨hVisible, hPower⟩ := hI i hi
    have hj : 0 < r j := by unfold r; positivity
    have hFreq : ∀ p ∈ V, (r i ^ 4)⁻¹ ≤ frequency c p :=
      fun p hp => (inv_anti₀ (pow_pos hj 3) hPower).trans (hV hp).1
    have hInput := hX.visible c visible i stage hFreq
    have hHidden := hit_columns_hidden hInput hK hVisible (acts i hVisible n) hFreq
    exact hHidden.visible c visible i stage hFreq
  simpa only [visibleSum, Finset.sum_mul, mul_assoc, P] using
    NewtonHitColumns.sum I (fun i t => P i * (K n i * (P i * X t))) hTerm

end QG.Scalar.Laboratory
