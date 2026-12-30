import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourVacuum

/-! Sharp vacuum projections for nested unions of physical momentum bands. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- A vector with no occupation in a measurable band also has no
occupation in any measurable sub-band, in the exact spectral calculus
on the original momentum lists. -/
theorem wickVertexDyadic_annularVacuum_absorb {H : Hilbert} (S : Sectors H)
    {A B : Set Space3} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    let PA := ((relativeEntry_countBandNumber A hA).spectral S).P (Iio 1)
    let PB := ((relativeEntry_countBandNumber B hB).spectral S).P (Iio 1)
    PA.comp PB = PB ∧ PB.comp PA = PB := by
  intro PA PB
  classical
  let a := relativeEntry_countBandNumber A hA
  let b := relativeEntry_countBandNumber B hB
  have hCount (n : ℕ) (k : Shell n) : a.value n k ≤ b.value n k := by
    change (∑ i, if k i ∈ A then (1 : ℝ) else 0) ≤ ∑ i, if k i ∈ B then (1 : ℝ) else 0
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : k i ∈ A
    · simp [hi, hAB hi]
    · by_cases hj : k i ∈ B <;> simp [hi, hj]
  have hLeft : PA.comp PB = PB := by
    ext v
    apply S.ext
    intro n
    change S.wave n (PA (PB v)) =ᵐ[volume] S.wave n (PB v)
    filter_upwards [a.spectral_event S (Iio 1) measurableSet_Iio n (PB v),
      b.spectral_event S (Iio 1) measurableSet_Iio n v] with k hk hkv
    rw [hk]
    by_cases hb : b.value n k ∈ Iio (1 : ℝ)
    · have ha : a.value n k ∈ Iio (1 : ℝ) := (hCount n k).trans_lt hb
      rw [ite_eq_left ha]
    · rw [show S.wave n (PB v) k = 0 from hkv.trans (ite_eq_right hb), ite_self]
  have hAdj := congrArg ContinuousLinearMap.adjoint hLeft
  simp only [ContinuousLinearMap.adjoint_comp, show PA.adjoint = PA from
    (a.spectral S).symm _ measurableSet_Iio, show PB.adjoint = PB from
    (b.spectral S).symm _ measurableSet_Iio] at hAdj
  exact ⟨hLeft, hAdj⟩

/-- The projected shell vanishes on both ends of the sharp vacuum
projection for every band containing its physical active annulus. -/
theorem wickVertexDyadic_projectedShell_largerVacuum {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {B : Set Space3} (hB : MeasurableSet B)
    (hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} ⊆ B) :
    let PB := ((relativeEntry_countBandNumber B hB).spectral S).P (Iio 1)
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    M.comp PB = 0 ∧ PB.comp M = 0 := by
  intro PB M
  let A := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have hA : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  let PA := ((relativeEntry_countBandNumber A hA).spectral S).P (Iio 1)
  have hAbsorb : PA.comp PB = PB ∧ PB.comp PA = PB :=
    wickVertexDyadic_annularVacuum_absorb S hA hB hAnn
  have ⟨hLeft, hRight⟩ : M.comp PA = 0 ∧ PA.comp M = 0 :=
    wickVertexDyadic_projectedShell_annulusVacuum C c R ρ hs hℓ I hI S cap F hF hCap D wE wSq U hU
  constructor
  · rw [← hAbsorb.1, ← ContinuousLinearMap.comp_assoc, hLeft, ContinuousLinearMap.zero_comp]
  · rw [← hAbsorb.2, ContinuousLinearMap.comp_assoc, hRight, ContinuousLinearMap.comp_zero]

end QG.Scalar.Fields
