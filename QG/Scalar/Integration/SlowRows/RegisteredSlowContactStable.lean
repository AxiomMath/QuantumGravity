import QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix

/-! Removing the two total-count cuts of a contact readback. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private slow_particleCut_count from QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem slow_contact_row_input {H : Hilbert} (S : Sectors H) (m : ℕ)
    {f : Amp} (hf : Amplitude f) (v : H.E) (b : Space3) :
    countOuterRow S m hf (orderedCount S (1+m) v) b = countOuterRow S m hf v b :=
  relativeEntry_countAnnihilation_input S m (relativeEntry_countProbe_memLp hf b) v

private theorem slow_contact_row_cut {H : Hilbert} (S : Sectors H) (L m : ℕ)
    {f : Amp} (hf : Amplitude f) (v : H.E) (b : Space3) :
    countOuterRow S m hf (particleCut S L v) b =
      if 1+m ≤ L then countOuterRow S m hf v b else 0 := by
  rw [← slow_contact_row_input S m hf (particleCut S L v) b, (slow_particleCut_count S L (1+m) v).1]
  split_ifs
  · exact slow_contact_row_input S m hf v b
  · exact map_zero (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf b))

private theorem slow_contact_row_low {H : Hilbert} (S : Sectors H) {r m : ℕ}
    (hm : r < 1+m) {f : Amp} (hf : Amplitude f) {v : H.E} (hv : v ∈ orderedLow S r)
    (b : Space3) : countOuterRow S m hf v b = 0 := by
  rw [← slow_contact_row_input S m hf v b, hv (1+m) hm]
  exact map_zero (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf b))

/-- Either finite-count input fixes the relevant count range of both
outer rows, so the normalized prefix readback agrees with the full form. -/
theorem slow_contact_prefix_stable {H : Hilbert} (S : Sectors H) (ħ : ℝ) (T X : Op H)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) {r L : ℕ}
    (hRead : ∀ u v : H.E, ⟪u, X v⟫_ℂ =
      slowContactForm S ħ T C a d (particleCut S L u) (particleCut S L v))
    (hL : r+3 ≤ L) (u v : H.E) (hLow : u ∈ orderedLow S r ∨ v ∈ orderedLow S r) :
    ⟪u, X v⟫_ℂ = slowContactForm S ħ T C a d u v := by
  rw [hRead]
  unfold slowContactForm
  congr 1
  apply tsum_congr
  intro m
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    change ⟪countOuterRow S (m+3) (C.amplitude a) (particleCut S L u) b,
      countMiddleTranslate S ħ T b (countOuterRow S m (C.amplitude d) (particleCut S L v) b)⟫_ℂ =
      ⟪countOuterRow S (m+3) (C.amplitude a) u b,
        countMiddleTranslate S ħ T b (countOuterRow S m (C.amplitude d) v b)⟫_ℂ
    rw [slow_contact_row_cut S L (m+3), slow_contact_row_cut S L m]
    by_cases hm : 1+(m+3) ≤ L
    · rw [ite_eq_left hm, ite_eq_left (by omega : 1+m ≤ L)]
    · rcases hLow with hu | hv
      · have hz := slow_contact_row_low S (m := m+3) (by omega) (C.amplitude a) hu b
        simp only [ite_eq_right hm, hz, inner_zero_left]
      · have hz := slow_contact_row_low S (m := m) (by omega) (C.amplitude d) hv b
        simp only [hz, ite_self, map_zero, inner_zero_right]

end QG.Scalar.Integration.RegisteredSplitting
