import QG.Scalar.Integration.SlowRows.RegisteredSlowContactBlock
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

/-! The sharp annular contact operator commutes with physical translations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields QG.Spectral
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private wickSpatial_cancel wickSpatial_inner from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_spatial_add {H : Hilbert} (S : Sectors H) (hbar : ℝ)
    (x y : Space3) (u : H.E) :
    countSpatial S hbar x (countSpatial S hbar y u) = countSpatial S hbar (x+y) u := by
  simp only [countSpatial, translations_add]
  rw [show ((0, -x) : Four) + (0, -y) = (0, -(x+y)) from by simp [add_comm]]

private theorem slow_count_spatial {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : hbar ≠ 0)
    {ann : Set Space3} (ha : MeasurableSet ann) (y : Space3) (j : ℕ) (u : H.E) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    N.P {(j : ℝ)} (countSpatial S hbar y u) = countSpatial S hbar y (N.P {(j : ℝ)} u) := by
  intro N
  let A := relativeEntry_countBandNumber ann ha
  let P := N.P {(j : ℝ)}
  let U := countSpatial S hbar y
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S {(j : ℝ)} (measurableSet_singleton _) n (U u),
    countSpatial_wave S hh y n u, countSpatial_wave S hh y n (P u),
    A.spectral_event S {(j : ℝ)} (measurableSet_singleton _) n u] with k h₁ h₂ h₃ h₄
  change S.wave n (P (U u)) k = S.wave n (U (P u)) k
  change S.wave n (P (U u)) k = (if A.value n k ∈ ({(j : ℝ)} : Set ℝ) then
    S.wave n (U u) k else 0) at h₁
  change S.wave n (P u) k = (if A.value n k ∈ ({(j : ℝ)} : Set ℝ) then
    S.wave n u k else 0) at h₄
  rw [h₁, h₂, h₃, h₄]
  by_cases hj : A.value n k ∈ ({(j : ℝ)} : Set ℝ) <;> simp [hj]

private theorem slow_contact_at_zero {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : hbar ≠ 0) (A : Op H) (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (u v : H.E) (b : Space3) :
    ⟪countOuterRow S n hf u b, countMiddleTranslate S hbar A b (countOuterRow S m hg v b)⟫_ℂ =
      ⟪countOuterRow S n hf (countSpatial S hbar (-b) u) 0,
        A (countOuterRow S m hg (countSpatial S hbar (-b) v) 0)⟫_ℂ := by
  let U := countSpatial S hbar b
  let U' := countSpatial S hbar (-b)
  let x := countOuterRow S n hf (U' u) 0
  let z := countOuterRow S m hg (U' v) 0
  have hx : countOuterRow S n hf u b = U x :=
    relativeEntry_countAnnihilation_spatial S hh n hf u b
  have hz : countOuterRow S m hg v b = U z :=
    relativeEntry_countAnnihilation_spatial S hh m hg v b
  have hCancel : U' (U z) = z := by
    simpa only [neg_neg] using wickSpatial_cancel S hbar (-b) z
  rw [hx, hz]
  change ⟪U x, U (A (U' (U z)))⟫_ℂ = ⟪x, A z⟫_ℂ
  rw [hCancel]
  exact U.inner_map_map _ _

private theorem slow_contact_integral_spatial {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : hbar ≠ 0) (A : Op H) (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (u v : H.E) (y : Space3) :
    let U := countSpatial S hbar y
    (∫ b, ⟪countOuterRow S n hf (U u) b,
      countMiddleTranslate S hbar A b (countOuterRow S m hg (U v) b)⟫_ℂ) =
        ∫ b, ⟪countOuterRow S n hf u b, countMiddleTranslate S hbar A b (countOuterRow S m hg v b)⟫_ℂ := by
  intro U
  let w (b : Space3) :=
    ⟪countOuterRow S n hf u b, countMiddleTranslate S hbar A b (countOuterRow S m hg v b)⟫_ℂ
  calc
    _ = ∫ b, w (b + (-y)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun b => by
        have hAdd (v : H.E) : countSpatial S hbar (-b) (U v) =
            countSpatial S hbar (-(b + (-y))) v := by
          change countSpatial S hbar (-b) (countSpatial S hbar y v) = _
          rw [slow_spatial_add, neg_add, neg_neg]
        change ⟪countOuterRow S n hf (U u) b,
          countMiddleTranslate S hbar A b (countOuterRow S m hg (U v) b)⟫_ℂ =
            ⟪countOuterRow S n hf u (b + (-y)),
              countMiddleTranslate S hbar A (b + (-y))
                (countOuterRow S m hg v (b + (-y)))⟫_ℂ
        rw [slow_contact_at_zero S hh A n m hf hg (U u) (U v) b,
          slow_contact_at_zero S hh A n m hf hg u v (b + (-y)), hAdd, hAdd]
    _ = _ := integral_add_right_eq_self w (-y)

/-- The projected contact block has the sharp price and readback and
commutes with each physical spatial translation. -/
theorem slow_contact_spatial_block {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : hbar ≠ 0)
    (A : Op H) {ann : Set Space3} (ha : MeasurableSet ann) (M : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {B : ℝ}
    (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ B) (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ B)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let P (n : ℕ) := N.P {(n : ℝ)}
    let C := ‖A‖ * ((Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * B^2)) *
      Real.sqrt ((M : ℝ)+3) * Real.sqrt M
    ∃ T : Op H, ‖T‖ ≤ C ∧ P (M+3) * T * P M = T ∧
      (∀ u v, ⟪u, T v⟫_ℂ = ∑' m, ∫ b, ⟪countOuterRow S (m+3) hf (P (M+3) u) b,
        countMiddleTranslate S hbar A b (countOuterRow S m hg (P M v) b)⟫_ℂ) ∧
      ∀ y, Commute T (unitaryOp (countSpatial S hbar y)) := by
  intro N P C
  obtain ⟨T, hT, hP, hRead⟩ := slow_contact_block S hh A ha M hf hg hMf hMg hfAnn hgAnn
  refine ⟨T, hT, hP, hRead, ?_⟩
  intro y
  let U := countSpatial S hbar y
  have hComm (j : ℕ) (v : H.E) : P j (U v) = U (P j v) := slow_count_spatial S hh ha y j v
  have hInv (u v : H.E) : ⟪U u, T (U v)⟫_ℂ = ⟪u, T v⟫_ℂ := by
    rw [hRead, hRead, hComm, hComm]
    apply tsum_congr
    intro m
    exact slow_contact_integral_spatial S hh A (m+3) m hf hg (P (M+3) u) (P M v) y
  change T * unitaryOp U = unitaryOp U * T
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  change ⟪u, T (U v)⟫_ℂ = ⟪u, U (T v)⟫_ℂ
  have h := hInv (countSpatial S hbar (-y) u) v
  change ⟪countSpatial S hbar y (countSpatial S hbar (-y) u), T (U v)⟫_ℂ =
    ⟪countSpatial S hbar (-y) u, T v⟫_ℂ at h
  rw [wickSpatial_cancel] at h
  exact h.trans (wickSpatial_inner S hbar y u (T v)).symm

end QG.Scalar.Integration.RegisteredSplitting
