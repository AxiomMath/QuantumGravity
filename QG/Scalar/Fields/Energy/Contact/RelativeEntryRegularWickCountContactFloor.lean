import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddleFloor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandShift
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBlock

/-! The middle profile comparison passes to the actual translated contact blocks. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator

open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem countSpatial_band_event {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {ann : Set Space3} (ha : MeasurableSet ann)
    {A : Set ℝ} (hA : MeasurableSet A) (b : Space3) (v : H.E) :
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P A
    P (countSpatial S hbar b v) = countSpatial S hbar b (P v) := by
  intro P
  apply S.ext
  intro n
  let N := relativeEntry_countBandNumber ann ha
  filter_upwards [N.spectral_event S A hA n (countSpatial S hbar b v),
    N.spectral_event S A hA n v,
    countSpatial_wave S hh b n v, countSpatial_wave S hh b n (P v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  by_cases h : N.value n k ∈ A <;> simp [h]

/-- When the middle columns are supported above their local occupation
numbers in the original band count, the profile difference on a contact
block has neither input nor output below `threshold + 1`. Each outer
annihilator supplies the additional leg. -/
theorem relativeEntry_countPhysical_sub_lowBand {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {ann : Set Space3} (ha : MeasurableSet ann)
    {d : ℕ} (T : Columns H (Occupation d))
    (hT : ∀ (a : Occupation d) w, ((relativeEntry_countBandNumber ann ha).spectral S).P
      (Set.Ici (Oscillator.level a : ℝ)) (T.V a w) = T.V a w)
    (cap : ℕ) (j : Fin d) {F G : ℕ → ℝ} {threshold : ℝ}
    (hFG : ∀ k : ℕ, (k : ℝ) < threshold → F k = G k)
    (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfAnn : ∀ᵐ k ∂volume, k ∉ ann → f k = 0)
    (hgAnn : ∀ᵐ k ∂volume, k ∉ ann → g k = 0)
    (B : (ℕ → ℝ) → Op H)
    (hB : ∀ J ∈ ({F, G} : Set (ℕ → ℝ)), ∀ u v,
      ⟪u, B J v⟫_ℂ = ∫ b,
        ⟪relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b) u,
          countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j J) b
            (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b) v)⟫_ℂ) :
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Iio (threshold + 1))
    let D := B F - B G
    D.comp Q = 0 ∧ Q.comp D = 0 := by
  intro Q D
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let P := N.P (Set.Iio threshold)
  let M (J : ℕ → ℝ) := relativeEntry_countMiddle T cap j J
  let L (b : Space3) := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
  let R (b : Space3) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b)
  have hEvent : (fun s : ℝ => 1+s) ⁻¹' Set.Iio (threshold + 1) = Set.Iio threshold := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [add_comm threshold, add_lt_add_iff_left]
  have hShift (a : ℕ) {p : Amp} (hp : Amplitude p)
      (hpa : ∀ᵐ k ∂volume, k ∉ ann → p k = 0) (b : Space3) (v : H.E) :
      relativeEntry_countAnnihilation S a (relativeEntry_countProbe_memLp hp b) (Q v) =
        P (relativeEntry_countAnnihilation S a (relativeEntry_countProbe_memLp hp b) v) := by
    have h := relativeEntry_countAnnihilation_band_event S ha a
      (relativeEntry_countProbe_memLp hp b) (relativeEntry_countProbe_band_support hpa b)
      (measurableSet_Iio (a := threshold + 1))
    rw [hEvent] at h
    exact DFunLike.congr_fun h v
  have hSpace (b : Space3) (v : H.E) : P (countSpatial S hbar b v) =
      countSpatial S hbar b (P v) :=
    countSpatial_band_event S hh ha measurableSet_Iio b v
  have hMiddle := relativeEntry_countMiddle_sub_lowBand S ha T hT cap j hFG
  have hR (b : Space3) (v : H.E) : countMiddleTranslate S hbar (M F) b (P v) =
      countMiddleTranslate S hbar (M G) b (P v) := by
    have h := DFunLike.congr_fun hMiddle.1 (countSpatial S hbar (-b) v)
    change M F (P (countSpatial S hbar (-b) v)) -
      M G (P (countSpatial S hbar (-b) v)) = 0 at h
    unfold countMiddleTranslate
    simp only [ContinuousLinearMap.comp_apply, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← hSpace (-b) v, sub_eq_zero.mp h]
  have hL (b : Space3) (v : H.E) : P (countMiddleTranslate S hbar (M F) b v) =
      P (countMiddleTranslate S hbar (M G) b v) := by
    have h := DFunLike.congr_fun hMiddle.2 (countSpatial S hbar (-b) v)
    change P (M F (countSpatial S hbar (-b) v) -
      M G (countSpatial S hbar (-b) v)) = 0 at h
    rw [map_sub] at h
    unfold countMiddleTranslate
    simp only [ContinuousLinearMap.comp_apply, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hSpace, hSpace, sub_eq_zero.mp h]
  have hBF := hB F (Set.mem_insert F _)
  have hBG := hB G (Set.mem_insert_of_mem F (Set.mem_singleton G))
  have hQ : Q.adjoint = Q := (N.symm _ measurableSet_Iio).adjoint_eq
  have hP : P.adjoint = P := (N.symm _ measurableSet_Iio).adjoint_eq
  constructor
  · ext v
    apply ext_inner_left ℂ
    intro u
    change ⟪u, B F (Q v) - B G (Q v)⟫_ℂ = ⟪u, 0⟫_ℂ
    rw [inner_sub_right, inner_zero_right, sub_eq_zero, hBF, hBG]
    apply integral_congr_ae
    exact ae_of_all _ fun b => by
      change ⟪L b u, countMiddleTranslate S hbar (M F) b (R b (Q v))⟫_ℂ =
        ⟪L b u, countMiddleTranslate S hbar (M G) b (R b (Q v))⟫_ℂ
      rw [show R b (Q v) = P (R b v) from hShift m hg hgAnn b v, hR]
  · ext v
    apply ext_inner_left ℂ
    intro u
    change ⟪u, Q (B F v - B G v)⟫_ℂ = ⟪u, 0⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hQ, inner_sub_right, inner_zero_right,
      sub_eq_zero, hBF, hBG]
    apply integral_congr_ae
    exact ae_of_all _ fun b => by
      change ⟪L b (Q u), countMiddleTranslate S hbar (M F) b (R b v)⟫_ℂ =
        ⟪L b (Q u), countMiddleTranslate S hbar (M G) b (R b v)⟫_ℂ
      have hp (z : H.E) := (ContinuousLinearMap.adjoint_inner_right P (L b u) z).symm
      rw [hP] at hp
      rw [show L b (Q u) = P (L b u) from hShift n hf hfAnn b u, hp, hp, hL]

end QG.Scalar.Fields
