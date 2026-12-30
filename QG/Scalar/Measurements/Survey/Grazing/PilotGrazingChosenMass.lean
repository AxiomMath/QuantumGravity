import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank

/-! Uniform weight masses on the chosen early grazing windows. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations MeasureTheory Set
open QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotGrazingChronologicalRank
open private bumpDates_radius from QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

/-- The mass on each chosen window has a positive contribution from the
middle half between the two bump centres. Its upper bound uses the full window. -/
theorem pilotGrazingChosenMass (D : PilotSettings.Design) {t₀ m M : ℝ}
    (ht : 0 < t₀) (hm : 0 < m) {N : ℕ} (hN : 0 < N) {L C : ℝ}
    (T : PilotPlan w P N L C) (i : Fin 6) (hi : 2 ≤ i.val) (r : Record)
    (hWidth : D.width i / N < (t₀/32)/4)
    {y p : ℝ → Space3} {E : Bool → BumpFrame w}
    (hSite : T.sites i r = .grazing y p (D.endBump N i) (pilotChosenGrazingDate t₀ i) E)
    {pRad : ℝ → ℝ} {ratio : ℝ} (hRatio : m ≤ ratio ∧ ratio ≤ M)
    (hp : ContinuousOn pRad (Icc 0 t₀))
    (hpBound : ∀ t ∈ Icc 0 t₀, m ≤ |pRad t| ∧ |pRad t| ≤ M) :
    let I := Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)
    let W := grazingChronologicalWeight ratio (T.arms i r).h pRad
    I ⊆ Icc 0 t₀ ∧ IntegrableOn W I ∧
      m^2 * ((t₀/32)/2) ≤ (∫ t in I, W t) ∧
      (∫ t in I, W t) ≤ M^2 * (3 * (t₀/32)) := by
  intro I W
  let δ := t₀ / 32
  let start := pilotChosenGrazingStart t₀ i
  let stop := pilotChosenGrazingStop t₀ i
  let a := start + 5 * δ / 4
  let b := start + 7 * δ / 4
  have hδ : 0 < δ := by positivity
  have hRatio0 : 0 ≤ ratio := hm.le.trans hRatio.1
  have hM : 0 ≤ M := hRatio0.trans hRatio.2
  have hStop : stop = start + 3 * δ := rfl
  have hStart0 : 0 ≤ start := by
    have hi' : (2 : ℝ) ≤ i.val := by exact_mod_cast hi
    exact mul_nonneg (by linarith : 0 ≤ 4 * (i.val : ℝ) - 7) hδ.le
  have hStop0 : stop ≤ t₀ := by
    have hi' : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
    have hStart : start ≤ 13 * δ :=
      mul_le_mul_of_nonneg_right (by linarith : 4 * (i.val : ℝ) - 7 ≤ 13) hδ.le
    rw [hStop]
    dsimp only [δ] at hStart ⊢
    linarith
  have hI : I ⊆ Icc 0 t₀ := Icc_subset_Icc hStart0 hStop0
  have hEnds : a ≤ b := by dsimp only [a, b]; linarith
  have hInner : Icc a b ⊆ I := by
    apply Icc_subset_Icc
    · dsimp only [a]; linarith
    · change b ≤ stop
      rw [hStop]
      dsimp only [b]
      linarith
  have hLeft : bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i false) ⊆ Iio a := by
    intro t ht'
    have h := (abs_le.mp (bumpDates_radius D hN i _ ht')).2
    change t - (start + 1 * δ) ≤ D.width i / N at h
    change t < a
    dsimp only [a]
    change D.width i / N < δ/4 at hWidth
    linarith
  have hRight : bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i true) ⊆ Ici b := by
    intro t ht'
    have h := (abs_le.mp (bumpDates_radius D hN i _ ht')).1
    change -(D.width i / N) ≤ t - (start + 2 * δ) at h
    change b ≤ t
    dsimp only [b]
    change D.width i / N < δ/4 at hWidth
    linarith
  have hpInt : IntegrableOn pRad I := hp.integrableOn_Icc.mono_set hI
  obtain ⟨hInt, hUpper⟩ := grazing_chronological_weight_integrable i r hSite hRatio0 hpInt
  refine ⟨hI, hInt, ?_, ?_⟩
  · have hMass := grazing_chronological_mass i r hSite hRatio0 hEnds hInner hLeft hRight
      (fun t ht' => (hpBound t (hI (hInner ht'))).1) hInt
    have hLen : b-a = δ/2 := by dsimp only [a, b]; ring
    rw [hLen] at hMass
    exact (mul_le_mul_of_nonneg_right
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hRatio.1 hm.le)
      (half_pos hδ).le).trans hMass
  · have hOrder : start ≤ stop := by rw [hStop]; linarith
    have hLen : stop-start = 3*δ := by rw [hStop]; ring
    have hAbs : (∫ t in I, |pRad t|) ≤ M * (3 * δ) := by
      have hCmp := setIntegral_mono_on hpInt.abs
        (integrableOn_const (by simp : volume (Icc start stop) ≠ ⊤)) measurableSet_Icc
        (fun t ht' => (hpBound t (hI ht')).2)
      rw [setIntegral_const, Real.volume_real_Icc_of_le hOrder, hLen, smul_eq_mul, mul_comm] at hCmp
      exact hCmp
    calc
      _ ≤ ratio * (∫ t in I, |pRad t|) := hUpper
      _ ≤ ratio * (M * (3 * δ)) := mul_le_mul_of_nonneg_left hAbs hRatio0
      _ ≤ M * (M * (3 * δ)) := mul_le_mul_of_nonneg_right hRatio.2 (by positivity)
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
