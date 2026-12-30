import QG.Scalar.Integration.LocalTests.RegisteredVisibleSplit
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits

/-! The selected visible carrier is a finite product of physical spectral events. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open private outerVisibleBand outerVisibleBand_measurable
  outerVisibleSquare outerVisible_le_total outerVisibleCarrierObservable outerVisibleCarrier_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private abbrev ShellEvent := ShellObservable ℝ × Set ℝ

private def eventProjection (e : ShellEvent) : Op completedHilbert :=
  (e.1.spectral completedSectors).P e.2

private theorem eventProduct_wave (events : List ShellEvent)
    (hMeas : ∀ e ∈ events, MeasurableSet e.2) (n : ℕ) (v : completedHilbert.E) :
    completedSectors.wave n ((events.map eventProjection).prod v) =ᵐ[volume] fun k =>
      if ∀ e ∈ events, e.1.value n k ∈ e.2 then completedSectors.wave n v k else 0 := by
  classical
  induction events with
  | nil => simp [List.prod_nil, one_apply_eq_self]
  | cons e events ih =>
    have hHead := e.1.spectral_event completedSectors e.2 (hMeas e (List.mem_cons_self ..))
      n ((events.map eventProjection).prod v)
    have hTail := ih (fun f hf => hMeas f (List.mem_cons_of_mem e hf))
    filter_upwards [hHead, hTail] with k hk hRest
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.forall_mem_cons]
    change completedSectors.wave n ((e.1.spectral completedSectors).P e.2
      ((events.map eventProjection).prod v)) k = _
    rw [hk, hRest]
    by_cases he : e.1.value n k ∈ e.2 <;> simp [he]

private theorem eventProduct_action (events : List ShellEvent) (out : Bool)
    (P : Submodule ℂ (ℝ → completedHilbert.E))
    (h : ∀ e ∈ events, FieldAction out P P (eventProjection e)) :
    FieldAction out P P ((events.map eventProjection).prod) := by
  induction events with
  | nil => exact FieldAction.one out P
  | cons e events ih =>
    exact (h e (List.mem_cons_self ..)).mul (ih fun f hf => h f (List.mem_cons_of_mem e hf))

private theorem event_Ici_eq_complement (A : ShellObservable ℝ) (d : ℝ) :
    (A.spectral completedSectors).P (Ici d) = 1 - (A.spectral completedSectors).P (Iio d) := by
  let E := A.spectral completedSectors
  have hInd : (1 : ℝ → ℂ) - ind (Iio d) = ind (Ici d) := by
    funext t
    rcases lt_or_ge t d with ht | ht
    · simp [ind, ht, not_le_of_gt ht]
    · simp [ind, ht, not_lt_of_ge ht]
  apply ContinuousLinearMap.ext
  intro v
  change E.P (Ici d) v = v - E.P (Iio d) v
  rw [← boundedInd E measurableSet_Ici, ← hInd, boundedSub E bbOne (indBB measurableSet_Iio),
    boundedOne, boundedInd E measurableSet_Iio]

private abbrev visibleEnergy (c : Constants) (i : ℕ) : ShellObservable ℝ :=
  rareReturn_outerVisibleObservable c (r i ^ 4)⁻¹

private theorem carrier_finite_tests (c : Constants) {visible i : ℕ} (hi : visible ≤ i)
    (stage : ℕ → ℕ) {n : ℕ} (k : Shell n) :
    outerVisibleCarrier c visible i stage k ↔
      (rareReturn_outerVisibleObservable c 0).value n k ≤ 10^5 * r i ∧
      (1 + (stage i : ℝ))⁻¹ ≤ (outerVisibleSquare c i).value n k ∧
      5 ≤ (relativeEntry_countBandNumber (outerVisibleBand c i) (outerVisibleBand_measurable c i)).value n k ∧
      r i ≤ (visibleEnergy c i).value n k ∧
      ∀ d < 17, (visibleEnergy c (i + (d+1))).value n k < r (i + (d+1)) := by
  rw [visible_zero_value]
  constructor
  · rintro ⟨⟨⟨_, hLow⟩, hMax⟩, hTotal, hSquare, hCount⟩
    refine ⟨hTotal, hSquare, hCount, hLow, fun d _ => lt_of_not_ge fun hd => ?_⟩
    exact hMax (i + (d+1)) (by omega) ⟨by omega, hd⟩
  · rintro ⟨hTotal, hSquare, hCount, hLow, hLater⟩
    refine ⟨⟨⟨hi, hLow⟩, ?_⟩, hTotal, hSquare, hCount⟩
    intro l hil hl
    by_cases hNear : l ≤ i + 17
    · have hTest := hLater (l - (i+1)) (by omega)
      rw [show i + (l - (i+1) + 1) = l by omega] at hTest
      exact hTest.not_ge hl.2
    · have hPow : 10^5 * r i < r (i+17) := by
        rw [r, r, pow_add, mul_comm (10^5 : ℝ)]
        exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      have hMono : r (i+17) ≤ r l := pow_le_pow_right₀ (by norm_num) (by omega)
      have hUpper := (hTotal.trans_lt hPow).trans_le hMono
      exact hUpper.not_ge (hl.2.trans (outerVisible_le_total c l k))

/-- Field action on the bounded list of physical events gives the action
of the actual visible carrier on the same path submodule. -/
theorem visibleCarrier_action (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ) (hi : visible ≤ i)
    (out : Bool) (P : Submodule ℂ (ℝ → completedHilbert.E))
    (hTotal : FieldAction out P P
      (((rareReturn_outerVisibleObservable c 0).spectral completedSectors).P (Iic (10^5 * r i))))
    (hSquare : FieldAction out P P
      (((outerVisibleSquare c i).spectral completedSectors).P (Ici ((1 + (stage i : ℝ))⁻¹))))
    (hCount : FieldAction out P P (((relativeEntry_countBandNumber (outerVisibleBand c i)
      (outerVisibleBand_measurable c i)).spectral completedSectors).P (Ici 5)))
    (hBelow : ∀ l, i ≤ l → l ≤ i+17 → FieldAction out P P
      (((rareReturn_outerVisibleObservable c (r l ^ 4)⁻¹).spectral completedSectors).P (Iio (r l)))) :
    FieldAction out P P (outerVisibleCarrierProjection completedSectors c visible i stage) := by
  classical
  let total : ShellEvent := (rareReturn_outerVisibleObservable c 0, Iic (10^5 * r i))
  let square : ShellEvent := (outerVisibleSquare c i, Ici ((1 + (stage i : ℝ))⁻¹))
  let count : ShellEvent := (relativeEntry_countBandNumber (outerVisibleBand c i)
    (outerVisibleBand_measurable c i), Ici 5)
  let low : ShellEvent := (visibleEnergy c i, Ici (r i))
  let later (d : ℕ) : ShellEvent := (visibleEnergy c (i + (d+1)), Iio (r (i + (d+1))))
  let events := [total, square, count, low] ++ (List.range 17).map later
  have hLow : FieldAction out P P (eventProjection low) := by
    change FieldAction out P P (((visibleEnergy c i).spectral completedSectors).P (Ici (r i)))
    rw [event_Ici_eq_complement]
    exact (FieldAction.one out P).sub (hBelow i le_rfl (by omega))
  have hEvents (e : ShellEvent) (he : e ∈ events) :
      MeasurableSet e.2 ∧ FieldAction out P P (eventProjection e) := by
    change e ∈ [total, square, count, low] ++ (List.range 17).map later at he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨measurableSet_Iic, hTotal⟩
      · exact ⟨measurableSet_Ici, hSquare⟩
      · exact ⟨measurableSet_Ici, hCount⟩
      · exact ⟨measurableSet_Ici, hLow⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      have hd' := List.mem_range.mp hd
      exact ⟨measurableSet_Iio, hBelow (i + (d+1)) (by omega) (by omega)⟩
  have hProduct : outerVisibleCarrierProjection completedSectors c visible i stage =
      (events.map eventProjection).prod := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    have hTests (k : Shell n) : (∀ e ∈ events, e.1.value n k ∈ e.2) ↔
        outerVisibleCarrier c visible i stage k := by
      rw [carrier_finite_tests c hi stage]
      simp only [events, total, square, count, low, later, List.forall_mem_append,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        List.forall_mem_map, List.mem_range, mem_Ici, mem_Iic, mem_Iio, and_assoc]
    filter_upwards [(outerVisibleCarrierObservable c visible i stage).spectral_event completedSectors
        {1} (measurableSet_singleton 1) n v,
      eventProduct_wave events (fun e he => (hEvents e he).1) n v] with k hk he
    change completedSectors.wave n (((outerVisibleCarrierObservable c visible i stage).spectral
      completedSectors).P {1} v) k = _
    rw [hk, he, outerVisibleCarrier_mem]
    exact if_congr (hTests k).symm rfl rfl
  rw [hProduct]
  exact eventProduct_action events out P (fun e he => (hEvents e he).2)


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
