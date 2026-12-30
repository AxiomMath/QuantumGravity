import QG.Scalar.Laboratory.Newton.Probes.NewtonHitEvents

/-! Finite spectral tests for the literal outer visible-carrier projection. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private outerVisibleBand outerVisibleBand_measurable outerVisibleSquare
  outerVisibleCarrierObservable outerVisibleCarrier_mem from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private ShellEvent eventProjection eventProduct_wave visibleEnergy carrier_finite_tests
  from QG.Scalar.Integration.LocalTests.RegisteredVisibleCarrier
open private hit_ray_lower hit_ray_upper hit_ray_strict_lower hit_visible_energy_profile
  hit_visible_square_profile hit_visible_count_profile from QG.Scalar.Laboratory.Newton.Probes.NewtonHitEvents

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem hit_event_product_mem (P : Op completedHilbert → Prop)
    (one : P 1) (mul : ∀ X Y, P X → P Y → P (X*Y)) (events : List ShellEvent)
    (hEvents : ∀ e ∈ events, P (eventProjection e)) : P ((events.map eventProjection).prod) := by
  induction events with
  | nil => exact one
  | cons e es ih =>
    exact mul _ _ (hEvents e (List.mem_cons_self ..)) (ih fun f hf => hEvents f (List.mem_cons_of_mem e hf))

private theorem hit_visible_ineligible (c : Constants) (first i : ℕ) (stage : ℕ → ℕ)
    (hi : ¬ first ≤ i) : outerVisibleCarrierProjection completedSectors c first i stage = 0 := by
  let A := outerVisibleCarrierObservable c first i stage
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [A.spectral_event completedSectors {1} (measurableSet_singleton 1) n v,
    wave_zero completedSectors n] with k hk h0
  change completedSectors.wave n ((A.spectral completedSectors).P {1} v) k =
    completedSectors.wave n 0 k
  have hNo : ¬ outerVisibleCarrier c first i stage k := fun h => hi h.1.1.1
  rw [hk, h0, outerVisibleCarrier_mem, ite_eq_right hNo, Pi.zero_apply]

/-- The literal carrier belongs to every class closed under products and
complements that contains the specified lower spectral rays. Its total
energy cap bounds the higher eligibility tests by seventeen dyads. -/
theorem newton_hit_visible (c : Constants) (first i : ℕ) (stage : ℕ → ℕ)
    {V : Set Space3} (hV : ∀ k ∈ V, (r i ^ 4)⁻¹ ≤ frequency c k)
    (P : Op completedHilbert → Prop) (one : P 1) (mul : ∀ X Y, P X → P Y → P (X*Y))
    (compl : ∀ X, P X → P (1-X))
    (ray : ∀ (A : ShellObservable ℝ) (h : Space3 → ℝ), Measurable h →
      (∀ n (p : Shell 1) (q : Shell n), A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q) →
      ((∃ a, ∀ k ∈ V, h k = a) ∨ ∀ t : ℝ, ∀ᵐ k ∂volume, k ∈ V → h k ≠ t) →
      ∀ s, P ((A.spectral completedSectors).P (Iic s))) :
    P (outerVisibleCarrierProjection completedSectors c first i stage) := by
  by_cases hi : first ≤ i
  swap
  · rw [hit_visible_ineligible c first i stage hi, ← sub_self (1 : Op completedHilbert)]
    exact compl 1 one
  have hBand : V ⊆ outerVisibleBand c i := fun k hk => hV k hk
  have hCut (l : ℕ) (hil : i ≤ l) (k : Space3) (hk : k ∈ V) : (r l ^ 4)⁻¹ ≤ frequency c k := by
    have hPow : r i ^ 4 ≤ r l ^ 4 := by
      unfold r
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hil) 4
    exact (inv_anti₀ (by unfold r; positivity) hPow).trans (hV k hk)
  let total : ShellEvent := (rareReturn_outerVisibleObservable c 0, Iic (10^5 * r i))
  let square : ShellEvent := (outerVisibleSquare c i, Ici ((1 + (stage i : ℝ))⁻¹))
  let count : ShellEvent := (relativeEntry_countBandNumber (outerVisibleBand c i)
    (outerVisibleBand_measurable c i), Ici 5)
  let low : ShellEvent := (visibleEnergy c i, Ici (r i))
  let later (d : ℕ) : ShellEvent := (visibleEnergy c (i + (d+1)), Iio (r (i + (d+1))))
  let events := [total, square, count, low] ++ (List.range 17).map later
  have hEvents (e : ShellEvent) (he : e ∈ events) : MeasurableSet e.2 ∧ P (eventProjection e) := by
    change e ∈ [total, square, count, low] ++ (List.range 17).map later at he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · have h0 : ∀ k ∈ V, 0 ≤ frequency c k :=
          fun k _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg k)
        exact ⟨measurableSet_Iic, hit_ray_lower ray (hit_visible_energy_profile c 0 h0) _⟩
      · exact ⟨measurableSet_Ici, hit_ray_upper ray (hit_visible_square_profile c i hBand) _⟩
      · exact ⟨measurableSet_Ici, hit_ray_upper ray (hit_visible_count_profile c i hBand) _⟩
      · exact ⟨measurableSet_Ici, hit_ray_upper ray (hit_visible_energy_profile c _ hV) _⟩
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp he
      exact ⟨measurableSet_Iio, hit_ray_strict_lower ray compl
        (hit_visible_energy_profile c _ (hCut (i + (d+1)) (by omega))) _⟩
  have hProduct : outerVisibleCarrierProjection completedSectors c first i stage =
      (events.map eventProjection).prod := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    have hTests (k : Shell n) : (∀ e ∈ events, e.1.value n k ∈ e.2) ↔
        outerVisibleCarrier c first i stage k := by
      rw [carrier_finite_tests c hi stage]
      simp only [events, total, square, count, low, later, List.forall_mem_append,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        List.forall_mem_map, List.mem_range, mem_Ici, mem_Iic, mem_Iio, and_assoc]
    filter_upwards [(outerVisibleCarrierObservable c first i stage).spectral_event completedSectors
        {1} (measurableSet_singleton 1) n v,
      eventProduct_wave events (fun e he => (hEvents e he).1) n v] with k hk he
    change completedSectors.wave n (((outerVisibleCarrierObservable c first i stage).spectral
      completedSectors).P {1} v) k = _
    rw [hk, he, outerVisibleCarrier_mem]
    exact if_congr (hTests k).symm rfl rfl
  rw [hProduct]
  exact hit_event_product_mem P one mul events fun e he => (hEvents e he).2

end QG.Scalar.Laboratory
