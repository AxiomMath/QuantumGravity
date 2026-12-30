import QG.Oscillator.FittedModel
import QG.Oscillator.Words
import QG.Oscillator.Regularized

/-! Smooth numbers for both matrix realizations. The loss in the
reverse estimate may depend on the chosen polynomial. -/
noncomputable section

open Filter
open scoped Topology

namespace QG.Oscillator

open ScalarModel Spectral

variable {H : Hilbert} {g s r w h : ℕ} {hbar c B L a G : ℝ}
  {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g + s)} {d : Occupation (g + s) → ℝ}
  {T V : Entries (g + s)} {A : Spectrum H} {X : Type} [TopologicalSpace X]

local notation "N" => weightSpectrum (occupationBasis hh U) shiftLevel

private theorem fitted_number_graph (k : ℕ) {x y : H.E} :
    Graph (numberOp hh U k) x y ↔ Graph ((N).power (k : ℝ)) x y := by
  rw [shiftLevel_spectrum, numberOp]

private theorem section_number_comparisons (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw (occupationBasis hh U) T A) (hd : WeightControl r a L G d)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hG : 0 ≤ G)
    {m : ℕ} {D : ℝ} (hD : 0 < D) (hpoly : ∀ j, d j ≤ D * shiftLevel j ^ m) (k : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      PowerEstimate N A ((m : ℝ) * k) k C₁ ∧ PowerEstimate A N k k C₂ := by
  obtain ⟨C₁, hC₁, h₁⟩ := section_polynomial_estimate (H := H) (g + s) r w h k m hB hD
  obtain ⟨C₂, hC₂, h₂⟩ := section_total_weight_estimate (H := H) (L := L)
    (g + s) r w h k hs.coercive.pos hB ha hG
  exact ⟨C₁, C₂, hC₁, hC₂, h₁ d hpoly T V hs (occupationBasis hh U) A hA,
    h₂ d T V hd hs (occupationBasis hh U) A hA k (Nat.cast_nonneg _) le_rfl⟩

/-- The shifted generator takes smooth number families to smooth number families. -/
theorem SectionControl.smooth_energy (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw (occupationBasis hh U) T A) (hd : WeightControl r a L G d)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hG : 0 ≤ G) (κ : ℝ)
    {f : X → H.E} (hf : SmoothFamily hh U f) :
    ∃ y : X → H.E, SmoothFamily hh U y ∧ ∀ x, Graph (addSpectrum A (-κ)).operator (f x) (y x) := by
  obtain ⟨m, D, hD, hpoly⟩ := hd.polynomial
  have comparisons := section_number_comparisons hs hA hd hB ha hG hD hpoly
  obtain ⟨C, _, _, _, hupper, _⟩ := comparisons 1
  have hupper₁ : PowerEstimate N A m 1 C := by
    simpa only [Nat.cast_one, mul_one] using hupper
  obtain ⟨t, ht, htg⟩ := hf m
  have htn (x : X) : Graph ((N).power (m : ℝ)) (f x) (t x) :=
    (fitted_number_graph m).mp (htg x)
  have hex (x : X) : ∃ v, Graph (A.power 1) (f x) v := by
    obtain ⟨v, hv, _⟩ := hupper₁ _ _ (htn x)
    exact ⟨v, hv⟩
  choose v hv using hex
  have hcont : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hle (y : X) : dist (v y) (v x) ≤ C * dist (t y) (t x) := by
      obtain ⟨z, hz, hb⟩ := hupper₁ _ _ (graphSub (htn y) (htn x))
      rw [graphUnique hz (graphSub (hv y) (hv x))] at hb
      simpa only [dist_eq_norm] using hb
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hle
      (by simpa only [dist_self, mul_zero] using
        ((ht.tendsto x).dist (tendsto_const_nhds (x := t x))).const_mul C)
  have hvs : SmoothFamily hh U v := by
    apply smooth_of_bound hh U hcont
    intro k
    obtain ⟨C₁, _, hC₁, _, h₁, _⟩ := comparisons (k + 1)
    obtain ⟨_, C₂, _, hC₂, _, h₂⟩ := comparisons k
    obtain ⟨u, hu, hug⟩ := hf (m * (k + 1))
    have hbound (x : X) : ∃ z, Graph (numberOp hh U k) (v x) z ∧ ‖z‖ ≤ (C₂ * C₁) * ‖u x‖ := by
      have hn : Graph ((N).power ((m : ℝ) * (↑(k + 1) : ℝ))) (f x) (u x) := by
        rw [← Nat.cast_mul]
        exact (fitted_number_graph _).mp (hug x)
      obtain ⟨q, hq, hqb⟩ := h₁ _ _ hn
      obtain ⟨y, hy, hyq⟩ := (energy_succ hA.form.nonnegative k _ _).mp hq
      have hfirst : Graph (A.power 1) (f x) (y + f x) := (powerOne A _ _).mpr hy
      rw [add_comm (f x) y, graphUnique hfirst (hv x)] at hyq
      obtain ⟨z, hz, hb⟩ := h₂ _ _ hyq
      exact ⟨z, (fitted_number_graph k).mpr hz, hb.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hqb hC₂.le)⟩
    choose z hz hb using hbound
    refine ⟨z, hz, fun x => ⟨(C₂ * C₁) * (‖u x‖ + 1), ?_⟩⟩
    filter_upwards [(hu.tendsto x).norm.eventually_le_const (lt_add_one _)] with y hy
    exact (hb y).trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hC₂.le hC₁.le))
  have hraw : SmoothFamily hh U (fun x => v x - f x) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using hvs.add_smul hf (-1)
  refine ⟨_, hraw.add_smul hf (-κ), fun x => (addSpectrumGraph A (-κ) _ (v x - f x)).mpr ?_⟩
  apply (powerOne A _ _).mp
  simpa only [sub_add_cancel] using hv x

/-- A continuous date in the closed right half-plane preserves smooth number families. -/
theorem SectionControl.smooth_flight (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw (occupationBasis hh U) T A) (hd : WeightControl r a L G d)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hG : 0 ≤ G) (κ : ℝ)
    {f : X → H.E} (hf : SmoothFamily hh U f)
    {ζ : X → {z : ℂ // 0 ≤ z.re}} (hζ : Continuous ζ) :
    SmoothFamily hh U (fun x => QG.Oscillator.flight (addSpectrum A (-κ)) (ζ x) (f x)) := by
  apply smooth_of_bound hh U
    ((continuous_flight (addSpectrum A (-κ))).comp (hζ.prodMk hf.continuous))
  obtain ⟨m, D, hD, hpoly⟩ := hd.polynomial
  intro k
  obtain ⟨C₁, C₂, hC₁, hC₂, h₁, h₂⟩ := section_number_comparisons hs hA hd hB ha hG hD hpoly k
  obtain ⟨t, ht, htg⟩ := hf (m * k)
  have hid : PowerEstimate A A k k 1 := fun _ y hy => ⟨y, hy, by rw [one_mul]⟩
  have hbound (x : X) : ∃ z, Graph (numberOp hh U k)
      (QG.Oscillator.flight (addSpectrum A (-κ)) (ζ x) (f x)) z ∧ ‖z‖ ≤ (C₂ * C₁) * ‖t x‖ := by
    have hn : Graph ((N).power ((m : ℝ) * k)) (f x) (t x) := by
      rw [← Nat.cast_mul]
      exact (fitted_number_graph _).mp (htg x)
    obtain ⟨u, hu, hub⟩ := h₁ _ _ hn
    obtain ⟨v, hv, hvb⟩ := shifted_flight_graph_bound A A κ (Nat.cast_nonneg k)
      zero_le_one zero_le_one hid hid (ζ x) hu
    obtain ⟨z, hz, hzb⟩ := h₂ _ _ hv
    refine ⟨z, (fitted_number_graph k).mpr hz, hzb.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((by simpa only [one_mul] using hvb : ‖v‖ ≤ ‖u‖).trans hub) hC₂.le
  choose z hz hb using hbound
  refine ⟨z, hz, fun x => ⟨(C₂ * C₁) * (‖t x‖ + 1), ?_⟩⟩
  filter_upwards [(ht.tendsto x).norm.eventually_le_const (lt_add_one _)] with y hy
  exact (hb y).trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hC₂.le hC₁.le))

end QG.Oscillator
