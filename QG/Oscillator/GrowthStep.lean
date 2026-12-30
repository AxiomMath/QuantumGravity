import QG.Oscillator.Products
import QG.Oscillator.FieldGraphs
import QG.Oscillator.DateInsertion

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral

variable {H : Hilbert} {n g s : ℕ} {hbar : ℝ}

/-- A smaller growth exponent decreases the first graph norm. -/
theorem growth_graph_mono (b : HilbertBasis (Occupation n) ℂ H.E)
    {a c : ℝ} (hac : a ≤ c) {x y : H.E}
    (hy : Graph ((weightSpectrum b (growth c)).power 1) x y) :
    (weightSpectrum b (growth a)).graphBound 1 x ‖y‖ := by
  simpa only [one_mul] using first_weight_bound b (C := 1) zero_le_one
    (fun j => (growth_pos a j).le) (fun j => (growth_pos c j).le)
    (fun j => by simpa only [one_mul] using growth_mono hac j) hy

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))

local notation "b" => occupationBasis hh U
local notation "W" => weightSpectrum b

/-- Each bounded letter maps the first graph at exponent `c` to that at exponent `a`. -/
theorem growth_step_bound (w r : ℕ) {R a c C : ℝ}
    (hR : 0 ≤ R) (ha : 0 < a) (hac : a < c) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Spectrum H) (V : Entries (g + s)),
      F.nonnegative → MatrixColumns F.operator b V →
      (∀ i j, V i j ≠ 0 → Shift w i j) → (∀ i j, ‖V i j‖ ≤ C * shiftLevel j) →
      (∀ j, r < level j → ∃ e : ℝ, Graph F.operator (b j) (e • b j)) →
      ∀ (B : Resolution g s) (l : ProductLetter), l.bounded B R →
      ∀ x y : H.E, Graph ((W (growth c)).power 1) x y →
        ∃ u, productStep hh B U F l x u ∧ (W (growth a)).graphBound 1 u (K * ‖y‖) := by
  obtain ⟨Kgen, hKgen, hgen⟩ := growth_operator_bound (w := w) b ha.le hac hC
  obtain ⟨Ktime, _, htime⟩ := band_flight_bound (r := r) b ha.le
  obtain ⟨Kdisp, _, hdisp⟩ := field_growth_displacement hh U R a hR ha
  obtain ⟨Kfield, _, hfield⟩ := field_growth_graph hh U R a c ha hac
  let K := max (max Kgen Ktime) (max Kdisp Kfield)
  have hgenK : Kgen ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have htimeK : Ktime ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hdispK : Kdisp ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hfieldK : Kfield ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := hKgen.trans_le hgenK
  refine ⟨K, hK, ?_⟩
  intro F V hF hV hVs hVe hEig B l hl x y hy
  have widen {u q : H.E} {D : ℝ} (hD : D ≤ K) (hq : ‖q‖ ≤ ‖y‖)
      (hu : (W (growth a)).graphBound 1 u (D * ‖q‖)) :
      (W (growth a)).graphBound 1 u (K * ‖y‖) := by
    obtain ⟨v, hv, hb⟩ := hu
    exact ⟨v, hv, hb.trans (mul_le_mul hD hq (norm_nonneg _) hK.le)⟩
  obtain ⟨q, hq, hqnorm⟩ := growth_graph_mono b hac.le hy
  cases l with
  | generator =>
    obtain ⟨u, hu, hb⟩ := hgen F V hV hVs hVe x y hy
    exact ⟨u, hu, widen hgenK le_rfl hb⟩
  | time ζ =>
    exact ⟨flight F ζ x, rfl, widen htimeK hqnorm (htime F hF hEig ζ x q hq)⟩
  | displacement z =>
    exact ⟨disp hh B U z x, rfl, widen hdispK hqnorm (hdisp B z hl x q hq)⟩
  | field z =>
    obtain ⟨u, hu, hb⟩ := hfield B z hl x y hy
    exact ⟨u, hu, widen hfieldK le_rfl hb⟩

end QG.Oscillator
