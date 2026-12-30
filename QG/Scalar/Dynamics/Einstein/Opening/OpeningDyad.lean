import QG.Scalar.Fields.Newton.Activation.NewtonCopyLimit
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckGrams

/-! Small signed Newton values on late opening dyads with small raw Wick masses. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The scaled opening dyad is arbitrarily small on the active support
when the two raw Wick masses are uniformly small. -/
theorem opening_dyad_small (hP : P.controls) (hC : 0 < C₀)
    (hb : Tendsto (fun j => (b j : ℝ)) atTop atTop)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ u, Amplitude (weightAmp (labelWeight u) f)) → X 2 (toEnergy c f) →
      L * normAmp (toEnergy c f)^2/4 ≤ c.mass*a*scale i →
      (movingOrderedWaitTaylorMassProfile c a (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 →
        ∀ q : ℝ, q = 1 ∨ q = 2 → |(newtonDyadWick d a (fun j => b j) ℓ f L i q).1| ≤ δ) →
      |newtonDyadValue d P f L i (newtonDyadWick d a (fun j => b j) ℓ f L i)| ≤ scale i/L * ε := by
  have hₐ := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let factor := (2/a)^2 * (2 * c.mass⁻¹ ^ 2)
  have hFactor : 0 < factor := by dsimp only [factor]; positivity
  let tol := ε / (2 * factor)
  have hTol : 0 < tol := div_pos hε (by positivity)
  let δ := min tol (P.b₀ * a^3 / 2)
  have hδ : 0 < δ := lt_min hTol (by positivity [P.positive])
  obtain ⟨J, B, _, η, hη, hCopy⟩ := newton_copy_limit (c := c) hₐ P.positive hC hTol
  obtain ⟨_, _, hRead⟩ := newton_ordered_value S hFree hₐ
  have hZero : Graph ((S.fock c.hbar).energy.power 1) (0 : x.H.E) 0 :=
    graphMem.mpr ((S.fock c.hbar).energy.power 1).graph.zero_mem
  let β (j : ℕ) := (b j : ℝ)
  let Bcopy := c.mass⁻¹ ^ 2 * (2 * tol)
  have hBcopy : 0 ≤ Bcopy := by dsimp only [Bcopy]; positivity
  have hPrice : (2/a)^2 * (2 * Bcopy) = ε := by
    calc
      _ = tol * (2 * factor) := by dsimp only [Bcopy, factor]; ring
      _ = _ := div_mul_cancel₀ ε (ne_of_gt (by positivity))
  have hstage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop m, hstage.eventually (eventually_ge_atTop J),
    (hb.comp hstage).eventually_ge_atTop B]
    with i hi hJ hB
  intro L hL f hf hfW hE hLower hMargin
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 0 < scale i := by unfold scale; positivity
  have he := (amplitude_norm_of_X hE).1
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
  let w := newtonDyadWick d a (fun j => b j) ℓ f L i
  rw [newtonDyadValue, dite_eq_left hi, newtonGramTerm]
  by_cases hActive : newtonGramValue d A f L i = 0
  · simp only [hActive, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, abs_zero]
    positivity
  have hMass : movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 :=
    left_ne_zero_of_mul (show movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) *
      newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L ≠ 0
      from hActive)
  let z (q : ℝ) := newtonOrderedCenter c A.profiles j q (scale i) (trialOrderedHeight (β j)) f L
  let t (q : ℝ) := newtonOrderedCopyValue c a j (β j) (P.words j).saturation (P.words j).slack
    (z q) (w q)
  have hh : 1 ≤ trialOrderedHeight (β j) := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hEdge (q : ℝ) (hq : q = 1 ∨ q = 2) : |t q| ≤ Bcopy := by
    have hz : ‖z q‖ ≤ 16 * a := (hRead A.profiles j q (scale i) _ hr hh hL hf hfW he hLower hZero).1
    have hRaw : |(w q).1| ≤ δ := hMargin hMass q hq
    have hTaylor : |(w q).1| ≤ P.b₀ * a^3 / 2 := hRaw.trans (min_le_right _ _)
    obtain ⟨hUnit, hReserve⟩ := trialPlanckGrams S hFree hₐ β ℓ
      (P.start.trans j.property) (P.lower j j.property) (P.upper j j.property)
      (P.widths j j.property) hL₀ hr hf hfW he hMass q hq
    have hErr := hCopy j hJ (β j) hB (P.words j) (hP j) (z q) (w q) 0 hη.le hz hTaylor
      (by simpa only [w, newtonDyadWick, j, β, add_zero] using hUnit)
      (by simpa only [w, newtonDyadWick, j, β, add_zero, div_eq_mul_inv, mul_comm (↑(b ↑j) : ℝ)⁻¹]
        using hReserve)
    let v := newtonBiasedCopyValue c a j (β j) (P.words j).saturation (P.words j).slack
      (z q) (w q)
    have hAbs : |v| ≤ 2 * tol := by
      have hTriangle : |v| ≤ |v - (w q).1| + |(w q).1| := by
        simpa only [sub_zero] using abs_sub_le v (w q).1 0
      rw [two_mul]
      exact hTriangle.trans (add_le_add hErr (hRaw.trans (min_le_left _ _)))
    change |c.mass⁻¹ ^ 2 * v| ≤ Bcopy
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hAbs (sq_nonneg _)
  have hSoft : |newtonGramSoftValue (P.words j) f L (scale i) w| ≤ 2 * Bcopy := by
    let s := trialOrderedSineSymbol a (z 1)
    change |t 1 + (1/7:ℝ) * s^2 * (t 1 - t 2)| ≤ _
    have hSine : |s| ≤ 1 := Real.abs_sin_le_one _
    have hCoeff : (1/7:ℝ) * s^2 ≤ 1/7 := by
      rw [← sq_abs s]
      exact mul_le_of_le_one_right (by norm_num)
        ((pow_le_pow_left₀ (abs_nonneg _) hSine 2).trans_eq (one_pow 2))
    have hDiff : |t 1 - t 2| ≤ Bcopy + Bcopy := by
      have hTriangle : |t 1 - t 2| ≤ |t 1| + |t 2| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (t 1) (-(t 2))
      exact hTriangle.trans (add_le_add (hEdge 1 (Or.inl rfl)) (hEdge 2 (Or.inr rfl)))
    calc
      _ ≤ |t 1| + |((1/7:ℝ) * s^2) * (t 1 - t 2)| := abs_add_le _ _
      _ = |t 1| + ((1/7:ℝ) * s^2) * |t 1 - t 2| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (1/7:ℝ) * s^2 by positivity)]
      _ ≤ Bcopy + (1/7) * (Bcopy + Bcopy) :=
        add_le_add (hEdge 1 (Or.inl rfl)) (mul_le_mul hCoeff hDiff (abs_nonneg _) (by norm_num))
      _ ≤ _ := by linarith only [hBcopy]
  have hOuter : |newtonGramValue d A f L i| ≤ 2 / a := by
    have hAct : |newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L| ≤ 1 :=
      abs_newtonActivationSymbol_le a (A.profiles.epsilon j) (fun l =>
        newtonReading f L (scale i)
          (newtonActivationLeg c A.profiles j (scale i) (trialOrderedExteriorTaper d.windows i) l))
    rw [newtonGramValue, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hAct).trans
      (movingOrderedWaitTaylorMassProfile_bound c hₐ _)
  have hScale := (div_pos hr hL₀).le
  rw [abs_mul, abs_mul, abs_of_nonneg hScale, abs_pow]
  calc
    _ ≤ (scale i/L * (2/a)^2) * (2 * Bcopy) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hOuter 2) hScale)
        hSoft (abs_nonneg _) (by positivity)
    _ = (scale i/L) * ((2/a)^2 * (2 * Bcopy)) := by ring
    _ = _ := by rw [hPrice]

end QG.Scalar.Dynamics.Einstein
