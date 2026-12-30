import QG.Scalar.Dynamics.Einstein.Opening.OpeningWick
import QG.Scalar.Dynamics.Einstein.Opening.OpeningDyad
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum

/-! `sp:II:relative`. Use T = L e as the reference length. The trial mass still sees the
incident label at the physical scale L. This gives both the Taylor margins and a vanishing
relative price before the five rows are added. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (newtonSignedValue)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Intersect this cap with the trial selection before choosing the
two continuations. It depends only on the given physical constants. -/
def openingScaleCap (c : Constants) : ℝ := (opening_wick_small c).choose

theorem openingScaleCap_pos (c : Constants) : 0 < openingScaleCap c :=
  (opening_wick_small c).choose_spec.1

private theorem opening_shell_comp {L T r : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < r) (g : Amp) :
    newtonShellLabel (newtonShellLabel g L T) T r = newtonShellLabel g L r := by
  have h : dilate (T/r) ((L/T) • dilate (L/T) g) =
      (L/T) • dilate (T/r) (dilate (L/T) g) := by
    simpa only [Complex.coe_smul] using dilate_smul_amp (T/r) (L/T : ℝ) (dilate (L/T) g)
  unfold newtonShellLabel
  rw [h, dilate_compose (div_pos hT hr) (div_pos hL hT), smul_smul,
    show T/r * (L/T) = L/r by field_simp]

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- At unit energy all near shells have an arbitrarily small scalar.
The same tail puts both ordered copies on the Taylor interval. -/
theorem opening_unit_values (ha : a ≤ openingScaleCap c)
    (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto (fun j => (b j : ℝ)) atTop atTop)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ {L : ℝ}, 0 < L → ∀ {g : Amp}, Amplitude g → X 2 (toEnergy c g) →
        xNorm 2 (toEnergy c g) ≤ ρ → L * normAmp (toEnergy c g)^2 = T →
        let f := newtonShellLabel g L T
        Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
        X 2 (toEnergy c f) → normAmp (toEnergy c f)^2 = 1 →
        ∀ i, T / 4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*T →
          |newtonSignedValue d P f T i| ≤ ε / 5 ∧
          (newtonGramValue d A f T i ≠ 0 →
            ∀ q, q = 1 ∨ q = 2 →
              |(newtonDyadWick d a (fun j => b j) ℓ f T i q).1| ≤ P.b₀*a^3/2) := by
  have hma : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  let K := 4 / (c.mass*a)
  have hK : 0 < K := div_pos (by norm_num) hma
  obtain ⟨δ,hδ,dyad⟩ := opening_dyad_small d P hP hC hb S hFree (ε/5/K) (by positivity)
  have hMargin : 0 < P.b₀*a^3/2 := by positivity [P.positive,A.a_pos]
  obtain ⟨ρ,hρ,wick⟩ := (opening_wick_small c).choose_spec.2 A.a_pos ha (fun j => b j)
    ℓ hℓ _ (lt_min hδ hMargin)
  have hStage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hTail := near_dyad_tail (B := 1) one_pos hma
    ((eventually_ge_atTop m).and (dyad.and (hStage.eventually wick)))
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hTail,eventually_ge_atTop (1:ℝ)] with T hRows hT
  intro L hL g hg hX hSize hEq f hf hw hy hUnit i hNear
  have hT₀ := zero_lt_one.trans_le hT
  have hr : 0 < scale i := by unfold scale; positivity
  obtain ⟨⟨hi,hPrice,hRaw⟩,hRatio⟩ :=
    hRows 1 ⟨le_rfl,le_rfl⟩ i (by simpa only [mul_one] using hNear)
  let j := d.windows.stage (scale i)
  have hj : P.first ≤ j := (P.onset i hi).choose
  have hMass (hActive : movingOrderedWaitTaylorMassProfile c a
      (T / scale i * normAmp (toEnergy c f)^2) ≠ 0) :
      movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c g)^2) ≠ 0 := by
    rw [div_mul_eq_mul_div, hEq]
    rwa [hUnit,mul_one] at hActive
  have hWick (hActive : movingOrderedWaitTaylorMassProfile c a
      (T / scale i * normAmp (toEnergy c f)^2) ≠ 0) (q : ℝ) (hq : q = 1 ∨ q = 2) :
      |(newtonDyadWick d a (fun j => b j) ℓ f T i q).1| ≤ min δ (P.b₀*a^3/2) := by
    have hq₁ : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
    unfold newtonDyadWick f
    rw [opening_shell_comp hL hT₀ hr]
    exact hRaw (P.start.trans hj) (P.lower j hj) (P.upper j hj) hL hr hg hX hSize
      (hMass hActive) hq₁
  constructor
  · have hBound : scale i / T ≤ K := (div_le_iff₀ hT₀).mpr (by
      simpa only [K,mul_one] using hRatio)
    exact (hPrice hT hf hw hy (by simpa only [hUnit,mul_one] using hNear.1)
      (fun h q hq => (hWick h q hq).trans (min_le_left _ _))).trans
        ((mul_le_mul_of_nonneg_right hBound (by positivity : 0 ≤ ε/5/K)).trans_eq
          (mul_div_cancel₀ _ hK.ne'))
  · intro hActive q hq
    unfold newtonGramValue at hActive
    exact (hWick (left_ne_zero_of_mul hActive) q hq).trans (min_le_right _ _)

end QG.Scalar.Dynamics.Einstein
