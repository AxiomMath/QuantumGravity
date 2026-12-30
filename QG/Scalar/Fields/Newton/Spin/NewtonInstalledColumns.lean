import QG.Scalar.Fields.Newton.Spin.NewtonWickMargin
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad

/-! Actual columns on the active shells of the selected Einstein fit. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral Geometry.Dirichlet
open Canonical.CellRegion (scale)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀)

set_option maxHeartbeats 1000000 in
/-- For every near radius and every incident vector the six values
and the two Taylor margins come from the same dilated label. -/
theorem newton_installed_columns (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hSmall : newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hℓ : ∀ᶠ j in atTop, 1 ≤ ℓ j)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' Q)) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
      normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      let e := normAmp (toEnergy c f)^2
      ∀ i : ℕ, L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e) →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          NewtonDyadColumns d P f L i (newtonDyadWick d a b ℓ f L i)
            (S.scaling L (S.displacement (L • f) v)) N := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨b₁,hb₁,B,_,s,hs,hRange⟩ := newton_energy_range hQ hCompact
  obtain ⟨r,hr,hWick⟩ := newton_wick_dyad d P S hFree hCost hQ hCompact
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hWidth := (d.windows.unbounded.comp hScale).eventually hℓ
  refine ⟨min s r,lt_min hs hr,?_⟩
  filter_upwards [hWick, eventually_gt_atTop (0:ℝ),
    near_dyad_tail (B := B) hb₁ (mul_pos hm A.a_pos) hWidth] with L hWL hL hTail
  intro p hp f hy hY hClose hf hfW h₁₇ e i hi v N hv
  have hE := (amplitude_norm_of_X hy).1
  have hLate := (hTail e (hRange p hp hE (hClose.trans (min_le_left _ _))) i hi).1
  refine hWL p hp hE (hClose.trans (min_le_right _ _)) hf hfW h₁₇ i hi ?_ hv
  intro hActive q _
  have hMass := left_ne_zero_of_mul (show movingOrderedWaitTaylorMassProfile c a (L/scale i*e) *
    newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L ≠ 0 from hActive)
  exact newton_wick_margin A.a_pos hSmall b ℓ (d.windows.stage (scale i)) hLate hL
    (by unfold scale; positivity) hf hy hY hMass q

end QG.Scalar.Fields
