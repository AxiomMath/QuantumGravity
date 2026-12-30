import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerLow
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator

/-! The power-small approximation controls both columns of the moving generator. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private wickDomain pulseWickShift_change from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator
open private movingPowerCentre_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerLow

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ}

/-- The same finite k controls all positions in the signed colour
step. The column v here is in the comoving, undisplaced coordinates. -/
theorem PulseColourApproxPower.defect {S : Sectors x.H} {w : SplittingWindows N c}
    {U : Fin 2 → ℕ → ℕ → Op x.H} {T : ℕ → Fin 2 → (wickDomain S c →ₗ[ℂ] x.H.E)}
    {δ : ℝ} (h : PulseColourApproxPower S w U T δ) (A : ℕ → ℝ) (j : ℕ) :
    ∃ p : ℕ, 3 ≤ p ∧ ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, ∀ i {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
      (S.fock c.hbar).energy.graphBound p v (B*(L^(181/200:ℝ))^p) →
      ∀ {y}, MovingPowerCentre c L A δ y → ∀ {X g : Amp}, X = dilate L (L • toAmp c y) →
      ∀ {r Q E B₁ : ℝ}, 0 ≤ E →
      (S.fock (L*c.hbar)).energy.graphBound 1 (S.scaling L v) B₁ →
      PulseWickShift S c (T M i) L X g r Q E →
      IdealColourFiniteDefect S (idealColourFinitePrefix w S U i M k)
        (L*c.hbar) (-1/c.hbar) X g (S.scaling L v) r Q
        (E*B₁ + |-1/c.hbar| * (2*(L^(-(j:ℝ))*B))) := by
  obtain ⟨p,hp,hApprox⟩ := h A j 3
  refine ⟨p,hp,?_⟩
  filter_upwards [hApprox, eventually_ge_atTop (1:ℝ)] with L hL h₁
  intro M
  filter_upwards [hL M] with k hk
  intro i v B hv hTop y hy X g hX r Q E B₁ hE hGraph hShift
  have hLeft := hk i hv hTop (movingPowerCentre_zero h₁ hy)
  have hRight := hk i hv hTop hy
  simp only [toAmp_zero, smul_zero, S.displacement_zero] at hLeft
  simp only [S.scaling_displacement (zero_lt_one.trans_le h₁) (line_valid hy.amplitude L), ← hX] at hRight
  obtain ⟨ha, hA⟩ := hLeft
  obtain ⟨hb, hB⟩ := hRight
  intro z u hz hu
  exact pulseWickShift_change S c _ _ hShift ha hb hA hB hGraph hE hz hu

end QG.Scalar.Dynamics.Radiation
