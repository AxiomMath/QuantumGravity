import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPower
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingCut

/-! The power-small approximation on the two clipped laboratory columns. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private moving_cut_comoving_graph from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingCut

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ}

private theorem movingPowerCentre_zero {L δ : ℝ} {A : ℕ → ℝ} {y : Amp} (hL : 1 ≤ L)
    (hy : MovingPowerCentre c L A δ y) : MovingPowerCentre c L A δ 0 := by
  refine ⟨Geometry.x_zero, by rw [toAmp_zero]; exact zero_amplitude, ?_, ?_⟩
  · intro m
    rw [Geometry.xNorm_zero]
    exact (Geometry.xNorm_nonneg m y).trans (hy.bound m)
  · rw [Geometry.xNorm_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hL) _

/-- A single window choice at each prefix gives the desired approximation on
both laboratory columns below the clipping energy, uniformly in the centre. -/
theorem PulseColourApproxPower.moving_low {S : Sectors x.H} {w : SplittingWindows N c}
    {U : Fin 2 → ℕ → ℕ → Op x.H}
    {T : ℕ → Fin 2 → ((idealColourEnergyPower S c).domain →ₗ[ℂ] x.H.E)}
    {δ : ℝ} (h : PulseColourApproxPower S w U T δ) (A : ℕ → ℝ) (q : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ i {y}, MovingPowerCentre c L A δ y →
      ∀ u : (idealColourEnergyPower S c).domain,
        (S.fock c.hbar).energy.P (Iic (L^(-96/1000:ℝ))) u = (u : x.H.E) →
        let D := S.displacement (dilate L (L • toAmp c y))
        let A₀ := idealColourFinitePrefix w S U i M k
        ∃ huD : D (u : x.H.E) ∈ (idealColourEnergyPower S c).domain,
          ‖A₀ u - T M i u‖ ≤ (L⁻¹)^q * ‖(u : x.H.E)‖ ∧
          ‖A₀ (D (u : x.H.E)) - T M i ⟨D (u : x.H.E), huD⟩‖ ≤ (L⁻¹)^q * ‖(u : x.H.E)‖ := by
  obtain ⟨p,_,hApprox⟩ := h A q 0
  filter_upwards [hApprox, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).eventually_ge_atTop 2]
    with L hL hL₁ hGain
  have hL₀ := zero_lt_one.trans_le hL₁
  let d := L^(-96/1000 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg hL₀.le _
  have hCap : 1+L*d ≤ L^(181/200 : ℝ) := by
    have hId : L*d = L^(904/1000 : ℝ) := by
      rw [show L*d = L^(1:ℝ) * L^(-96/1000:ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hL₀]
      norm_num
    have hBase : 1 ≤ L*d := by
      rw [hId]
      exact Real.one_le_rpow hL₁ (by norm_num)
    calc
      _ ≤ 2*(L*d) := by linarith
      _ ≤ L^(1/1000:ℝ) * (L*d) := mul_le_mul_of_nonneg_right hGain (mul_nonneg hL₀.le hd)
      _ = _ := by rw [hId, ← Real.rpow_add hL₀]; norm_num
  intro M
  filter_upwards [hL M] with k hk
  intro i y hy u hu D A₀
  let v := (S.scaling L).symm (u : x.H.E)
  have hv : ‖v‖ ≤ ‖(u : x.H.E)‖ := by dsimp only [v]; rw [LinearIsometryEquiv.norm_map]
  obtain ⟨z, hz, hzN⟩ := moving_cut_comoving_graph S c hL₀ hd p hu
  have hGraph : (S.fock c.hbar).energy.graphBound p v
      (‖(u : x.H.E)‖*(L^(181/200:ℝ))^p) :=
    ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hCap _) (norm_nonneg _))⟩
  have hLeft := hk i hv hGraph (movingPowerCentre_zero hL₁ hy)
  have hRight := hk i hv hGraph hy
  simp only [toAmp_zero, smul_zero, S.displacement_zero, v,
    LinearIsometryEquiv.apply_symm_apply] at hLeft
  simp only [S.scaling_displacement hL₀ (line_valid hy.amplitude L), v,
    LinearIsometryEquiv.apply_symm_apply] at hRight
  obtain ⟨_, hA⟩ := hLeft
  obtain ⟨huD, hAD⟩ := hRight
  have hPower : L^(-(q:ℝ)) = (L⁻¹)^q := by rw [Real.rpow_neg hL₀.le, Real.rpow_natCast, inv_pow]
  rw [hPower] at hA hAD
  exact ⟨huD, hA, hAD⟩

end QG.Scalar.Dynamics.Radiation
