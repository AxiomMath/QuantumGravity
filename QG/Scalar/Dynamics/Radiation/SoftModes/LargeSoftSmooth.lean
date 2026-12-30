import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftMedium
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
import QG.Scalar.Geometry.Flow.WordNorm

/-! Medium-scale clock estimates in the fitted energy coordinate. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Recognition Canonical Scattering Fields QG.Spectral
open Geometry.Dirichlet (xNorm_zero_eq_normAmp)

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softLabel_maximum (M : ℕ → ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, (∀ m, xNorm m y ≤ M m) →
      1 + L^2 * normAmp y ^ 2 ≤ L^(3:ℝ) := by
  filter_upwards [eventually_ge_atTop (1 + (M 0)^2)] with L hL
  intro y hy
  have hY₀ : 0 ≤ normAmp y := Real.sqrt_nonneg _
  have hY : normAmp y ≤ M 0 := by simpa only [xNorm_zero_eq_normAmp] using hy 0
  have h₀ : 1 ≤ L := by linarith [sq_nonneg (M 0)]
  calc
    _ ≤ L^2 * (1 + (M 0)^2) := by
      rw [mul_add, mul_one]
      exact add_le_add (one_le_pow₀ h₀) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hY₀ hY 2) (sq_nonneg L))
    _ ≤ L^2 * L := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
    _ = _ := by norm_num [pow_succ]

/-- Pay a single displacement moment at any slightly enlarged energy radius,
including radii close to the vacuum. -/
theorem softLabel_radius (c : Constants) (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) →
      Amplitude (toAmp c y) →
      let g := L • toAmp c y
      let d := 1 + L^2 * normAmp y^2
      Amplitude g ∧ 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re = d ∧
        Amplitude (weightAmp (softConcentrationWeight c N) g) ∧
        normAmp (weightAmp (softConcentrationWeight c N) g) ≤ Real.sqrt (d*L^ξ) := by
  obtain ⟨A,_,hA,hLabel⟩ := softLabel_effectiveSize c M hM
  filter_upwards [eventually_ge_atTop (1:ℝ), hA N (ξ/2) (by positivity)] with L hL hCost
  intro y hy hY ha g d
  obtain ⟨hD,hW,_⟩ := hLabel L hL y hy hY ha
  refine ⟨line_valid ha _,hD,(hW N).2.1,(hW N).2.2.2.trans ?_⟩
  have hd : 0 ≤ d := by unfold d; positivity
  rw [hD, Real.sqrt_mul hd, Real.sqrt_eq_rpow (L^ξ), ← Real.rpow_mul (zero_le_one.trans hL),
    mul_one_div]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (by simpa only [id,zero_add] using hCost)) (Real.sqrt_nonneg _)

/-- Uniform in all the smooth fitted energy labels in the stated ball.
The stage price is the only smallness test on the first weighted norm. -/
theorem soft_radial_smooth (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {η : ℝ}, 0 < η → ∀ j : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R.d.windows.stage (L^5) : ℝ)) ≤ ε →
      let d := 1 + L^2 * normAmp y^2
      L^η < d → ∀ {v : x.H.E}, boundedEnergy x (min (d*L^(-η)) (L^(91/100 : ℝ))) v →
      let z := S.scaling L (S.displacement (L • toAmp c y) v)
      ∀ T : ℝ, ‖x.F.free (L*T) (f.radial z) - f.radial (x.F.free (L*T) z)‖ ≤
        K * (1+|T|/c.hbar) * L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨δ,hδ,hMedium⟩ := soft_radial_medium R S hF hLower hUpper
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨δ*c.hbar/(2*c.length^2),by positivity [c.quantum],?_⟩
  intro M hM η hη j
  obtain ⟨A,_,hA,hLabel⟩ := softLabel_effectiveSize c M hM
  obtain ⟨K,hK,hPrice⟩ := hMedium hη A hA j
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),softLabel_maximum M,hPrice] with L hL hMax hPrice
  intro y hy hY ha hSmall d hd v hv z T
  obtain ⟨hD,hW,hSq⟩ := hLabel L hL y hy hY ha
  let J : ℝ := 1+(R.d.windows.stage (L^5):ℝ)
  have hJ : 0 < J := by unfold J; positivity
  have hCenter : responseCoherentSquareCenter (toAmp c y) ≤ (δ/J)/c.length^2/2 := by
    apply hSq.trans
    rw [div_le_iff₀ c.quantum]
    apply (mul_le_mul_iff_left₀ hJ).mp
    exact hSmall.trans_eq (by field_simp)
  have hFlight := hPrice ha
  dsimp only at hFlight
  rw [hD] at hFlight
  apply hFlight hd (hMax hY) hCenter (fun m => ⟨(hW m).1,(hW m).2.2.1⟩) _ hv T
  intro m
  have h := (hW m).2.2.2
  rw [hD] at h
  exact ⟨(hW m).2.1,h⟩

end QG.Scalar.Dynamics.Radiation
