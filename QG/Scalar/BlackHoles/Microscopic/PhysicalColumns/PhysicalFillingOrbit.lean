import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingRestored

/-! The spatial part of the Fourier collar uses the same physical translations as the
canonical exterior graph, with the opposite sign. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Microscopic.PhysicalFillingOrbit

open QG.Scalar.Binding.PressureFillingNeutralSpectral (translation)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open PhysicalFillingExterior (test_exteriorMass)
open PhysicalFillingRestored (restored_exteriorMass_le)
open PhysicalFillingWindowTransfer (ShortFlight)
open private translation_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private momentum_units from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

variable {c : Constants} (x : Realized c)

theorem translation_eq_restore_neg (z : Space3) (v : x.H.E) :
    translation x z v = restore x 0 (-z) v := by
  rw [translation_apply, restore]
  congr 2
  funext p
  simp only [character, forward, zero_mul, zero_div, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul, zero_sub, real_inner_smul_left, neg_mul, neg_neg,
    inner_neg_left, cis]
  have hUnits : (c.length * ⟪z, p.2⟫_ℝ) / c.hbar = ⟪z, p.2⟫_ℝ / c.mass := by
    calc
      _ = ⟪z, p.2⟫_ℝ * (c.length / c.hbar) := by ring
      _ = _ := by rw [momentum_units, div_eq_mul_inv]
  rw [hUnits, mul_comm]

private theorem restore_integrable {n : ℕ} (v : x.H.E) (X : Space3) (σ : Spins n)
    (hf : Integrable (fun k => x.F.wave n v k σ)) :
    Integrable (fun k => x.F.wave n (restore x 0 X v) k σ) := by
  have h₁ : AEStronglyMeasurable (fun k => x.F.wave n (restore x 0 X v) k σ) volume :=
    ((x.F.valid n (restore x 0 X v)).1 σ).aestronglyMeasurable
  refine hf.norm.mono' h₁ ?_
  filter_upwards [PhysicalRecoilMomentum.restore_wave_momentum X v n] with k hk
  rw [hk, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- A bound for the free short flight at a smaller physical radius already
supplies the full orbit hypothesis. The extra distance is at most Aρ. -/
theorem shortFlight_of_free {H : Hilbert} (V : Iso H x.H) {a : ℝ} (ha : 0 < a)
    (n : ℕ) {r₀ r A ρ ε : ℝ} (hA : 0 < A)
    (hMargin : a * r₀ / c.length + A * ρ ≤ a * r / c.length)
    (hInt : ∀ (u : H.E) (t : ℝ), |t| < ρ → ∀ σ : Spins n,
      Integrable (fun k => x.F.wave n (x.F.free (-(A*c.length*t)) (V u)) k σ))
    (hFree : ∀ (u : H.E) (t : ℝ), |t| < ρ →
      ‖test x ha r₀ n (x.F.free (-(A*c.length*t)) (V u))‖ ≤ ε * ‖u‖) :
    ShortFlight x V ha n r A ρ ε := by
  intro u t y ht hy
  let v := x.F.free (-(A*c.length*t)) (V u)
  let X := -(A • y)
  rw [translation_eq_restore_neg]
  have hDisplacement : a * r₀ / c.length + ‖X‖ ≤ a * r / c.length := by
    apply le_trans _ hMargin
    rw [show ‖X‖ = A * ‖y‖ by simp [X, norm_smul, abs_of_pos hA]]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hy.le hA.le) _
  have hTail := restored_exteriorMass_le x ha n r₀ (a*r/c.length) v (hInt u t ht) X hDisplacement
  rw [← test_exteriorMass x ha n r (restore x 0 X v)
    (fun σ => restore_integrable x v X σ (hInt u t ht σ))] at hTail
  apply le_trans _ (hFree u t ht)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hTail

end QG.Scalar.Microscopic.PhysicalFillingOrbit
