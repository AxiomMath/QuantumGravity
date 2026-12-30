import QG.Scalar.Laboratory.Paths.PathPeak
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import QG.Boson.Free
import QG.Spectral.Forms

/-! Uniform capped true-energy prices for unnormalized export columns. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral Witness

open private root_columns_of_finite_mean rootMoment_eq_lintegral
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem pathExport_cap_le_integral (v : x.H.E) {k : ℝ} (hk : 0 < k) :
    ENNReal.ofReal (⟪v, PathPeak.energyCap x k v⟫_ℂ).re ≤
      ∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law v := by
  let := x.D.energy.finite v
  change ENNReal.ofReal (⟪v, x.D.energy.bounded (cost k) v⟫_ℂ).re ≤ _
  rw [boundedDiag x.D.energy (costBB hk.le)]
  change ENNReal.ofReal ((∫ a, (clip k a : ℂ) ∂x.D.energy.law v).re) ≤ _
  rw [integral_complex_ofReal, Complex.ofReal_re,
    ofReal_integral_eq_lintegral_ofReal (clipInt _ hk.le) (ae_of_all _ (clipNonneg k))]
  apply lintegral_mono_ae
  filter_upwards [positiveAE x.D.positive v] with a ha
  exact ENNReal.ofReal_le_ofReal (clipLtId ha k)

/-- A laboratory-scale half-energy graph bound pays the capped true energy
of each unnormalized export column on the original state. -/
theorem pathExport_charge_of_half (S : Sectors x.H) (hs : x.F = S.fock c.hbar)
    {C₀ B D : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (form : ∀ v : x.H.E,
      (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
        ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v)) :
    ∃ P ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (ρ : State x.H) (M : Op x.H),
      (inFrame x.J.symm ρ).mean x.F.energy ≤ ENNReal.ofReal (B * L) →
      (∀ {v y : x.H.E}, Graph (x.F.energy.power (1 / 2)) (x.J.symm v) y →
        x.F.energy.graphBound (1 / 2) (x.J.symm (M v)) (D * (‖y‖ + Real.sqrt L * ‖v‖))) →
      ∀ k > (0 : ℝ), (ρ.read (M.adjoint * PathPeak.energyCap x k * M)).re ≤ P * L := by
  let K := C₀ * (2 * D ^ 2)
  have hK : 0 ≤ K := by
    dsimp only [K]
    rw [pow_two]
    exact mul_nonneg hC₀ (mul_nonneg (by norm_num) (mul_nonneg hD hD))
  refine ⟨K * (B + 2), by positivity, ?_⟩
  intro L hL ρ M hMean hGraph k hk
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hF : x.F.energy.nonnegative := by
    rw [hs]
    exact positiveMarginal _ (charge_future (S.fock c.hbar) c.quantum.le)
  let σ := inFrame x.J.symm ρ
  have hσ : σ.mean x.F.energy ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMean
  obtain ⟨p, hp, hpSum⟩ := root_columns_of_finite_mean hF hσ
  have hpMean : stateMean σ x.F.energy ≤ B * L := by
    rw [stateMean, ← ENNReal.toReal_ofReal (mul_nonneg hB hL₀)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hMean
  have hMajorSum := (hpSum.add (ρ.trace_one.mul_left (1 + L))).mul_left K
  have hRead := Complex.hasSum_re (readSum ρ (M.adjoint * PathPeak.energyCap x k * M))
  refine (hasSum_le (fun n => ?_) hRead hMajorSum).trans ?_
  · let v := ρ.vec n
    have hpv : Graph x.F.energy.root (x.J.symm v) (p n) := hp n
    have hv : x.J.symm v ∈ (x.F.energy.power (1 / 2)).domain :=
      (halfPowerDomain hF).symm ▸ hpv.choose
    obtain ⟨y, hy⟩ := graphExists.mp hv
    obtain ⟨z, hz, hNz⟩ := hGraph hy
    have hm : x.J.symm (M v) ∈ x.F.energy.root.domain := halfPowerDomain hF ▸ hz.choose
    obtain ⟨q, hq⟩ := graphExists.mp hm
    have hqSq : ‖q‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [halfPowerNorm hF hq hz]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hqBound : ‖q‖ ^ 2 ≤ (2 * D ^ 2) * (‖p n‖ ^ 2 + (1 + L) * ‖v‖ ^ 2) := by
      calc
        ‖q‖ ^ 2 ≤ ‖z‖ ^ 2 := hqSq
        _ ≤ (D * (‖y‖ + Real.sqrt L * ‖v‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hNz 2
        _ = D ^ 2 * (‖y‖ + Real.sqrt L * ‖v‖) ^ 2 := mul_pow _ _ _
        _ ≤ D ^ 2 * (2 * (‖y‖ ^ 2 + (Real.sqrt L * ‖v‖) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
          nlinarith [sq_nonneg (‖y‖ - Real.sqrt L * ‖v‖)]
        _ = _ := by
          rw [halfPowerNorm hF hpv hy, x.J.symm.norm_map, mul_pow, Real.sq_sqrt hL₀]
          ring
    have hForm := form (x.J.symm (M v))
    rw [x.J.apply_symm_apply, rootMoment_eq_lintegral hF hq,
      ← ENNReal.ofReal_mul hC₀] at hForm
    have hCap := (pathExport_cap_le_integral (M v) hk).trans hForm
    have hCap' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ (sq_nonneg ‖q‖))).mp hCap
    change (⟪v, (M.adjoint * PathPeak.energyCap x k * M) v⟫_ℂ).re ≤
      K * (‖p n‖ ^ 2 + (1 + L) * ‖v‖ ^ 2)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    exact hCap'.trans ((mul_le_mul_of_nonneg_left hqBound hC₀).trans_eq
      (mul_assoc C₀ (2 * D ^ 2) _).symm)
  · change K * (stateMean σ x.F.energy + (1 + L) * 1) ≤ K * (B + 2) * L
    rw [mul_one]
    calc
      _ ≤ K * (B * L + (1 + L)) := mul_le_mul_of_nonneg_left (add_le_add_left hpMean _) hK
      _ ≤ K * ((B + 2) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hK
      _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Laboratory
