import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import QG.Boson.Free
import QG.Spectral.Forms

/-! Free-energy mean after the wait from the centered column estimate. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral Witness
open private root_columns_of_finite_mean rootMoment_eq_lintegral stateMean_eq_column_lintegrals
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

set_option autoImplicit false

/-- The signed wait's centered graph estimate gives a uniform linear
free-energy mean bound on the ordinary cut of the waited state. -/
theorem pathWait_cutMean_of_centred_half {c : Constants} (x : Realized c)
    {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ P ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (a t : ℝ) (ρ : State x.H),
      (inFrame x.J.symm ρ).mean x.F.energy ≤ ENNReal.ofReal (B * L) →
      appliesRms ρ x.D.energy.operator a (D * Real.sqrt L) →
      (∀ {v u y : x.H.E}, Graph x.D.energy.operator v u →
        Graph (x.F.energy.power (1 / 2)) (x.J.symm v) y →
        x.F.energy.graphBound (1 / 2) (x.J.symm (x.wait t v)) (‖y‖ + C * ‖u - a • v‖)) →
      (inFrame x.J.symm (inFrame (x.wait t) ρ)).mean x.F.energy ≤
        ENNReal.ofReal (P * L) := by
  have hC₂ := pow_nonneg hC 2
  have hD₂ := pow_nonneg hD 2
  refine ⟨2 * (B + 1 + C ^ 2 * D ^ 2),
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg hB zero_le_one) (mul_nonneg hC₂ hD₂)),
    ?_⟩
  intro L hL a t ρ hMean hRms hGraph
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let F := x.F.energy
  have hF : F.nonnegative := (freeOrbit x.F c.quantum).positive
  let σ := inFrame x.J.symm ρ
  let τ := inFrame x.J.symm (inFrame (x.wait t) ρ)
  have hσ : σ.mean F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMean
  obtain ⟨p, hp, hpSum⟩ := root_columns_of_finite_mean hF hσ
  have hpMean : stateMean σ F ≤ B * L := by
    rw [stateMean, ← ENNReal.toReal_ofReal (mul_nonneg hB hL₀)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hMean
  obtain ⟨u, hu, huRms⟩ := hRms
  let r (n : ℕ) := ‖u n - a • ρ.vec n‖
  have hrSq (n : ℕ) : 0 ≤ r n ^ 2 := sq_nonneg _
  have hrFinite : (∑' n, ENNReal.ofReal (r n ^ 2)) < ⊤ := huRms.trans_lt ENNReal.ofReal_lt_top
  have hrSum : Summable (fun n => r n ^ 2) :=
    (Fields.nonnegative_series_iff _ hrSq).mp hrFinite
  have hrMean : (∑' n, r n ^ 2) ≤ D ^ 2 * L := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD₂ hL₀)).mp
    rw [ENNReal.ofReal_tsum_of_nonneg hrSq hrSum]
    simpa only [mul_pow, Real.sq_sqrt hL₀] using huRms
  let m (n : ℕ) := 2 * (‖p n‖ ^ 2 + ‖ρ.vec n‖ ^ 2 + C ^ 2 * r n ^ 2)
  have hm : HasSum m (2 * (stateMean σ F + 1 + C ^ 2 * ∑' n, r n ^ 2)) :=
    ((hpSum.add ρ.trace_one).add (hrSum.hasSum.mul_left (C ^ 2))).mul_left 2
  have hmNonneg (n : ℕ) : 0 ≤ m n := by dsimp [m]; positivity
  refine (show τ.mean F ≤ ENNReal.ofReal (2 * (stateMean σ F + 1 + C ^ 2 * ∑' n, r n ^ 2)) from
    ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [stateMean_eq_column_lintegrals, ← hm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hmNonneg hm.summable]
    apply ENNReal.tsum_le_tsum
    intro n
    let v := ρ.vec n
    have hpv : Graph F.root (x.J.symm v) (p n) := hp n
    have hv : x.J.symm v ∈ (F.power (1 / 2)).domain := (halfPowerDomain hF).symm ▸ hpv.choose
    obtain ⟨y, hy⟩ := graphExists.mp hv
    obtain ⟨z, hz, hNz⟩ := hGraph (hu n) hy
    have hw : x.J.symm (x.wait t v) ∈ F.root.domain := halfPowerDomain hF ▸ hz.choose
    obtain ⟨q, hq⟩ := graphExists.mp hw
    change (∫⁻ e, ENNReal.ofReal e ∂F.law (x.J.symm (x.wait t v))) ≤ _
    rw [rootMoment_eq_lintegral hF hq]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖q‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [halfPowerNorm hF hq hz]
        exact le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ (‖y‖ + C * r n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNz 2
      _ ≤ 2 * (‖y‖ ^ 2 + (C * r n) ^ 2) := by
        nlinarith [sq_nonneg (‖y‖ - C * r n)]
      _ = m n := by
        rw [halfPowerNorm hF hpv hy, x.J.symm.norm_map, mul_pow]
        unfold m v
        ring
  · calc
      _ ≤ 2 * (B * L + L + C ^ 2 * (D ^ 2 * L)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hpMean hL)
          (mul_le_mul_of_nonneg_left hrMean hC₂)) (by norm_num)
      _ = _ := by ring

end QG.Scalar.Laboratory
