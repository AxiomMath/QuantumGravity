import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureNaturalConeLog
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedFullLog

/-! The logarithm of the relative resolvent on the original momentum
form domain. The same enlarged spectrum enters the fourth-root
comparison and the one-particle momentum estimate. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ClosedSubmodule ENNReal

namespace QG.Scalar.Laboratory.Enlargement

/-- The primal column comparison with the trial adjoint in the given
observation algebra. The zero trial is available in every such algebra. -/
def areaPrimalColumn {K : Hilbert} (M : Algebra K) (s : ℝ) (b v o : K.E) : ℝ :=
  sSup ((fun X => areaColumnTrial s b v o X) '' {X : Op K | X.adjoint ∈ M})

/-- The integrated cost in Volume III, `sp:III:rough-cost`, on the
original column and the exact half-power momentum and count domain.
The constant precedes the cutoff radius, the normalized comparison
state, and the trial algebra contained in the physical enlargement. -/
theorem physical_enlarged_rough_cost_of_naturalCone
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R (hR : 1 ≤ R) (v : x.H.E), ‖v‖ = 1 →
      RelativePolarOnEnclosure x.F (physical_enlargedStandard B t R hR).toClosedSubmodule v →
      ∀ N : Algebra x.H, 0 ∈ N →
        N ⊆ generated (screenWeylGenerators x.F
          (physical_enlargedStandard B t R hR).toClosedSubmodule.toSubmodule) →
        ∀ {b y : x.H.E}, Graph ((enclosureBudgetSpectrum x.F R).power (1/2)) b y →
          (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
            (u⁻¹ * areaPrimalColumn N u⁻¹ b v x.F.o)) ≤
          ENNReal.ofReal (2 * (Real.log 2 * ‖b‖ ^ 2 +
            (Real.log 3 + C / 2) * (‖y‖ ^ 2 - ‖b‖ ^ 2))) := by
  obtain ⟨C,hC,hMomentum⟩ := physical_enlarged_amplifiedFullLog_bound B t
  refine ⟨C,hC,?_⟩
  intro R hR v hv hPolar N hZero hN b y hy
  obtain ⟨A,W,KR,hA,hW,hTomita,hGraph,hTrial,hLog⟩ :=
    physical_enlarged_relative_logForm_of_naturalCone B t R hR v hv hPolar
  obtain ⟨z,hz,hzBound⟩ := hMomentum R hR KR hTomita W hW hGraph hy
  have hPrimal (s : ℝ) (hs : 0 < s) :
      areaPrimalColumn N s b v x.F.o ≤ ∫ k, k / (s+k) ∂A.law b := by
    apply csSup_le
    · exact ⟨_,⟨0, by simpa only [Set.mem_ofPred_eq, map_zero] using hZero, rfl⟩⟩
    · rintro _ ⟨X,hX,rfl⟩
      exact hTrial s hs b X (hN hX)
  calc
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (u⁻¹ * (∫ k, k / (u⁻¹+k) ∂A.law b)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with u hu
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hPrimal _ (inv_pos.mpr hu.1)) (inv_nonneg.mpr hu.1.le))
    _ = ∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b := areaDualForm_log_cost A hA b
    _ ≤ 2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂W.law b := hLog b
    _ = ENNReal.ofReal (2 * ‖z‖ ^ 2) := by
      rw [amplifiedPositiveLogRoot_lintegral W hz, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hzBound (by norm_num))

end QG.Scalar.Laboratory.Enlargement
