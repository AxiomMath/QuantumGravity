import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardCoefficient

/-! Energy control for the integral columns that form the localized Gram kernel. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialLp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialColumnHilbert

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1)
variable (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)

/-- Apply a single localized column to a measured leg on its original
Lebesgue measure. The finite sum uses all scalar and tensor components. -/
def trialLocalGramLeg (g θ θ' : Space3 → ℝ) (f : Amp) (p : Space3)
    (a : Component) : ℂ :=
  ∑ d, ∫ k, trialLocalizedColumn g θ θ' a d p k * f k d

theorem trialLocalGramLeg_eq (f : Amp) (p : Space3) (a : Component) :
    trialLocalGramLeg g θ θ' f p a = trialLocalizedWave g θ θ' 0 f p a := by
  unfold trialLocalGramLeg trialLocalizedWave
  apply Finset.sum_congr rfl
  intro d _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by unfold trialLocalizedColumn; ring

include hg hθ hθ' in
theorem trialLocalGramLeg_measurable {S : Type*} [MeasurableSpace S]
    {f : S × Space3 → Component → ℂ} (hf : ∀ d, Measurable (fun z => f z d))
    (a : Component) :
    Measurable (fun z : S × Space3 =>
      trialLocalGramLeg g θ θ' (fun k => f (z.1,k)) z.2 a) := by
  unfold trialLocalGramLeg
  apply Finset.measurable_sum
  intro d _
  exact (((trialLocalizedColumn_measurable hg hθ hθ' a d).comp
    (measurable_fst.snd.prodMk measurable_snd)).mul
    ((hf d).comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

include hg hG hθ hθ₁ hθ' hθ'₁ in
/-- The Cartesian integral column contracts the physical summed squared
L² norm with constant one, uniformly in the size of each annulus. -/
theorem trialLocalGramLeg_lintegral_le (hgi : Integrable g) (f : Amp)
    (h₂ : ∀ d, MemLp (fun k => f k d) 2 volume)
    (h₁ : ∀ d, Integrable (fun k => (θ k : ℂ) * f k d)) :
    (∫⁻ p, ∑ a, ‖trialLocalGramLeg g θ θ' f p a‖ₑ ^ (2 : ℕ)) ≤
      ∫⁻ k, ∑ d, ‖f k d‖ₑ ^ (2 : ℕ) := by
  let v (d : Component) := (h₂ d).toLp (fun k => f k d)
  have hv : ∀ᵐ k ∂volume, ∀ d, v d k = f k d :=
    ae_all_iff.mpr fun d => (h₂ d).coeFn_toLp
  have hi (d : Component) : Integrable (fun k => (θ k : ℂ) * v d k) := by
    apply (h₁ d).congr
    filter_upwards [hv] with k hk
    rw [hk d]
  let w := trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ 0 v
  have hw : ∀ᵐ p ∂volume, ∀ a, w a p = trialLocalGramLeg g θ θ' f p a := by
    filter_upwards [trialLocalHilbert_ae hg hG hθ hθ₁ hθ' hθ'₁ 0 hgi v hi] with p hp a
    rw [hp a, trialLocalGramLeg_eq, trialLocalizedWave, trialLocalizedWave]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with k hk
    rw [hk d]
  have hnorm (u : TrialColumnSpace) :
      (∫⁻ p, ∑ a, ‖u a p‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal (∑ a, ‖u a‖^2) := by
    rw [lintegral_finsetSum' _ (fun a _ => (Lp.memLp (u a)).aestronglyMeasurable.enorm.pow_const 2),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro a _
    rw [trialLp_norm_sq, ofReal_integral_eq_lintegral_ofReal]
    · exact lintegral_congr fun k => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · exact (memLp_two_iff_integrable_sq (Lp.memLp (u a)).aestronglyMeasurable.norm).mp
        (Lp.memLp (u a)).norm
    · exact Eventually.of_forall fun _ => sq_nonneg _
  have hw' : (∫⁻ p, ∑ a, ‖trialLocalGramLeg g θ θ' f p a‖ₑ ^ (2 : ℕ)) =
      ∫⁻ p, ∑ a, ‖w a p‖ₑ ^ (2 : ℕ) := by
    apply lintegral_congr_ae
    filter_upwards [hw] with p hp
    simp_rw [hp]
  have hv' : (∫⁻ k, ∑ d, ‖f k d‖ₑ ^ (2 : ℕ)) = ∫⁻ k, ∑ d, ‖v d k‖ₑ ^ (2 : ℕ) := by
    apply lintegral_congr_ae
    filter_upwards [hv] with k hk
    simp_rw [hk]
  rw [hw', hv', hnorm, hnorm]
  exact ENNReal.ofReal_le_ofReal (trialLocalHilbert_norm_sq hg hG hθ hθ₁ hθ' hθ'₁ 0 v)

end QG.Scalar.Scattering
