import QG.Scalar.Scattering.LateTime.Groups.LateRadialPlane
import QG.Scalar.Scattering.Radial.RadialPVFixed
import QG.Scalar.Scattering.Radial.RadialProductFree
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private continuous_momentumAt_energy_twice from QG.Scalar.Scattering.Radial.RadialNonstationary
open private cis_add_radial from QG.Scalar.Scattering.Radial.RadialScalarWaves
open private norm_sq_radialL2 from QG.Scalar.Scattering.Radial.RadialFreeLimit
open private radialBochner_norm_sq from QG.Scalar.Scattering.Radial.RadialProductFree

theorem late_radial_fibre (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (t : ℝ) (v : Space3) {u : RadialScalarL2} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] f) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      freeRadialPhase ϑ v (-t) (radialFourierOperator ϑ w (freeRadialPhase ϑ v t u)) x =
      cis (t * (momentumAt ϑ v x).1) *
        ∫ r in (0 : ℝ)..1, (ϑ.value r / (Real.pi * r) : ℝ) •
          (freeRadialColumn ϑ v f t (x - w*r) - freeRadialColumn ϑ v f t (x + w*r)) := by
  let a := freeRadialPhase ϑ v t u
  have ha : (a : ℝ → ℂ) =ᵐ[volume] freeRadialColumn ϑ v f t := by
    filter_upwards [freeRadialPhase_ae ϑ v t u, hu] with y hy hfy
    simpa only [a, freeRadialColumn, hfy] using hy
  have hcolumn : ContDiff ℝ 1 (freeRadialColumn ϑ v f t) := by
    have hE : ContDiff ℝ 1 (fun y => (momentumAt ϑ v y).1) :=
      (continuous_momentumAt_energy_twice ϑ v).of_le (by norm_num)
    unfold freeRadialColumn cis
    exact (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hE).neg))).cexp.mul hf
  filter_upwards [radialFourierOperator_principal ϑ ⟨hw, hw₁⟩ a,
    freeRadialPhase_ae ϑ v (-t) (radialFourierOperator ϑ w a)] with x hx hphase
  have hfold := late_radial_fold ϑ hw hw₁ x hcolumn
  have hlimit := tendsto_nhds_unique hx (hfold.congr fun ε => by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ha] with y hy
    rw [hy])
  change freeRadialPhase ϑ v (-t) (radialFourierOperator ϑ w a) x = _
  rw [hphase]
  simp only [freeRadialColumn, neg_mul, neg_neg, hlimit]

theorem late_radial_product_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    (ϑ : Cutoff) {v : X → Space3} (hv : Measurable v) {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (t : ℝ) (u g : RadialProductL2 μ) {F : X → ℝ → ℝ}
    (hi : Integrable (fun p => ∫ x, F p x ^ 2) μ)
    (hb : ∀ᵐ p ∂μ, Integrable (fun x => F p x ^ 2) volume ∧
      ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ (radialSection u p : ℝ → ℂ) =ᵐ[volume] f ∧
        ∀ᵐ x ∂(volume : Measure ℝ),
          ‖(∫ r in (0 : ℝ)..1, (ϑ.value r / (Real.pi * r) : ℝ) •
            (freeRadialColumn ϑ (v p) f t (x - w*r) - freeRadialColumn ϑ (v p) f t (x + w*r))) -
            cis (-(t * (momentumAt ϑ (v p) x).1)) * radialSection g p x‖ ≤ F p x) :
    ‖productRadialConjugate ϑ hv (radialFourierOperator ϑ w) t u - g‖^2 ≤
      ∫ p, ∫ x, F p x ^ 2 ∂volume ∂μ := by
  let T := radialFourierOperator ϑ w
  let W := productRadialConjugate ϑ hv T t u
  let R := radialFubini μ (W - g)
  have hR : R = radialFubini μ W - radialFubini μ g := map_sub (radialFubini μ) W g
  have hpoint : ∀ᵐ p ∂μ, ‖R p‖ ^ 2 ≤ ∫ x, F p x ^ 2 := by
    rw [hR]
    filter_upwards [hb, Lp.coeFn_sub (radialFubini μ W) (radialFubini μ g),
      ae_radialFubini W, ae_radialFubini g, ae_productRadialConjugate_section ϑ hv T t u]
      with p hp hsub hW hg hsection
    obtain ⟨hF, f, hf, hu, hbound⟩ := hp
    let a := freeRadialPhase ϑ (v p) (-t) (T (freeRadialPhase ϑ (v p) t (radialSection u p)))
    rw [hsub, Pi.sub_apply]
    change ‖(radialFubini μ W) p - (radialFubini μ g) p‖ ^ 2 ≤ _
    rw [show (radialFubini μ W) p = _ from hW, show (radialFubini μ g) p = _ from hg]
    change ‖radialSection (productRadialConjugate ϑ hv T t u) p - radialSection g p‖ ^ 2 ≤ _
    rw [hsection]
    change ‖a - radialSection g p‖ ^ 2 ≤ _
    rw [norm_sq_radialL2]
    apply integral_mono_ae ((Lp.memLp (a - radialSection g p)).integrable_norm_pow (by norm_num)) hF
    filter_upwards [late_radial_fibre ϑ hw hw₁ t (v p) hf hu, hbound,
      Lp.coeFn_sub a (radialSection g p)] with x hfold hx herr
    let E := t * (momentumAt ϑ (v p) x).1
    let K := ∫ r in (0 : ℝ)..1, (ϑ.value r / (Real.pi * r) : ℝ) •
      (freeRadialColumn ϑ (v p) f t (x - w*r) - freeRadialColumn ϑ (v p) f t (x + w*r))
    have hphase : cis E * cis (-E) = 1 := by
      rw [cis_add_radial, add_neg_cancel]
      simp [cis]
    have heq : a x - radialSection g p x = cis E * (K - cis (-E) * radialSection g p x) := by
      change a x = cis E * K at hfold
      rw [hfold, mul_sub, ← mul_assoc, hphase, one_mul]
    rw [herr, Pi.sub_apply]
    change ‖a x - radialSection g p x‖ ^ 2 ≤ F p x ^ 2
    rw [heq, norm_mul, show ‖cis E‖ = 1 from Complex.norm_exp_I_mul_ofReal E, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hInt : Integrable (fun p => ‖R p‖ ^ 2) μ := (Lp.memLp R).integrable_norm_pow (by norm_num)
  have h := integral_mono_ae hInt hi hpoint
  rw [← radialBochner_norm_sq] at h
  simpa only [R, W, T, (radialFubini μ).norm_map] using h

end QG.Scalar.Scattering
