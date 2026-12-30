import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighFillingGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingCentreCut
import QG.Scalar.Fields.Returns.Laws.SectorCharge
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The total-momentum law of the original band product. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Spectral
open QG.Recognition hiding cut
open scoped InnerProductSpace MeasureTheory

namespace QG.Scalar.Microscopic.PhysicalFillingMomentumLaw

set_option maxHeartbeats 1000000

open BandFockProduct (InRegion join join_inner)
open PhysicalFillingCentreCut (cut symbol symbol_bb unitMask unitMask_smooth norm_unitMask_le)
open QG.Scalar.Binding.PressureFillingFinalWindow (bodySpatial)
open QG.Scalar.Binding.PressureFillingNeutralSpectral (momentumFrequency)
open private momentum_units from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private restore_inRegion restore_join from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighFillingGram
open private actualSectors charges_bounded_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open QG.Scalar.Binding.PressureFillingFinalWindow (bodySpatial_shell)
open private restoreMultiplier_borel from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

variable {c : Constants} {x : Realized c}

private theorem bodySpatial_eq (c : Constants) (q : Four) :
    bodySpatial c q = c.mass⁻¹ • q.2 := by
  rw [bodySpatial, momentumFrequency, smul_smul, mul_div_cancel₀ _ (by positivity),
    momentum_units]

private theorem bodySpatial_measurable (c : Constants) : Measurable (bodySpatial c) := by
  rw [show bodySpatial c = fun q : Four => c.mass⁻¹ • q.2 from funext (bodySpatial_eq c)]
  fun_prop

def momentumLaw (v : x.H.E) : Measure Space3 := (x.F.charge.law v).map (bodySpatial c)

instance (v : x.H.E) : IsFiniteMeasure (momentumLaw v) := by
  let := x.F.charge.finite v
  exact Measure.isFiniteMeasure_map _ _

private theorem planar_character (t : Space3) (q : Four) :
    Complex.exp ((⟪bodySpatial c q, t⟫_ℝ : ℝ) * Complex.I) =
      forward 1 0 (q.1 / c.mass) * cis (-⟪-t, q.2⟫_ℝ / c.mass) := by
  rw [bodySpatial_eq, real_inner_smul_left, forward,
    zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    inner_neg_left, neg_neg, real_inner_comm t q.2, cis, div_eq_mul_inv]
  rw [mul_comm c.mass⁻¹, mul_comm Complex.I]

theorem charFun_momentumLaw (v : x.H.E) (t : Space3) :
    charFun (momentumLaw v) t = ⟪v, restore x 0 (-t) v⟫_ℂ := by
  let := x.F.charge.finite v
  rw [charFun_apply, momentumLaw, integral_map (bodySpatial_measurable c).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun y : Space3 =>
      Complex.exp ((⟪y, t⟫_ℝ : ℝ) * Complex.I)) _), restore,
    boundedDiag _ (restoreMultiplier_borel (c := c) 0 (-t))]
  apply integral_congr_ae
  exact ae_of_all _ (planar_character (c := c) t)

/-- On the actual Fock product, the measured total momentum is the sum
of the two independent factor momenta. This retains the normalized Bose
product and requires no ordered-to-symmetric shell multiplicity factor. -/
theorem join_momentumLaw {V : Set Space3} (hV : MeasurableSet V) {f T : x.H.E}
    (hf : InRegion x Vᶜ f) (hT : InRegion x V T) :
    momentumLaw (join hV hf hT) = momentumLaw f ∗ momentumLaw T := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_momentumLaw, charFun_momentumLaw, charFun_momentumLaw,
    restore_join hV hf hT (-t), join_inner]

def maskWeight (σ : ℝ) (y : Space3) : ℝ := ‖unitMask (σ⁻¹ • y)‖ ^ 2

theorem maskWeight_continuous (σ : ℝ) : Continuous (maskWeight σ) := by
  unfold maskWeight
  have hs : Continuous (fun y : Space3 => σ⁻¹ • y) :=
    (continuous_id : Continuous (id : Space3 → Space3)).const_smul (σ⁻¹)
  exact (unitMask_smooth.continuous.comp hs).norm.pow 2

theorem maskWeight_le_one (σ : ℝ) (y : Space3) : ‖maskWeight σ y‖ ≤ 1 := by
  rw [maskWeight, Real.norm_of_nonneg (sq_nonneg _), ← one_pow 2]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_unitMask_le _) 2

/-- The charge cut is measured on the same law as physical restoration. -/
theorem cut_norm_sq (σ : ℝ) (v : x.H.E) :
    ‖cut x σ v‖ ^ 2 = ∫ y, maskWeight σ y ∂momentumLaw v := by
  let s := symbol c σ
  have hb : IsBoundedBorel s := symbol_bb c σ
  have h := (boundedPair x.F.charge hb hb v v).trans
    (boundedDiag x.F.charge (bbMul (bbStar hb) hb) v)
  have hPoint : star s * s = fun q => (↑(maskWeight σ (bodySpatial c q)) : ℂ) := by
    funext q
    change star (s q) * s q = (↑(‖s q‖ ^ 2) : ℂ)
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [hPoint, integral_complex_ofReal] at h
  rw [momentumLaw, integral_map (bodySpatial_measurable c).aemeasurable
    (maskWeight_continuous σ).measurable.aestronglyMeasurable]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (cut x σ v)).trans
    (by
      change (⟪x.F.charge.bounded s v, x.F.charge.bounded s v⟫_ℂ).re = _
      exact (congrArg Complex.re h).trans (Complex.ofReal_re _))

/-- Exact spatial-cut norm of the original band product. -/
theorem cut_join_norm_sq {V : Set Space3} (hV : MeasurableSet V) {f T : x.H.E}
    (hf : InRegion x Vᶜ f) (hT : InRegion x V T) (σ : ℝ) :
    ‖cut x σ (join hV hf hT)‖ ^ 2 =
      ∫ y, ∫ z, maskWeight σ (y + z) ∂momentumLaw T ∂momentumLaw f := by
  rw [cut_norm_sq, join_momentumLaw hV hf hT]
  exact integral_conv ((integrable_const (1 : ℝ)).mono
    (maskWeight_continuous σ).aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [norm_one] using maskWeight_le_one σ y))

/-- A bounded test of physical momentum on a single occupation shell.
The law, coefficients and momentum are those of the original field. -/
theorem single_shell_integral {v : x.H.E} {n : ℕ} {u : Sector n}
    (hu : x.F.wave n v =ᵐ[volume] u)
    (hzero : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0)
    {g : Space3 → ℂ} (hg : IsBoundedBorel g) :
    (∫ y, g y ∂momentumLaw v) =
      ∫ k : Shell n, g (Body.momentum c k) * (↑(∑ i, ‖u k i‖ ^ 2) : ℂ) := by
  have h := bodySpatial_measurable c
  have hb : IsBoundedBorel (g ∘ bodySpatial c) := by
    obtain ⟨hm, C, hC⟩ := hg
    exact ⟨hm.comp h, C, fun q => hC (bodySpatial c q)⟩
  have ht := QG.Scalar.Fields.single_sector_charge_integral (actualSectors x)
    (hbar := c.hbar) (show (actualSectors x).wave n v =ᵐ[volume] u from hu)
    (show ∀ m, m ≠ n → (actualSectors x).wave m v =ᵐ[volume] 0 from hzero) hb.1
  calc
    _ = ∫ q, (g ∘ bodySpatial c) q ∂x.F.charge.law v :=
      integral_map h.aemeasurable hg.1.aestronglyMeasurable
    _ = ⟪v, x.F.charge.bounded (g ∘ bodySpatial c) v⟫_ℂ := (boundedDiag _ hb v).symm
    _ = _ := by
      rw [charges_bounded_eq x hb, boundedDiag _ hb, ht]
      simp only [Function.comp_apply, bodySpatial_shell]

theorem momentumLaw_real_univ (v : x.H.E) : (momentumLaw v).real univ = ‖v‖ ^ 2 := by
  rw [momentumLaw, measureReal_def,
    Measure.map_apply (bodySpatial_measurable c) MeasurableSet.univ, preimage_univ]
  exact lawMass x.F.charge v

/-- A whole-shell momentum bound places the full spectral law on the
same ball, uniformly in the spin and occupation sector. -/
theorem momentumLaw_support {v : x.H.E} {σ : ℝ}
    (h : QG.Canonical.BodyPlacement.Supported x v (fun _ k _ => ‖Body.momentum c k‖ ≤ σ)) :
    ∀ᵐ y ∂momentumLaw v, ‖y‖ ≤ σ := by
  apply ae_iff.mpr
  have hm : MeasurableSet {y : Space3 | ¬ ‖y‖ ≤ σ} := by
    apply MeasurableSet.compl
    exact measurableSet_le (continuous_norm : Continuous (norm : Space3 → ℝ)).measurable
      measurable_const
  rw [momentumLaw, Measure.map_apply (bodySpatial_measurable c) hm]
  let A := (bodySpatial c) ⁻¹' {y : Space3 | ¬ ‖y‖ ≤ σ}
  have hA : MeasurableSet A := (bodySpatial_measurable c) hm
  apply (lawZero x.F.charge hA v).mpr
  apply (actualSectors x).ext
  intro n
  filter_upwards [x.F.particles A hA n v, h n, QG.Scalar.Fields.wave_zero (actualSectors x) n] with k hk hread hzero
  rw [hzero]
  change x.F.wave n (x.F.charge.P A v) k = 0
  by_cases hmem : freeTotal c.hbar k ∈ A
  · have hn : ¬ ‖Body.momentum c k‖ ≤ σ := by
      simpa only [A, mem_preimage, mem_ofPred_eq, bodySpatial_shell] using hmem
    have hvanish : x.F.wave n v k = 0 := by
      funext i
      exact not_not.mp fun hne => hn (hread i hne)
    simpa only [hmem, ite_eq_left, hvanish] using hk
  · simpa only [hmem, ite_false] using hk

end QG.Scalar.Microscopic.PhysicalFillingMomentumLaw
