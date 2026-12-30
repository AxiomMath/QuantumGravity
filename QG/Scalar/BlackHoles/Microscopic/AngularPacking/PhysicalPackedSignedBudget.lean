import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedShapeBudget
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

/-! One signed squared-norm budget for the actual packed optical coefficient. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw (Shape41)
open QG.Canonical.BH.IdleLaw (Opening polygonMeasure)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPackedSignedBudget

open PhysicalPackedCoefficientSynthesis (keyShape recoilKey recoilKey_memLp synthesis synthesis_memLp)
open PhysicalPackedRadialBudget (recoilKey_norm_sum_sq_le)
open private frameMomentum positiveMeasure tensor_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private norm_toLp_sq from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget
open private norm_sum_sq_of_orthogonal from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram
open private shapeMeasure from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedShapeBudget

private theorem scalarFourier_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : Bool) (u : Bool → E) :
    (∑ e : Bool, ‖∑ d : Bool, PartnerEntry.scalarFourier (a,e) d • u d‖ ^ 2) =
      ∑ d : Bool, ‖u d‖ ^ 2 := by
  let v := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hv : ‖v‖ ^ 2 = 1 / 2 := by
    simp [v, inv_pow, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hfalse : (∑ d : Bool, PartnerEntry.scalarFourier (a,false) d • u d) =
      v • (u false + u true) := by
    simp [PartnerEntry.scalarFourier, PartnerFrame.character, v, smul_add, add_comm]
  have htrue : (∑ d : Bool, PartnerEntry.scalarFourier (a,true) d • u d) =
      v • (u false - u true) := by
    simp [PartnerEntry.scalarFourier, PartnerFrame.character, v, neg_div, sub_eq_add_neg, add_comm]
  rw [Fintype.sum_bool, hfalse, htrue, Fintype.sum_bool, norm_smul, norm_smul, mul_pow, mul_pow,
    hv, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  ring

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} (P : Opening B s)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private theorem keyShape_eq_zero_of_sign_ne (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin P.packed.n) (ζ : ℝ) (y : Shape41) (h : P.polygonChart.signs y ≠ e) :
    keyShape P z e j ζ y = 0 := by
  cases z with
  | resident a n l =>
    simp only [keyShape, PolygonView.Shapes.liveWave]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro i _
    have hz : P.polygonShapes.live a e k i y = 0 := by
      by_contra! hn
      exact h (((P.polygonShapes.liveLaw a e k i).2.2.2.1 y
        (subset_tsupport _ hn)).2.1)
    rw [hz, mul_zero]
  | departed a date =>
    have hz : P.polygonShapes.spent a e date y = 0 := by
      by_contra! hn
      exact h (((P.polygonShapes.spentLaw a e date).2.2.2 y
        (subset_tsupport _ hn)).2.1)
    simp only [keyShape, hz, mul_zero]

/-- The recoil transform, packed shape budgets and scalar Fourier signs
combine without a multiplicity factor. -/
theorem synthesis_norm_sq_le (z : Slot)
    (R : PartnerFrame.Signs → Lp x.H.E 2 (P.frame.μ.prod (volume : Measure Four)))
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (hpos : ∀ j, ∀ᵐ η ∂volume, η ∉ Ioi (0 : ℝ) → P.packed.key j η = 0) :
    ‖(synthesis_memLp P z (fun e => Lp.memLp (R e)) hk).toLp (synthesis P z fun e => R e)‖ ^ 2 ≤
      ∑ e, ‖R e‖ ^ 2 := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let μ := frameMomentum P.frame.μ
  let ρ : (Mat3 × Space3) × (ℝ × Shape41) ≃ᵐ PhysicalPolygonRead.Base :=
    MeasurableEquiv.prodAssoc
  have hp : MeasurePreserving ρ (μ.prod shapeMeasure) (polygonMeasure P.frame.μ) :=
    measurePreserving_prodAssoc P.frame.μ (volume : Measure Space3) shapeMeasure
  let W (e : PartnerFrame.Signs) (j : Fin P.packed.n) :=
    recoilKey P (R e) j
  have hW (e : PartnerFrame.Signs) (j : Fin P.packed.n) : MemLp (W e j) 2 μ :=
    recoilKey_memLp P (Lp.memLp (R e)) j ((hk j).restrict _)
  let U (e : PartnerFrame.Signs) (j : Fin P.packed.n) (q : Mat3 × Space3) :=
    ∑ d : Bool, PartnerEntry.scalarFourier e d • W (e.1,d) j q
  have hU (e : PartnerFrame.Signs) (j : Fin P.packed.n) : MemLp (U e j) 2 μ :=
    memLp_finsetSum _ fun d _ => (hW (e.1,d) j).const_smul _
  let V (e : PartnerFrame.Signs) (q : (Mat3 × Space3) × (ℝ × Shape41)) :=
    ∑ j, keyShape P z e j q.2.1 q.2.2 • U e j q.1
  have hV (e : PartnerFrame.Signs) : MemLp (V e) 2 (μ.prod shapeMeasure) :=
    memLp_finsetSum _ fun j _ => tensor_memLp (hU e j)
      (PhysicalPackedCoefficientSynthesis.keyShape_memLp P z e j (hk j))
  have he (q : (Mat3 × Space3) × (ℝ × Shape41)) :
      synthesis P z (fun e => R e) (ρ q) = ∑ e, V e q := by
    unfold synthesis V U
    apply Finset.sum_congr rfl
    intro e _
    simp only [ρ, W, Finset.smul_sum, smul_comm (PartnerEntry.scalarFourier _ _)]
    exact Finset.sum_comm
  have horth (q : (Mat3 × Space3) × (ℝ × Shape41)) :
      ‖∑ e, V e q‖ ^ 2 = ∑ e, ‖V e q‖ ^ 2 := by
    have hzero (e : PartnerFrame.Signs) (hne : P.polygonChart.signs q.2.2 ≠ e) :
        V e q = 0 := Finset.sum_eq_zero fun j _ => by
      rw [keyShape_eq_zero_of_sign_ne P z e j _ _ hne, zero_smul]
    apply norm_sum_sq_of_orthogonal
    intro e d hne
    by_cases h : P.polygonChart.signs q.2.2 = e
    · rw [hzero d (h ▸ hne), inner_zero_right]
    · rw [hzero e h, inner_zero_left]
  have hPart (e : PartnerFrame.Signs) (q : Mat3 × Space3) :
      (∫ y, ‖V e (q,y)‖ ^ 2 ∂shapeMeasure) ≤ ∑ j, ‖U e j q‖ ^ 2 := by
    cases z with
    | resident a m k =>
        exact PhysicalPackedShapeBudget.live_norm_sq_le P a m k e
          (fun j => (hk j).restrict _) (fun j => U e j q)
    | departed a date =>
        exact (PhysicalPackedShapeBudget.spent_norm_sq P a date e hk hpos
          (fun j => U e j q)).le
  rw [norm_toLp_sq (synthesis_memLp P z (fun e => Lp.memLp (R e)) hk)]
  calc
    _ = ∫ q, ∑ e, ‖V e q‖ ^ 2 ∂μ.prod shapeMeasure := by
      rw [← hp.integral_comp' (fun q => ‖synthesis P z (fun e => R e) q‖ ^ 2)]
      exact integral_congr_ae <| Eventually.of_forall fun q => by
        change ‖synthesis P z (fun e => R e) (ρ q)‖ ^ 2 = ∑ e, ‖V e q‖ ^ 2
        rw [he, horth]
    _ = ∑ e, ∫ q, ∫ y, ‖V e (q,y)‖ ^ 2 ∂shapeMeasure ∂μ := by
      rw [integral_finsetSum _ (fun e _ => (hV e).integrable_norm_pow (by decide))]
      exact Finset.sum_congr rfl fun e _ => integral_prod _
        ((hV e).integrable_norm_pow (by decide))
    _ ≤ ∑ e, ∫ q, ∑ j, ‖U e j q‖ ^ 2 ∂μ := by
      apply Finset.sum_le_sum
      intro e _
      exact integral_mono_ae ((hV e).integrable_norm_pow (by decide)).integral_prod_left
        (integrable_finsetSum _ fun j _ => (hU e j).integrable_norm_pow (by decide))
        (Eventually.of_forall (hPart e))
    _ = ∑ e, ∑ j, ‖(hW e j).toLp (W e j)‖ ^ 2 := by
      rw [← integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun j _ =>
        (hU e j).integrable_norm_pow (by decide))]
      simp_rw [norm_toLp_sq]
      trans ∫ q, ∑ e, ∑ j, ‖W e j q‖ ^ 2 ∂μ
      · apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          change (∑ e, ∑ j, ‖U e j q‖ ^ 2) = ∑ e, ∑ j, ‖W e j q‖ ^ 2
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => scalarFourier_sum_sq a (fun d => W (a,d) j q)
      · rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun j _ =>
          (hW e j).integrable_norm_pow (by decide))]
        exact Finset.sum_congr rfl fun e _ => integral_finsetSum _
          (fun j _ => (hW e j).integrable_norm_pow (by decide))
    _ ≤ _ := Finset.sum_le_sum fun e _ =>
      recoilKey_norm_sum_sq_le P (R e) (fun j => (hk j).restrict _)

end QG.Scalar.Microscopic.PhysicalPackedSignedBudget
