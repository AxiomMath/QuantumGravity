import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumnPairing
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel

/-! Fubini for the exact measured Wick exit, with both counting measures. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

set_option maxHeartbeats 1500000

namespace QG.Scalar.Scattering
open ScalarModel BoundedFibreKernel

open private memLp_fixedTotalRestShapeWave fixedTotalRestShapeWave
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestColumnShape
open private ae_shape_legs_ne_zero measurable_spinMultiplier spinMultiplier
  from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinAction

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem integral_split_spins {X Y I J : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {g : (X × I) × (Y × J) → ℂ}
    (hg : Integrable g ((μ.prod Measure.count).prod (ν.prod Measure.count))) :
    (∫ z, g z ∂((μ.prod Measure.count).prod (ν.prod Measure.count))) =
      ∑ i : I, ∑ j : J, ∫ z : X × Y, g ((z.1,i),(z.2,j)) ∂μ.prod ν ∧
    ∀ i : I, ∀ j : J, Integrable (fun z : X × Y => g ((z.1,i),(z.2,j))) (μ.prod ν) := by
  let α : Measure I := Measure.count
  let β : Measure J := Measure.count
  let e : (X × Y) × (I × J) ≃ᵐ (X × I) × (Y × J) :=
    { toEquiv :=
      { toFun := fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
        invFun := fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      measurable_toFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
      measurable_invFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd) }
  have h₁ := measurePreserving_prodAssoc μ ν (α.prod β)
  have h₂ := (MeasurePreserving.id μ).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν α β))
  have hSwap : MeasurePreserving (Prod.swap : Y × I → I × Y) (ν.prod α) (α.prod ν) :=
    Measure.measurePreserving_swap
  have h₃ := (MeasurePreserving.id μ).prod (hSwap.prod (MeasurePreserving.id β))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc α ν β)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ α (ν.prod β))
  have he : MeasurePreserving e ((μ.prod ν).prod (α.prod β)) ((μ.prod α).prod (ν.prod β)) :=
    h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr hg
  have hsecs (i : I) (j : J) : Integrable (fun z : X × Y => g ((z.1,i),(z.2,j))) (μ.prod ν) :=
    Measure.ae_count_iff.mp (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hi.prod_left_ae) i) j
  refine ⟨?_, hsecs⟩
  rw [← he.integral_comp e.measurableEmbedding g]
  change (∫ z, (g ∘ e) z ∂((μ.prod ν).prod (α.prod β))) = _
  rw [integral_prod_symm (g ∘ e) hi]
  rw [integral_prod _ Integrable.of_finite]
  change (∫ i : I, ∫ j : J, ∫ z : X × Y, g ((z.1,i),(z.2,j)) ∂μ.prod ν
    ∂(Measure.count : Measure J) ∂(Measure.count : Measure I)) = _
  simp only [integral_count]

private theorem mixed_exit_test_integrable (n : ℕ)
    (v : RestHilbert.E) (f : Lp ℂ 2 angularPhase)
    (K : AngularIndex × OrdinaryRestIndex n → ℂ)
    (hK : Measurable K) {C : ℝ} (hC : ∀ᵐ z ∂angularPhase.prod (ordinaryRestPhase n), ‖K z‖ ≤ C) :
    Integrable (fun z : AngularIndex × OrdinaryRestIndex n =>
      conj (fixedTotalOccupationWave (v n) z.2.1.val z.2.2) * K z * f z.1)
      (angularPhase.prod (ordinaryRestPhase n)) := by
  let g := fixedTotalRestShapeWave (v n)
  have hg : Integrable g (ordinaryRestPhase n) :=
    (memLp_fixedTotalRestShapeWave (v n)).integrable (by norm_num)
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ((hf.norm.mul_prod hg.norm).const_mul C).mono' ?_ ?_
  · exact ((Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_snd).mul
      hK.aestronglyMeasurable).mul hf.aestronglyMeasurable.comp_fst
  · filter_upwards [hC] with z hz
    change ‖conj (g z.2) * K z * f z.1‖ ≤ C * (‖f z.1‖ * ‖g z.2‖)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖g z.2‖ * C * ‖f z.1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

/-- The transported laboratory entry is bounded almost everywhere by its
bare coefficient times the Bose normalization. -/
theorem mixedMeasuredExit_boundedCoeff (P : futureCone) (n : ℕ)
    (j : Spins (2+n)) (E : AngularIndex × OrdinaryRestIndex n → ℂ)
    (he : Measurable E) {B : ℝ} (hB : ∀ z, ‖E z‖ ≤ B) :
    let F (z : AngularIndex × OrdinaryRestIndex n) :=
      (Real.sqrt 2 : ℂ) * spinMultiplier n P j z.2 * E z
    Measurable F ∧ ∃ D : ℝ, ∀ᵐ z ∂angularPhase.prod (ordinaryRestPhase n), ‖F z‖ ≤ D := by
  refine ⟨(measurable_const.mul ((measurable_spinMultiplier n P j).comp measurable_snd)).mul he,
    Real.sqrt 2 * B, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := angularPhase) (ν := ordinaryRestPhase n)).ae
    (ae_shape_legs_ne_zero n)] with z hz
  have hs : ‖spinMultiplier n P j z.2‖ ≤ 1 := by
    rw [spinMultiplier, Complex.norm_conj]
    exact norm_fixedTotalSpinCoeff_le_one P.property hz _ _
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hs) (hB z) (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Identification of a column pairing with the Wick integral before
assembling the finite sum of laboratory output spin slots. -/
theorem mixedMeasuredExit_columnPair (n : ℕ)
    (v : RestHilbert.E) (C : Lp RestHilbert.E 2 angularPhase) (f : Lp ℂ 2 angularPhase)
    (K : AngularIndex → OrdinaryRestIndex n → Spins (2+n) → ℂ)
    (hK : ∀ j, Measurable (fun z : AngularIndex × OrdinaryRestIndex n => K z.1 z.2 j))
    (hB : ∀ j, ∃ B : ℝ, ∀ᵐ z ∂angularPhase.prod (ordinaryRestPhase n), ‖K z.1 z.2 j‖ ≤ B)
    (hC : ∀ᵐ a ∂angularPhase, ⟪v, C a⟫_ℂ =
      ∫ z, conj (fixedTotalOccupationWave (v n) z.1.val z.2) * (∑ j, K a z j) ∂ordinaryRestPhase n)
    {g : AngularIndex → ℂ} (hf : ⇑f =ᵐ[angularPhase] g) :
    ⟪v, columnPair angularPhase C f⟫_ℂ =
      ∑ i : Hel, ∑ j : Spins (2+n),
        ∫ z : Angle × RestShapes n,
          (∑ r : Spins (2+n), conj (fixedTotalOccupationWave (v n) z.2.val r) *
            K (z.1,i) (z.2,r) j) * g (z.1,i) ∂phaseTwo.prod (restShapeVolume n) := by
  classical
  let ν := ordinaryRestPhase n
  let F (j : Spins (2+n)) (z : AngularIndex × OrdinaryRestIndex n) :=
    conj (fixedTotalOccupationWave (v n) z.2.1.val z.2.2) * K z.1 z.2 j * f z.1
  have hF (j : Spins (2+n)) : Integrable (F j) (angularPhase.prod ν) := by
    obtain ⟨B, h⟩ := hB j
    exact mixed_exit_test_integrable n v f _ (hK j) h
  have hSum : Integrable (fun z => ∑ j, F j z) (angularPhase.prod ν) :=
    integrable_finsetSum _ fun j _ => hF j
  have hpair : Integrable (fun a => f a • C a) angularPhase :=
    ((Lp.memLp f).norm.integrable_mul (Lp.memLp C).norm).mono'
    ((Lp.aestronglyMeasurable f).smul (Lp.aestronglyMeasurable C))
    (ae_of_all _ fun a => (norm_smul (f a) (C a)).le)
  have he (a : Hel) :
      ∀ᵐ w ∂phaseTwo, f (w,a) = g (w,a) :=
    Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := Measure.count) (ν := phaseTwo)).quasiMeasurePreserving.ae hf)) a
  calc
    _ = ∫ a, f a * ⟪v, C a⟫_ℂ ∂angularPhase := by
      change (innerSL ℂ v) (∫ a, f a • C a ∂angularPhase) = _
      rw [← (innerSL ℂ v).integral_comp_comm hpair]
      simp only [innerSL_apply_apply, inner_smul_right]
    _ = ∫ z, ∑ j, F j z ∂angularPhase.prod ν := by
      rw [integral_prod _ hSum]
      apply integral_congr_ae
      filter_upwards [hC] with a ha
      rw [ha, ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro q
      simp only [F, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j : Spins (2+n), ∑ i : Hel, ∑ r : Spins (2+n),
          ∫ z : Angle × RestShapes n, F j ((z.1,i),(z.2,r)) ∂phaseTwo.prod (restShapeVolume n) := by
      rw [integral_finsetSum _ (fun j _ => hF j)]
      exact Finset.sum_congr rfl (fun j _ => (integral_split_spins (hF j)).1)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_finsetSum _ (fun r _ => (integral_split_spins (hF j)).2 i r)]
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := restShapeVolume n)).ae (he i)]
        with z hz
      simp only [F, hz, Finset.sum_mul]

end QG.Scalar.Scattering
