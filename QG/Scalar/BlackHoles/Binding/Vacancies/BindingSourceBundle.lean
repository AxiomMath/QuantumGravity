import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

/-! The Cartesian coefficient sum over all positive occupations is a single
Bochner L² space over physical total momentum. Its internal fibres retain
the occupation and spin labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.BindingSourceBundle

open BindingSourceCoefficients (Coefficients coefficientCut)
open BindingSourceFubini (Fibre SpinFibres cartesianFubini spinFubini spinFubini_apply
  indicatorL2 indicatorL2_ae)

private theorem norm_lp_sq {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
    (lp.norm_rpow_eq_tsum (by norm_num) f)

private theorem enorm_lp_sq {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) :
    ‖f‖ₑ ^ 2 = ∑' i, ‖f i‖ₑ ^ 2 := by
  have hs : Summable fun i => ‖f i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      ((lp.memℓp f).summable (by norm_num))
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
    (congrArg ENNReal.ofReal (norm_lp_sq f)).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs)

private theorem enorm_Lp_sq {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} (f : Lp E 2 μ) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have pow_two (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using (ENNReal.rpow_natCast a 2)
  rw [Lp.enorm_def, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat]
  simpa only [pow_two] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := ⇑f) (μ := μ) (by norm_num : (0 : ℝ) < 2)).symm

section Rearrange

variable {A I : Type*} [MeasurableSpace A] {μ : Measure A} {E : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

private def coordinate (i : I) : Lp (lp E 2) 2 μ →L[ℂ] Lp (E i) 2 μ :=
  (lp.evalCLM ℂ E 2 i).compLpL 2 μ

private theorem coordinate_ae (f : Lp (lp E 2) 2 μ) (i : I) :
    coordinate i f =ᵐ[μ] fun x => f x i :=
  (lp.evalCLM ℂ E 2 i).coeFn_compLpL f

variable [Countable I]

private theorem coordinate_sum (f : Lp (lp E 2) 2 μ) :
    (∑' i, ‖coordinate i f‖ₑ ^ 2) = ‖f‖ₑ ^ 2 := by
  have hm (i : I) : AEMeasurable (fun x => ‖(coordinate i f) x‖ₑ ^ (2 : ℕ)) μ :=
    (Lp.aestronglyMeasurable (coordinate i f)).enorm.pow_const _
  calc
    (∑' i, ‖coordinate i f‖ₑ ^ 2) =
        ∑' i, ∫⁻ x, ‖(coordinate i f) x‖ₑ ^ (2 : ℕ) ∂μ :=
      tsum_congr fun i => enorm_Lp_sq (coordinate i f)
    _ = ∫⁻ x, ∑' i, ‖(coordinate i f) x‖ₑ ^ (2 : ℕ) ∂μ := (lintegral_tsum hm).symm
    _ = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr (coordinate_ae f)] with x hx
      exact (tsum_congr fun i => by rw [hx i]).trans (enorm_lp_sq (f x)).symm
    _ = ‖f‖ₑ ^ 2 := (enorm_Lp_sq f).symm

private theorem hasSum_coordinate_sq (f : Lp (lp E 2) 2 μ) :
    HasSum (fun i => ‖coordinate i f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := coordinate_sum f
  have hfin : (∑' i, ‖coordinate i f‖ₑ ^ 2) ≠ ∞ := by rw [h]; simp
  have hs := ENNReal.hasSum_toReal (f := fun i => ‖coordinate i f‖ₑ ^ 2) hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => by simp), h] at hs
  simpa only [ENNReal.toReal_pow, toReal_enorm] using hs

private def evaluate : Lp (lp E 2) 2 μ →ₗᵢ[ℂ] lp (fun i => Lp (E i) 2 μ) 2 where
  toFun f := ⟨fun i => coordinate i f, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      (hasSum_coordinate_sq f).summable)⟩
  map_add' f g := lp.ext (funext fun i => (coordinate i).map_add f g)
  map_smul' a f := lp.ext (funext fun i => (coordinate i).map_smul a f)
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_lp_sq _).trans (hasSum_coordinate_sq f).tsum_eq)

private theorem evaluate_single (i : I) (g : Lp (E i) 2 μ) :
    evaluate ((lp.singleContinuousLinearMap ℂ E 2 i).compLpL 2 μ g) =
      lp.single 2 i g := by
  let J := lp.singleContinuousLinearMap ℂ E 2 i
  apply lp.ext
  funext j
  change coordinate j (J.compLpL 2 μ g) = lp.single (E := fun k => Lp (E k) 2 μ) 2 i g j
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self]
    apply Lp.ext
    filter_upwards [coordinate_ae (J.compLpL 2 μ g) i, J.coeFn_compLpL g] with x hx hJ
    rw [hx, hJ]
    exact lp.single_apply_self 2 i (g x)
  · rw [lp.single_apply_ne (E := fun k => Lp (E k) 2 μ) 2 i g h]
    apply Lp.ext
    filter_upwards [coordinate_ae (J.compLpL 2 μ g) j, J.coeFn_compLpL g,
      Lp.coeFn_zero (E := E j) (p := 2) (μ := μ)] with x hx hJ hz
    rw [hx, hJ, hz]
    exact lp.single_apply_ne 2 i (g x) h

private theorem evaluate_surjective [∀ i, CompleteSpace (E i)] :
    Function.Surjective (evaluate (E := E) (μ := μ)) := by
  let T := evaluate (E := E) (μ := μ)
  let R := T.toLinearMap.range
  intro g
  have hclosed : IsClosed (R : Set (lp (fun i => Lp (E i) 2 μ) 2)) :=
    T.isometry.antilipschitzWith.isClosed_range T.isometry.uniformContinuous
  have hsingle (i : I) : lp.single 2 i (g i) ∈ R :=
    ⟨(lp.singleContinuousLinearMap ℂ E 2 i).compLpL 2 μ (g i), evaluate_single i (g i)⟩
  exact hclosed.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top g)
    (Eventually.of_forall fun s => R.sum_mem fun i _ => hsingle i)

variable [∀ i, CompleteSpace (E i)]

private def assemble : lp (fun i => Lp (E i) 2 μ) 2 ≃ₗᵢ[ℂ] Lp (lp E 2) 2 μ :=
  (LinearIsometryEquiv.ofSurjective evaluate evaluate_surjective).symm

private theorem assemble_ae (g : lp (fun i => Lp (E i) 2 μ) 2) (i : I) :
    ∀ᵐ x ∂μ, assemble g x i = g i x := by
  have h : coordinate i (assemble g) = g i :=
    congrArg (fun f : lp (fun i => Lp (E i) 2 μ) 2 => f i) (assemble.symm_apply_apply g)
  rw [← h]
  exact (coordinate_ae (assemble g) i).symm

end Rearrange

private def lpCongr {I : Type*} {E G : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (T : ∀ i, E i ≃ₗᵢ[ℂ] G i) : lp E 2 ≃ₗᵢ[ℂ] lp G 2 where
  toFun f := ⟨fun i => T i (f i), (lp.memℓp f).mono' fun i => (T i).norm_map (f i) |>.le⟩
  invFun g := ⟨fun i => (T i).symm (g i), (lp.memℓp g).mono' fun i =>
    (T i).symm.norm_map (g i) |>.le⟩
  left_inv f := lp.ext (funext fun i => (T i).symm_apply_apply (f i))
  right_inv g := lp.ext (funext fun i => (T i).apply_symm_apply (g i))
  map_add' f g := lp.ext (funext fun i => (T i).map_add (f i) (g i))
  map_smul' a f := lp.ext (funext fun i => (T i).map_smul a (f i))
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_lp_sq, norm_lp_sq f]
    exact tsum_congr fun i => congrArg (· ^ (2 : ℕ)) ((T i).norm_map (f i))

/-- The tagged Cartesian source, with occupation `n + 1` in coordinate `n`. -/
abbrev Tagged : Type := lp (fun n => Coefficients n) 2

/-- The spin-indexed shell fibre at a fixed momentum and occupation. -/
abbrev OccupationFibre (n : ℕ) : Type := lp (fun _ : Spins (n + 1) => Fibre n) 2

/-- All internal shell-spin coefficients at one physical total momentum. -/
abbrev InternalFibre : Type := lp OccupationFibre 2

/-- The momentum representation uses Lebesgue measure on physical momentum. -/
abbrev MomentumBundle : Type := Lp InternalFibre 2 (volume : Measure Space3)

private def occupationBundle (n : ℕ) :
    Coefficients n ≃ₗᵢ[ℂ] Lp (OccupationFibre n) 2 (volume : Measure Space3) :=
  (spinFubini n).trans assemble

/-- The tagged Cartesian source isometrically fills the momentum bundle. -/
def bundle : Tagged ≃ₗᵢ[ℂ] MomentumBundle :=
  (lpCongr occupationBundle).trans assemble

/-- Each tagged coefficient agrees almost everywhere with its Cartesian
Fubini section. -/
theorem bundle_ae (f : Tagged) (n : ℕ) (σ : Spins (n + 1)) :
    ∀ᵐ p ∂(volume : Measure Space3), bundle f p n σ = cartesianFubini n (f n σ) p := by
  filter_upwards [assemble_ae (lpCongr occupationBundle f) n,
    assemble_ae (spinFubini n (f n)) σ] with p hn hσ
  change bundle f p n = occupationBundle n (f n) p at hn
  rw [hn]
  exact hσ.trans (congrArg (fun g : Lp (Fibre n) 2 (volume : Measure Space3) => g p)
    (spinFubini_apply n (f n) σ))

private theorem indicator_norm_le {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} {S : Set A} (hS : MeasurableSet S) (f : Lp E 2 μ) :
    ‖indicatorL2 hS f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [indicatorL2_ae hS f] with x hx
  rw [hx]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, norm_zero]
    exact norm_nonneg _

private theorem coefficientCut_norm_le {n : ℕ} {S : Set Space3}
    (hS : MeasurableSet S) (f : Coefficients n) : ‖coefficientCut hS f‖ ≤ ‖f‖ :=
  lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun σ => indicator_norm_le (measurable_fst hS) (f σ)

/-- The momentum cut applies the original Cartesian cut at every occupation. -/
def taggedCut {S : Set Space3} (hS : MeasurableSet S) (f : Tagged) : Tagged :=
  ⟨fun n => coefficientCut hS (f n), (lp.memℓp f).mono' fun n =>
    coefficientCut_norm_le hS (f n)⟩

theorem taggedCut_apply {S : Set Space3} (hS : MeasurableSet S) (f : Tagged) (n : ℕ) :
    taggedCut hS f n = coefficientCut hS (f n) := rfl

/-- The original Cartesian cut becomes the exact measurable indicator on the
entire Bochner L² momentum bundle. -/
theorem bundle_momentumCut {S : Set Space3} (hS : MeasurableSet S) (f : Tagged) :
    bundle (taggedCut hS f) = indicatorL2 hS (bundle f) := by
  have hcoordinate (n : ℕ) (σ : Spins (n + 1)) :
      ∀ᵐ p ∂(volume : Measure Space3),
        bundle (taggedCut hS f) p n σ = indicatorL2 hS (bundle f) p n σ := by
    filter_upwards [bundle_ae (taggedCut hS f) n σ, bundle_ae f n σ,
      indicatorL2_ae hS (bundle f),
      indicatorL2_ae hS (cartesianFubini n (f n σ))] with p hcut hbase hi hj
    have hc : cartesianFubini n (taggedCut hS f n σ) =
        indicatorL2 hS (cartesianFubini n (f n σ)) :=
      BindingSourceFubini.cartesianFubini_indicator n hS (f n σ)
    rw [hcut, hc, hj, hi]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem hp, hbase]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
      rfl
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hcoordinate n)] with p hp
  exact lp.ext (funext fun n => lp.ext (funext (hp n)))

end QG.Scalar.Binding.BindingSourceBundle
