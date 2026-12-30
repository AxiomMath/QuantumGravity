import QG.Boson.Symbol.PlaneJet

/-! Finite-dimensional expansion and momentum bound for the Fourier cubic. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace QG.Boson
open ScalarModel

private abbrev FibreTrilinear := ContinuousMultilinearMap ℂ (fun _ : Fin 3 => Fibre) ℂ

private def polarizedJet :
    ContinuousMultilinearMap ℂ (fun _ : Fin 3 => CubicJet) ℂ :=
  symmetrizedTrilinear cubicJetDifferential

private def tensorConstant : ℂ := Complex.I * (-Complex.I) ^ (3 : ℕ) / 36

private def tensorSymbol (k : Shell 3) : FibreTrilinear :=
  tensorConstant • polarizedJet.compContinuousLinearMap
    (fun j => normalizedLeg (momentumRadius k) (k j))

private def matterCoordinates (i l : Axis) : Spins 3 := ![tt i l, sc, sc]

private def coeffProduct (a : Spins 3) : FibreTrilinear :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (a j))

private theorem coeffProduct_apply (a : Spins 3) (v : Fin 3 → Fibre) :
    coeffProduct a v = ∏ j, v j (a j) := rfl

private def matterCoefficient (k : Shell 3) (i l : Axis) : ℂ :=
  ((k 1 i / momentumRadius k) * (k 2 l / momentumRadius k) : ℝ)

private def matterSymbol (k : Shell 3) : FibreTrilinear :=
  (1 / 2 : ℂ) • ∑ i, ∑ l, matterCoefficient k i l • coeffProduct (matterCoordinates i l)

private theorem matterSymbol_apply (k : Shell 3) (v : Fin 3 → Fibre) :
    matterSymbol k v = (1 / 2 : ℂ) * ∑ i, ∑ l,
      (matterCoefficient k i l * (v 0 (tt i l) * v 1 sc * v 2 sc)) := by
  simp only [matterSymbol, smul_apply, smul_eq_mul,
    _root_.sum_apply, coeffProduct_apply, Fin.prod_univ_three]
  rfl

private def radiusProduct (k : Shell 3) : ℝ := ∏ j, ‖k j‖

private def symbolPrefactor (c : Constants) : ℂ :=
  c.kappa * ((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ)

private def shellSymbol (c : Constants) (k : Shell 3) : FibreTrilinear :=
  (symbolPrefactor c * ((momentumRadius k / radiusProduct k : ℝ) : ℂ)) •
    (tensorSymbol k + matterSymbol k)

private theorem weight_product (k : Shell 3) :
    (∏ j, legWeight (k j)) = (-Complex.I) ^ (3 : ℕ) / (radiusProduct k : ℂ) := by
  simp only [legWeight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, radiusProduct, Complex.ofReal_prod]

private theorem tensorAverage (k : Shell 3) (v : Amp) (hk : ∀ j, k j ≠ 0) :
    ((∑ s ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (-1 : ℂ) ^ (3 - s.card) *
        tensorCubic (weightedWaves s (fun j => legWeight (k j)) v k)
          (weightedWaves s (fun _ => 1) v k)) / 6) =
      (momentumRadius k : ℂ) ^ 2 * (∏ j, legWeight (k j)) *
        polarizedJet (fun j => normalizedLeg (momentumRadius k) (k j) (v (k j))) / 36 := by
  let r := (momentumRadius k : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (momentumRadius_pos hk).ne'
  let Z (j : Fin 3) := legWeight (k j) • normalizedLeg (momentumRadius k) (k j) (v (k j))
  let P := (Finset.univ : Finset (Fin 3)).powerset
  have hC (s : Finset (Fin 3)) :
      tensorCubic (weightedWaves s (fun j => legWeight (k j)) v k)
        (weightedWaves s (fun _ => 1) v k) =
      r ^ 2 * cubicJetDifferential (fun _ => ∑ j ∈ s, Z j) / 6 := by
    rw [tensorCubic_jet hr (weightedWaves_analytic _ _ _ _) (fun d i l =>
      weightedWaves_cd_analytic _ _ _ _ 0 d i l), normalizedCubicJet_waves s v hk]
  simp_rw [hC]
  calc
    _ = (r ^ 2 / 36) * ∑ s ∈ P,
          (-1 : ℂ) ^ (3 - s.card) * cubicJetDifferential (fun _ => ∑ j ∈ s, Z j) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ = r ^ 2 / 36 * polarizedJet Z := by
      exact congrArg (fun x : ℂ => r ^ 2 / 36 * x) (cube_alternating cubicJetDifferential Z)
    _ = _ := by
      rw [show Z = (fun j => legWeight (k j) • normalizedLeg (momentumRadius k) (k j) (v (k j))) from rfl,
        polarizedJet.map_smul_univ, smul_eq_mul]
      ring

private theorem matterTerm (k : Shell 3) (v : Amp) (hk : ∀ j, k j ≠ 0) :
    ((∑ i, ∑ l, v (k 0) (tt i l) * (k 1 i * k 2 l : ℝ)) *
      v (k 1) sc * v (k 2) sc / (2 * (radiusProduct k : ℂ))) =
      ((momentumRadius k : ℂ) ^ 2 / (radiusProduct k : ℂ)) * matterSymbol k (fun j => v (k j)) := by
  rw [matterSymbol_apply, ← mul_assoc ((momentumRadius k : ℂ) ^ 2 / (radiusProduct k : ℂ))]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  simp only [matterCoefficient, Complex.ofReal_mul, Complex.ofReal_div]
  have hr : (momentumRadius k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (momentumRadius_pos hk).ne'
  have hp : (radiusProduct k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hk j))
  field_simp [hr, hp]

private theorem cubicKernel_eq_symbol (c : Constants) (k : Shell 3) (v : Amp)
    (hk : ∀ j, k j ≠ 0) : cubicKernel c v k = shellSymbol c k (fun j => v (k j)) := by
  let r := momentumRadius k
  let P := radiusProduct k
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (momentumRadius_pos hk).ne'
  have hQ (s : Finset (Fin 3)) :
      (∑ j ∈ s, (-Complex.I / ‖k j‖) • waveTensor v (k j)) =
      weightedWaves s (fun j => legWeight (k j)) v k := rfl
  have hA (s : Finset (Fin 3)) :
      (∑ j ∈ s, waveTensor v (k j)) = weightedWaves s (fun _ => 1) v k := by
    simp [weightedWaves]
  simp only [cubicKernel, hQ, hA, tensorAverage k v hk, weight_product,
    shellSymbol, tensorSymbol, smul_apply,
    _root_.add_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    smul_eq_mul, Complex.ofReal_div, tensorConstant]
  change symbolPrefactor c * (Complex.I *
      (((r : ℂ) ^ 2 * ((-Complex.I) ^ (3 : ℕ) / (P : ℂ))) *
        polarizedJet (fun j => normalizedLeg r (k j) (v (k j))) / 36) +
      ((∑ i, ∑ l, v (k 0) (tt i l) * (k 1 i * k 2 l : ℝ)) *
        v (k 1) sc * v (k 2) sc / (2 * (P : ℂ)))) / (r : ℂ) = _
  rw [matterTerm k v hk]
  change symbolPrefactor c * (Complex.I *
      (((r : ℂ) ^ 2 * ((-Complex.I) ^ (3 : ℕ) / (P : ℂ))) *
        polarizedJet (fun j => normalizedLeg r (k j) (v (k j))) / 36) +
      (r : ℂ) ^ 2 / (P : ℂ) * matterSymbol k (fun j => v (k j))) / (r : ℂ) =
    symbolPrefactor c * ((r : ℂ) / (P : ℂ)) *
      (tensorConstant * polarizedJet (fun j => normalizedLeg r (k j) (v (k j))) +
        matterSymbol k (fun j => v (k j)))
  unfold tensorConstant
  have hp : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hk j))
  field_simp [hr, hp]

private def symbolCoefficient (c : Constants) (k : Shell 3) (a : Spins 3) : ℂ :=
  shellSymbol c k (fun j => symbolUnit (a j))

private theorem measurable_radiusProduct : Measurable radiusProduct :=
  Finset.measurable_fun_prod _ fun j _ =>
    continuous_norm.measurable.comp (measurable_pi_apply j)

private theorem measurable_matterCoefficient (i l : Axis) :
    Measurable (fun k : Shell 3 => matterCoefficient k i l) :=
  ((((measurable_spatial_component i).comp (measurable_pi_apply (1 : Fin 3))).div
    measurable_momentumRadius).mul
    (((measurable_spatial_component l).comp (measurable_pi_apply (2 : Fin 3))).div
      measurable_momentumRadius)).complex_ofReal

private theorem measurable_tensorSymbol_apply (v : Fin 3 → Fibre) :
    Measurable (fun k : Shell 3 => tensorSymbol k v) := by
  simp only [tensorSymbol, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let _ : SecondCountableTopology MetricMatrix :=
    inferInstanceAs (SecondCountableTopology (Axis → Axis → ℂ))
  let _ : OpensMeasurableSpace (Fin 3 → CubicJet) :=
    @Pi.opensMeasurableSpace (Fin 3) (fun _ => CubicJet) _ _ _ _ (fun _ => inferInstance)
  exact measurable_const.mul (polarizedJet.cont.measurable.comp
    (Measurable.of_eval fun j => measurable_normalizedLeg j (v j)))

private theorem measurable_matterSymbol_apply (v : Fin 3 → Fibre) :
    Measurable (fun k : Shell 3 => matterSymbol k v) := by
  simp_rw [matterSymbol_apply]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun l _ => (measurable_matterCoefficient i l).mul measurable_const)

private theorem measurable_symbolCoefficient (c : Constants) (a : Spins 3) :
    Measurable (fun k => symbolCoefficient c k a) := by
  simp only [symbolCoefficient, shellSymbol, smul_apply,
    _root_.add_apply, smul_eq_mul]
  exact (measurable_const.mul (measurable_momentumRadius.div measurable_radiusProduct).complex_ofReal).mul
    ((measurable_tensorSymbol_apply _).add (measurable_matterSymbol_apply _))

private theorem norm_tensorSymbol_le {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ z, ‖polarizedJet z‖ ≤
    D * ∏ j, ‖z j‖) {k : Shell 3} (hr : 0 < momentumRadius k)
    (a : Spins 3) : ‖tensorSymbol k (fun j => symbolUnit (a j))‖ ≤ ‖tensorConstant‖ * D := by
  simp only [tensorSymbol, smul_apply, norm_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let z := fun j => normalizedLeg (momentumRadius k) (k j) (symbolUnit (a j))
  have hz (j : Fin 3) : ‖z j‖ ≤ 1 :=
    (norm_normalizedLeg_le hr j _).trans (symbolUnit_norm_le _)
  have hprod : (∏ j, ‖z j‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg (z j)) (fun j _ => hz j)
  exact (hD z).trans (mul_le_of_le_one_right hD₀ hprod)

private theorem norm_matterCoefficient_le {k : Shell 3} (hr : 0 < momentumRadius k) (i l : Axis) :
    ‖matterCoefficient k i l‖ ≤ 1 := by
  simp only [matterCoefficient, Complex.ofReal_mul, norm_mul, Complex.norm_real]
  have h (j : Fin 3) (d : Axis) : ‖k j d / momentumRadius k‖ ≤ 1 := by
    rw [norm_div, Real.norm_of_nonneg hr.le]
    exact (div_le_one hr).mpr ((PiLp.norm_apply_le (k j) d).trans (norm_le_momentumRadius k j))
  exact (mul_le_of_le_one_left (norm_nonneg _) (h 1 i)).trans (h 2 l)

private theorem norm_matterSymbol_le {k : Shell 3} (hr : 0 < momentumRadius k)
    (a : Spins 3) : ‖matterSymbol k (fun j => symbolUnit (a j))‖ ≤ 9 := by
  have hv (j : Fin 3) (b : Component) : ‖symbolUnit (a j) b‖ ≤ 1 :=
    (norm_le_pi_norm _ b).trans (symbolUnit_norm_le _)
  have ht (i l : Axis) :
      ‖matterCoefficient k i l *
        (symbolUnit (a 0) (tt i l) * symbolUnit (a 1) sc * symbolUnit (a 2) sc)‖ ≤ 1 := by
    simp only [norm_mul]
    calc
      _ ≤ ‖symbolUnit (a 0) (tt i l)‖ * ‖symbolUnit (a 1) sc‖ * ‖symbolUnit (a 2) sc‖ :=
        mul_le_of_le_one_left (by positivity) (norm_matterCoefficient_le hr i l)
      _ ≤ ‖symbolUnit (a 2) sc‖ := mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hv 0 _)).trans (hv 1 _))
      _ ≤ 1 := hv 2 _
  have hj (i : Axis) :
      ‖∑ l, matterCoefficient k i l *
        (symbolUnit (a 0) (tt i l) * symbolUnit (a 1) sc * symbolUnit (a 2) sc)‖ ≤ 3 := by
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum fun l _ => ht i l).trans_eq (by simp)
  have hsum :
      ‖∑ i, ∑ l, matterCoefficient k i l *
        (symbolUnit (a 0) (tt i l) * symbolUnit (a 1) sc * symbolUnit (a 2) sc)‖ ≤ 9 := by
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum fun i _ => hj i).trans_eq (by norm_num)
  rw [matterSymbol_apply, norm_mul]
  have hcoef : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
  exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans hsum

/-- The actual plane-wave cubic has measurable component coefficients.
Away from the coordinate zeros, the normalized derivatives of each leg are
bounded uniformly, leaving one total momentum radius over the product of
the individual radii. -/
theorem cubic_symbol (c : Constants) :
    ∃ (T : Shell 3 → Spins 3 → ℂ) (C : ℝ), 0 < C ∧
      (∀ a, Measurable (fun k => T k a)) ∧
      ∀ k, (∀ j, k j ≠ 0) →
        (∀ v : Amp, cubicKernel c v k = ∑ a, T k a * ∏ j, v (k j) (a j)) ∧
          ∀ a, ‖T k a‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖ := by
  obtain ⟨D, hD₀, hD⟩ := polarizedJet.bound
  let B := ‖tensorConstant‖ * D + 9
  let C := (‖symbolPrefactor c‖ + 1) * B
  have hB : 0 < B := by
    dsimp only [B]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (norm_nonneg _) hD₀.le) (by norm_num)
  refine ⟨symbolCoefficient c, C, mul_pos (by positivity) hB, measurable_symbolCoefficient c,
    fun k hk => ⟨fun v => ?_, fun a => ?_⟩⟩
  · rw [cubicKernel_eq_symbol c k v hk]
    exact symbol_basis_expansion (shellSymbol c k) (fun j => v (k j))
  · have hr := momentumRadius_pos hk
    have hp : 0 ≤ radiusProduct k := Finset.prod_nonneg fun j _ => norm_nonneg (k j)
    have hratio : 0 ≤ momentumRadius k / radiusProduct k := div_nonneg hr.le hp
    have hb : ‖tensorSymbol k (fun j => symbolUnit (a j)) +
        matterSymbol k (fun j => symbolUnit (a j))‖ ≤ B :=
      (norm_add_le _ _).trans (add_le_add (norm_tensorSymbol_le hD₀.le hD hr a) (norm_matterSymbol_le hr a))
    simp only [symbolCoefficient, shellSymbol, smul_apply,
      _root_.add_apply, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hratio]
    change ‖symbolPrefactor c‖ * (momentumRadius k / radiusProduct k) *
      ‖tensorSymbol k (fun j => symbolUnit (a j)) +
        matterSymbol k (fun j => symbolUnit (a j))‖ ≤ C * momentumRadius k / radiusProduct k
    rw [mul_div_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hratio
    exact mul_le_mul (by linarith) hb (norm_nonneg _) (by positivity)

end QG.Boson
