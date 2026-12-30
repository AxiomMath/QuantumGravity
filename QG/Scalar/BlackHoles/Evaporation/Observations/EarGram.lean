import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Exact Gram form of the full finite list of outgoing hearing waves. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

local instance earGramSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private theorem modeIndex_eq_iff (i j : ModeIndex) : i = j ↔
    i.type = j.type ∧ i.degree = j.degree ∧ i.component.val = j.component.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · cases i with | mk s l ai hs =>
    cases j with | mk t k aj ht =>
    rintro ⟨rfl, rfl, h⟩
    cases Fin.ext h
    rfl

/-- Scalar, odd and polar rows form one orthonormal list in the actual
solid-angle measure. Distinct spin types and magnetic numbers are included. -/
theorem angularFiber_inner (H : Harmonics) (i j : ModeIndex) :
    (∫ n : Angle, ∑ a, angularFiber H i n.val a * angularFiber H j n.val a ∂solid) =
      if i = j then 1 else 0 := by
  rw [modeIndex_eq_iff]
  by_cases hi : i.type = .scalar <;> by_cases hj : j.type = .scalar
  · simpa [angularFiber, hi, hj, Fintype.sum_sum_type, Harmonics.atMode] using
      H.orthogonal i.degree j.degree i.component j.component
  · have h : i.type ≠ j.type := fun h => hj (h.symm.trans hi)
    rw [ite_eq_right (fun h' => h h'.1)]
    simp [angularFiber, hi, hj, Fintype.sum_sum_type]
  · have h : i.type ≠ j.type := fun h => hi (h.trans hj)
    rw [ite_eq_right (fun h' => h h'.1)]
    simp [angularFiber, hi, hj, Fintype.sum_sum_type]
  · have hEq := QG.Scalar.Barriers.tensorHarmonic_orthogonal H i j hi hj
    simp only [angularFiber, hi, hj, ite_false, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h : i.type = j.type ∧ i.degree = j.degree ∧ i.component.val = j.component.val
    · rw [ite_eq_left h] at hEq ⊢
      exact hEq
    · rw [ite_eq_right h] at hEq ⊢
      exact hEq

private theorem mode_polar (H : Harmonics) (i : ModeIndex) (f : Wave)
    (n : Angle) (r : Ioi (0 : ℝ)) (a : Component) :
    mode H i f (r.val • n.val) a = f r.val * angularFiber H i n.val a / r.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hr : ‖r.val • n.val‖ = r.val := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg r.property.le]
  rw [mode, hr, inv_smul_smul₀ r.property.ne']

private theorem radial_measure_cancel (f : ℝ → ℂ) :
    (∫ r : Ioi (0 : ℝ), f r.val / (r.val : ℂ)^2 ∂Measure.volumeIoiPow 2) =
      ∫ r in Ioi (0 : ℝ), f r := by
  have hmeas : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal (r.val ^ 2)) :=
    (measurable_subtype_coe.pow_const _).real_toNNReal
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hmeas, integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => Real.toNNReal (r ^ 2) • (f r / (r : ℂ)^2))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hrpos : 0 < r := hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), Complex.real_smul, Complex.ofReal_pow]
  field_simp [hr0]

/-- The radial Gram normalization follows from the three-dimensional
Lebesgue measure. It uses the literal inverse-radius factor in `mode`. -/
theorem mode_pair (H : Harmonics) (i j : ModeIndex) (f g : Wave) :
    pairAmp (mode H i f) (mode H j g) = if i = j then waveGram f g else 0 := by
  let C : Set Space3 := {0}ᶜ
  let T := homeomorphUnitSphereProd Space3
  let A (n : Angle) := ∑ k, angularFiber H i n.val k * angularFiber H j n.val k
  let F (r : ℝ) := conj (f r) * g r
  let D (k : Space3) := ∑ a, conj (mode H i f k a) * mode H j g k a
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2
    rw [finrank_euclideanSpace_fin]
  have hT : MeasurePreserving T ((volume : Measure Space3).comap ((↑) : C → Space3))
      (solid.prod (Measure.volumeIoiPow 2)) := by
    rw [← hdim]
    exact (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hPolar : (fun (p : Angle × Ioi (0 : ℝ)) => D (p.2.val • p.1.val)) =
      fun p => (A p.1 : ℂ) * (F p.2.val / (p.2.val : ℂ)^2) := by
    funext p
    simp only [D, A, F, mode_polar, map_div₀, map_mul, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  change (∫ k, D k) = _
  calc
    _ = ∫ k : C, D k.val ∂(volume.comap ((↑) : C → Space3)) := by
      rw [integral_subtype_comap hC D, restrict_compl_singleton]
    _ = ∫ p : Angle × Ioi (0 : ℝ), D (p.2.val • p.1.val) ∂(solid.prod (Measure.volumeIoiPow 2)) := by
      rw [← hT.integral_comp (Homeomorph.measurableEmbedding _) _]
      refine integral_congr_ae (.of_forall fun p => ?_)
      have h := homeomorphUnitSphereProd_symm_apply_coe Space3 (T p)
      rw [T.symm_apply_apply] at h
      exact congrArg D h
    _ = (∫ n : Angle, (A n : ℂ) ∂solid) * waveGram f g := by
      rw [hPolar, integral_prod_mul (fun n : Angle => (A n : ℂ))
        (fun r : Ioi (0 : ℝ) => F r.val / (r.val : ℂ)^2), radial_measure_cancel]
      rfl
    _ = _ := by
      rw [integral_complex_ofReal, angularFiber_inner H i j]
      split <;> simp_all

/-- The complete Gram entry of the sounded list retains the relative
launch phase even when two rows use the same angular mode. -/
theorem sounded_pair {c : Constants} {n : ℕ} (d : Ear n) (H : Harmonics) {R : ℝ}
    (hR : 0 < R) (i j : Fin n) :
    pairAmp (sounded d c H R i) (sounded d c H R j) =
      if d.line i = d.line j then
        ∫ k in Ioi (0 : ℝ), cis (k * (d.dist i - d.dist j) / R) * conj (d.form i k) * d.form j k
      else 0 := by
  rw [sounded, sounded, QG.Boson.dilate_pair
    (show 0 < length c R from mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))), mode_pair]
  split_ifs <;> try rfl
  unfold waveGram
  apply integral_congr_ae (.of_forall fun k => ?_)
  have hcis (a : ℝ) : conj (cis a) = cis (-a) := by
    simp [cis, ← Complex.exp_conj]
  have hphase : cis (-(-d.dist i*k/R)) * cis (-d.dist j*k/R) =
      cis (k * (d.dist i - d.dist j) / R) := by
    rw [show k * (d.dist i - d.dist j) / R = -(-d.dist i*k/R) + (-d.dist j*k/R) by ring]
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [map_mul, hcis, ← hphase]
  ring

end QG.Scalar.Evaporation
