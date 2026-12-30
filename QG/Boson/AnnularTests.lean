import QG.Boson.Annulus
import QG.Boson.Polarize
import QG.Boson.AnnularTests.Scalar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal
namespace QG.Boson
open ScalarModel TensorTests

private def momentumBox (n : ℕ) (R : ℝ) : Set (Shell n) :=
  {k | ∀ j, ‖k j‖ ≤ R}

private theorem momentumBox_eq_pi (n : ℕ) (R : ℝ) :
    momentumBox n R = Set.univ.pi (fun _ => Metric.closedBall 0 R) := by
  ext k
  simp [momentumBox, Metric.mem_closedBall, dist_zero_right]

private theorem measurable_momentumBox (n : ℕ) (R : ℝ) : MeasurableSet (momentumBox n R) := by
  rw [momentumBox_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_closedBall

private theorem volume_momentumBox_lt_top (n : ℕ) (R : ℝ) : volume (momentumBox n R) < ⊤ := by
  rw [momentumBox_eq_pi, volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top

private theorem product_pair_indicator {n : ℕ} {v : Sector n} {R : ℝ} {f : Fin n → Amp}
    (hf : ∀ j k, R < ‖k‖ → f j k = 0) :
    sectorInner (productSector f) ((momentumBox n R).indicator v) =
      sectorInner (productSector f) v := by
  classical
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  by_cases hk : k ∈ momentumBox n R
  · simp only [Set.indicator_of_mem hk]
  · change ¬ ∀ j, ‖k j‖ ≤ R at hk
    obtain ⟨j, hj⟩ := not_forall.mp hk
    have hzero (a : Spins n) : productSector f k a = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [hf j _ (lt_of_not_ge hj), Pi.zero_apply]
    simp [hzero]

private theorem bounded_label_products {h : ℝ} (hh : 0 < h) {n : ℕ} {v : Sector n}
    {R : ℝ} (hv : SymmetricSector ((momentumBox n R).indicator v))
    (hz : ∀ z : Label, commutingShift z = 0 →
      (∃ R' : ℝ, ∀ k, R' < ‖k‖ → amplitude h z k = 0) →
      sectorInner (productSector (fun _ : Fin n => amplitude h z)) v = 0)
    (z : Fin n → Label) (hs : ∀ j, commutingShift (z j) = 0)
    (hb : ∀ j k, R < ‖k‖ → amplitude h (z j) k = 0) :
    sectorInner (productSector (fun j => amplitude h (z j))) ((momentumBox n R).indicator v) = 0 := by
  classical
  apply sectorInner_products_eq_zero_of_subset_sums hv (fun j => amplitude_valid hh (z j))
  intro s
  have hsum : commutingShift (∑ j ∈ s, z j) = 0 ∧
      amplitude h (∑ j ∈ s, z j) = ∑ j ∈ s, amplitude h (z j) := by
    induction s using Finset.induction_on with
    | empty => simp [commutingShift_zero_label, amplitude_zero_label]
    | insert j s hj hi =>
      simp [Finset.sum_insert hj, commutingShift_add_label, amplitude_add_label, hs j, hi.1, hi.2]
  have hbound (k : Space3) (hk : R < ‖k‖) : amplitude h (∑ j ∈ s, z j) k = 0 := by
    rw [hsum.2, Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _ => hb j k hk)
  rw [← hsum.2, product_pair_indicator (fun _ => hbound)]
  exact hz _ hsum.1 ⟨R, hbound⟩

private theorem pair_projected_products {n : ℕ} {v : Sector n} (hv : SymmetricSector v)
    (a : Spins n) (b : Fin n → Space3 → ℂ)
    (f : Fin n → Bool → Amp) (hf : ∀ j t, Amplitude (f j t))
    (heq : ∀ j, (fun k => b j k • screenCoordinate (a j) k) =
      f j false + Complex.I • f j true)
    (htest : ∀ t : Fin n → Bool,
      sectorInner (productSector (fun j => f j (t j))) v = 0) :
    (∫ k : Shell n, (∏ j, conj (b j (k j))) * v k a) = 0 := by
  classical
  let F (t : Fin n → Bool) : Fin n → Amp :=
    fun j => (if t j then Complex.I else 1) • f j (t j)
  let p : Fin n → Amp := fun j k => b j k • screenCoordinate (a j) k
  have hfactor (t : Fin n → Bool) :
      sectorInner (productSector (F t)) v =
        conj (∏ j, if t j then Complex.I else 1) *
          sectorInner (productSector (fun j => f j (t j))) v := by
    simp only [sectorInner, productSector, F, Pi.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, map_mul, mul_assoc, ← Finset.mul_sum, integral_const_mul]
  have hprod (k : Shell n) (i : Spins n) :
      productSector p k i = ∑ t : Fin n → Bool, productSector (F t) k i := by
    unfold productSector
    have happ (j : Fin n) : p j (k j) (i j) = ∑ t : Bool, F (Function.const _ t) j (k j) (i j) := by
      rw [show p j = f j false + Complex.I • f j true from heq j]
      simp [F, add_comm]
    simp_rw [happ]
    rw [Fintype.prod_sum]
    rfl
  have hpair : sectorInner (productSector p) v = 0 := by
    calc
      _ = ∑ t : Fin n → Bool, sectorInner (productSector (F t)) v := by
        unfold sectorInner
        rw [← integral_finsetSum]
        · apply integral_congr_ae
          refine ae_of_all _ fun k => ?_
          simp_rw [hprod, map_sum, Finset.sum_mul]
          exact Finset.sum_comm
        · intro t _
          apply sector_integrable (product_mem fun j => amplitude_smul _ (hf j (t j))) hv.1
      _ = 0 := by simp [hfactor, htest]
  rw [← hpair]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 fun j : Fin n => Measure.ae_eval_ne (fun _ => volume) j (0 : Space3),
    hv.2.2] with k hk hscreen
  simp only [p, productSector, Pi.smul_apply, smul_eq_mul, map_prod, map_mul,
    Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_coordinate_products k a (v k) hk hscreen]

private theorem annular_coordinate_tests {h : ℝ} (hh : 0 < h) {n : ℕ} {v : Sector n}
    {R : ℝ} (hv : SymmetricSector ((momentumBox n R).indicator v))
    (hz : ∀ z : Label, commutingShift z = 0 →
      (∃ R' : ℝ, ∀ k, R' < ‖k‖ → amplitude h z k = 0) →
      sectorInner (productSector (fun _ : Fin n => amplitude h z)) v = 0)
    (a : Spins n) (b : Fin n → Space3 → ℂ) (hs : ∀ j, ContDiff ℝ ∞ (b j))
    (hc : ∀ j, HasCompactSupport (b j)) (h0 : ∀ j, 0 ∉ tsupport (b j))
    (hb : ∀ j, tsupport (b j) ⊆ Metric.closedBall 0 R) :
    (∫ k : Shell n, (∏ j, conj (b j (k j))) * (momentumBox n R).indicator v k a) = 0 := by
  choose z w hsz hsw heq hsupport using fun j =>
    annular_label_with_support hh (a j) (b j) (hs j) (hc j) (h0 j)
  let l (j : Fin n) (t : Bool) : Label := if t then w j else z j
  have hshift (j : Fin n) (t : Bool) : commutingShift (l j t) = 0 := by
    cases t <;> simp [l, hsz, hsw]
  have hbound (j : Fin n) (t : Bool) (k : Space3) (hk : R < ‖k‖) :
      amplitude h (l j t) k = 0 := by
    have hout (q : Space3) (hq : R < ‖q‖) : q ∉ tsupport (b j) := by
      intro hm
      have := hb j hm
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact (not_le_of_gt hq) this
    obtain ⟨hz', hw'⟩ := hsupport j k (hout k hk) (hout (-k) (by simpa only [norm_neg] using hk))
    cases t <;> simp [l, hz', hw']
  apply pair_projected_products hv a b (fun j t => amplitude h (l j t))
    (fun j t => amplitude_valid hh (l j t))
    (fun j => heq j)
  intro t
  exact bounded_label_products hh hv hz (fun j => l j (t j))
    (fun j => hshift j (t j)) (fun j => hbound j (t j))

private theorem annularCutoff (m : ℕ) :
    ∃ χ : Space3 → ℝ,
      χ.support = {k | ((m : ℝ) + 1)⁻¹ < ‖k‖ ∧ ‖k‖ < (m : ℝ) + 1} ∧
      ContDiff ℝ ∞ χ ∧ (∀ k, χ k ∈ Set.Icc 0 1) ∧
      tsupport χ ⊆ Metric.closedBall 0 ((m : ℝ) + 1) ∧ 0 ∉ tsupport χ := by
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by positivity
  have ho : IsOpen {k : Space3 | R⁻¹ < ‖k‖ ∧ ‖k‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨χ, hχ, hs, hrange⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  have hsub : tsupport χ ⊆ {k | R⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ R} := by
    change closure χ.support ⊆ _
    rw [hχ]
    exact closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  refine ⟨χ, hχ, hs, fun k => hrange ⟨k, rfl⟩, fun k hk => ?_, fun h0 => ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hsub hk).2
  · exact (not_le_of_gt (inv_pos.mpr hR)) (by simpa only [norm_zero] using (hsub h0).1)

private theorem scalar_ae_zero_on_box {n : ℕ} {R : ℝ} {g : Shell n → ℂ} (hg : MemLp g 2 volume)
    (hout : ∀ k, k ∉ momentumBox n R → g k = 0)
    (h : ∀ b : Fin n → Space3 → ℂ, (∀ j, HasCompactSupport (b j)) →
      (∀ j, ContDiff ℝ ∞ (b j)) →
      (∫ k : Shell n, (∏ j, conj (b j (k j))) * g k) = 0) :
    g =ᵐ[volume] 0 := by
  classical
  have hB := measurable_momentumBox n R
  have : IsFiniteMeasure ((volume : Measure (Shell n)).restrict (momentumBox n R)) :=
    ⟨by simpa using volume_momentumBox_lt_top n R⟩
  have hgi : Integrable g volume := by
    have heq : (momentumBox n R).indicator g = g := Set.indicator_eq_self.2 (fun k hk =>
      not_not.mp (fun hnot => hk (hout k hnot)))
    rw [← heq, integrable_indicator_iff hB]
    exact (hg.restrict _).integrable (by norm_num)
  apply ae_zero_of_rectangles hgi
  intro s hs
  let t (j : Fin n) := s j ∩ Metric.closedBall 0 R
  let b (j : Fin n) : Space3 → ℂ := (t j).indicator 1
  have hLp (j : Fin n) : MemLp (b j) 2 volume :=
    memLp_indicator_const _ ((hs j).inter measurableSet_closedBall).nullMeasurableSet _
      (Or.inr ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne)
  rw [← integral_indicator (MeasurableSet.univ_pi hs), ← scalar_tests_extend hg h hLp]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  have hp : (∏ j, conj (b j (k j))) = (Set.univ.pi t).indicator (1 : Shell n → ℂ) k := by
    rw [← map_prod]
    have ht := Set.indicator_pi_one_apply (M₀ := ℂ) Finset.univ t k
    rw [Finset.coe_univ] at ht
    rw [show (∏ j, b j (k j)) = _ from ht.symm]
    by_cases hk : k ∈ Set.univ.pi t <;> simp [hk]
  change (Set.univ.pi s).indicator g k = (∏ j, conj (b j (k j))) * g k
  rw [hp]
  by_cases hk : k ∈ momentumBox n R
  · have hm : k ∈ Set.univ.pi s ↔ k ∈ Set.univ.pi t := by
      simp only [Set.mem_univ_pi, t, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h j => ⟨h j, hk j⟩, fun h j => (h j).1⟩
    by_cases hs' : k ∈ Set.univ.pi s <;> simp [hs', ← hm]
  · simp [hout k hk]

private theorem cutoff_mul_coordinate_zero {h : ℝ} (hh : 0 < h) {n : ℕ}
    {v : Sector n} {R : ℝ} (hv : SymmetricSector ((momentumBox n R).indicator v))
    (hz : ∀ z : Label, commutingShift z = 0 →
      (∃ R' : ℝ, ∀ k, R' < ‖k‖ → amplitude h z k = 0) →
      sectorInner (productSector (fun _ : Fin n => amplitude h z)) v = 0)
    (a : Spins n) (χ : Space3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hrange : ∀ k, χ k ∈ Set.Icc 0 1)
    (hsub : tsupport χ ⊆ Metric.closedBall 0 R) (hzero : 0 ∉ tsupport χ) :
    (fun k : Shell n => (∏ j, (χ (k j) : ℂ)) * (momentumBox n R).indicator v k a) =ᵐ[volume] 0 := by
  let χc : Space3 → ℂ := fun k => (χ k : ℂ)
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hcs : tsupport χc = tsupport χ := by
    unfold tsupport
    congr 1
    ext k
    simp [χc]
  let g (k : Shell n) := (∏ j, χc (k j)) * (momentumBox n R).indicator v k a
  have hg : MemLp g 2 volume := by
    apply (hv.1 a).mono (f := g) ?_ ?_
    · apply AEStronglyMeasurable.mul _ (hv.1 a).aestronglyMeasurable
      apply Finset.aestronglyMeasurable_fun_prod
      intro j _
      exact (hχc.continuous.measurable.comp (measurable_pi_apply j)).aestronglyMeasurable
    · refine ae_of_all _ fun k => ?_
      rw [show g k = _ from rfl, norm_mul, norm_prod]
      have hnorm (j : Fin n) : ‖χc (k j)‖ ≤ 1 := by
        simpa only [χc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrange (k j)).1]
          using (hrange (k j)).2
      have hp : (∏ j, ‖χc (k j)‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => norm_nonneg (χc (k j))) (fun j _ => hnorm j)
      exact mul_le_of_le_one_left (norm_nonneg _) hp
  apply scalar_ae_zero_on_box (R := R) hg (fun k hk => by simp [g, hk])
  intro c hcc hcs'
  let b (j : Fin n) : Space3 → ℂ := χc * c j
  have hbs (j : Fin n) : tsupport (b j) ⊆ tsupport χ :=
    tsupport_mul_subset_left.trans (le_of_eq hcs)
  have htest := annular_coordinate_tests hh hv hz a b (fun j => hχc.mul (hcs' j))
    (fun j => (hcc j).mul_left) (fun j h0 => hzero (hbs j h0)) (fun j => (hbs j).trans hsub)
  rw [← htest]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [g, b, Pi.mul_apply, map_mul, χc, Complex.conj_ofReal, Finset.prod_mul_distrib]
  ring

/-- Bounded commuting label powers detect each spin coordinate of every local sector. -/
theorem sector_zero_of_annular {h : ℝ} (hh : 0 < h) {n : ℕ} {v : Sector n}
    (hv : ∀ R : ℝ, SymmetricSector ({k : Shell n | ∀ j, ‖k j‖ ≤ R}.indicator v))
    (hz : ∀ z : Label, commutingShift z = 0 →
      (∃ R : ℝ, ∀ k, R < ‖k‖ → amplitude h z k = 0) →
      sectorInner (productSector (fun _ : Fin n => amplitude h z)) v = 0) :
    v =ᵐ[volume] 0 := by
  classical
  choose χ hχ hχs hχrange hχsub hχzero using annularCutoff
  have htest (a : Spins n) (m : ℕ) :
      ∀ᵐ k : Shell n ∂volume,
        (∏ j, (χ m (k j) : ℂ)) * (momentumBox n ((m : ℝ) + 1)).indicator v k a = 0 :=
    cutoff_mul_coordinate_zero hh (hv _) hz a (χ m) (hχs m) (hχrange m) (hχsub m) (hχzero m)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (htest a),
    ae_all_iff.2 fun j : Fin n => Measure.ae_eval_ne (fun _ => volume) j (0 : Space3)] with k hk hk0
  funext a
  choose M hM using fun j : Fin n => exists_nat_ge (max ‖k j‖ ‖k j‖⁻¹)
  let m : ℕ := Finset.univ.sup M
  have hm (j : Fin n) : max ‖k j‖ ‖k j‖⁻¹ < (m : ℝ) + 1 := by
    have hj : M j ≤ m := Finset.le_sup (Finset.mem_univ j)
    have hj' : (M j : ℝ) ≤ m := by exact_mod_cast hj
    exact ((hM j).trans hj').trans_lt (lt_add_one _)
  have hann (j : Fin n) : k j ∈ (χ m).support := by
    rw [hχ m]
    refine ⟨?_, (le_max_left _ _).trans_lt (hm j)⟩
    have hj := (le_max_right _ _).trans_lt (hm j)
    calc
      ((m : ℝ) + 1)⁻¹ < (‖k j‖⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr (hk0 j))) hj
      _ = ‖k j‖ := inv_inv _
  have hbox : k ∈ momentumBox n ((m : ℝ) + 1) :=
    fun j => ((le_max_left _ _).trans_lt (hm j)).le
  have hp : (∏ j, (χ m (k j) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Complex.ofReal_ne_zero.mpr (hann j)
  have heq := hk a m
  rw [Set.indicator_of_mem hbox] at heq
  exact (mul_eq_zero.mp heq).resolve_left hp

end QG.Boson
