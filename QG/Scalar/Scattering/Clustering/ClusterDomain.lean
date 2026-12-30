import QG.Scalar.Scattering.Clustering.ClusterEntire
import QG.ScalarModel.Waves

/-! Exponential number domains and translation invariance of the count weights. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition QG.Spectral

open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c} (S : Sectors x.H)

private theorem clusterDomain_number_graph_count {f : ℝ → ℂ} (hf : Measurable f)
    {u w : x.H.E} (hw : Graph ((S.fock c.hbar).number.mult f) u w) (n : ℕ) :
    orderedCount S n w = f n • orderedCount S n u := by
  have hWave := (S.number_graph hf u w).mp hw
  apply S.ext
  intro m
  filter_upwards [orderedCount_wave S n m w, orderedCount_wave S n m u, hWave m,
    S.wave_smul m (f n) (orderedCount S n u)] with k hw' hu' hGraph hSmul
  change S.wave m (f n • orderedCount S n u) k = f n • S.wave m (orderedCount S n u) k at hSmul
  rw [hw', hSmul, hu']
  by_cases hm : m = n
  · subst m
    simpa only [ite_true] using hGraph
  · simp only [hm, ite_false, smul_zero]

/-- The number multiplier at `log (2*B)` controls the occupation components
at weight `B` by a geometric sequence. -/
theorem expDomain_count_geometric (hF : x.F = S.fock c.hbar) {u : x.H.E}
    (hu : ExpDomain x u) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, B^n * ‖orderedCount S n u‖ ≤ (1/2 : ℝ)^n * C := by
  let θ := Real.log (2*B)
  let f (t : ℝ) : ℂ := (Real.exp (θ*t) : ℝ)
  have hθ : 0 < θ := Real.log_pos (by linarith)
  have hf : Measurable f := by fun_prop
  have hu' : u ∈ ((S.fock c.hbar).number.mult f).domain := by
    rw [← hF]
    exact hu.2 θ hθ
  obtain ⟨w, hw⟩ := graphExists.mp hu'
  refine ⟨‖w‖, norm_nonneg _, fun n => ?_⟩
  have hContract : ‖orderedCount S n w‖ ≤ ‖w‖ :=
    (fromSpectral (ShellObservable.number.spectral S)).toEvents.contract
      (measurableSet_singleton _) w
  have hScale : ‖f (n : ℝ)‖ = (2*B)^n := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [mul_comm θ (n : ℝ), Real.exp_nat_mul, Real.exp_log (by linarith : 0 < 2*B)]
  rw [clusterDomain_number_graph_count S hf hw, norm_smul, hScale] at hContract
  calc
    _ = (1/2 : ℝ)^n * ((2*B)^n * ‖orderedCount S n u‖) := by
      rw [← mul_assoc, ← mul_pow]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hContract (by positivity)

/-- The exponential number-domain condition supplies every absolute count weight. -/
theorem countEntire_of_expDomain (hF : x.F = S.fock c.hbar) {u : x.H.E}
    (hu : ExpDomain x u) : CountEntire S u := by
  intro B hB
  obtain ⟨C, _, hC⟩ := expDomain_count_geometric S hF hu hB
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (zero_le_one.trans hB) n) (norm_nonneg _)) hC
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right C)

/-- Free translations commute with each exact number projection. -/
theorem orderedCount_freeTranslation (hF : x.F = S.fock c.hbar) (y : Four) (n : ℕ) (u : x.H.E) :
    orderedCount S n (freeTranslation x y u) = freeTranslation x y (orderedCount S n u) := by
  have hWave (m : ℕ) (v : x.H.E) :
      ∀ᵐ k ∂volume, S.wave m (freeTranslation x y v) k =
        character c.hbar y (freeTotal c.hbar k) • S.wave m v k := by
    unfold freeTranslation
    rw [hF]
    exact S.charge_bounded (charBB c.hbar y) m v
  apply S.ext
  intro m
  filter_upwards [orderedCount_wave S n m (freeTranslation x y u), hWave m u,
    hWave m (orderedCount S n u), orderedCount_wave S n m u] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  split <;> simp only [smul_zero]

/-- Free translation preserves the norm in each exact occupation. -/
theorem norm_orderedCount_freeTranslation (hF : x.F = S.fock c.hbar)
    (y : Four) (n : ℕ) (u : x.H.E) :
    ‖orderedCount S n (freeTranslation x y u)‖ = ‖orderedCount S n u‖ := by
  rw [orderedCount_freeTranslation S hF]
  exact (translations x.F.charge c.hbar y).norm_map _

theorem countEntire_freeTranslation_iff (hF : x.F = S.fock c.hbar) (y : Four) (u : x.H.E) :
    CountEntire S (freeTranslation x y u) ↔ CountEntire S u := by
  simp only [CountEntire, norm_orderedCount_freeTranslation S hF]

theorem countMass_freeTranslation (hF : x.F = S.fock c.hbar) (B : ℝ) (y : Four) (u : x.H.E) :
    countMass S B (freeTranslation x y u) = countMass S B u := by
  simp only [countMass, norm_orderedCount_freeTranslation S hF]

end QG.Scalar.Scattering
