import QG.Scalar.Fields.Peierls.PeierlsGaugePairing
import QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff

/-! Cutoff convergence in the critical spatial dualities for the canonical gauge pairing. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Fields
set_option maxHeartbeats 800000
open private spatial_const_cons from QG.Geometry.Constraints.CutoffApproximation
open private holder_three_halves_three from QG.Scalar.Geometry.Dirichlet.PerturbHolder

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry (HamiltonianFamily spatial_lpNorm_mul)
open QG.Scalar.Geometry
  (sobolevCutoff sobolevRadius sobolevRadius_pos sobolevCutoff_dilate
    sobolevRadius_tendsto eventually_in_sobolevBall)

theorem compactGauge_pairing_zero_of_linearizedConstraints
    {c : Constants} {z : ℝ → QG.Geometry.Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p)
    (hR : ∀ᶠ s in 𝓝 (0 : ℝ), RegularState c (z s) (p s))
    (hh : ∀ i j, ContDiff ℝ 3 (fun q : ℝ × Space3 => (z q.1).metric c (p q.1) q.2 i j))
    (hP : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × Space3 => (z q.1).momentum c (p q.1) q.2 i j))
    (hφ : ContDiff ℝ 3 (z 0).phi) (hπ : ContDiff ℝ 2 (z 0).pi)
    (hC : ∀ x, HasDerivAt (fun s => scalarResidual c (z s) (p s) x) 0 0)
    (hM : ∀ i x, HasDerivAt (fun s => momentumResidual c (z s) (p s) x i) 0 0)
    {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 3 m) (hY : ∀ i, ContDiff ℝ 2 (Y i)) (n : ℕ) :
    Integrable (fun x => pairing (compactGaugeDirection c (z 0) (p 0) m Y n x)
      (direction c z p x)) ∧
    fullCanonicalForm (compactGaugeDirection c (z 0) (p 0) m Y n) (direction c z p) = 0 :=
  fullCanonicalForm_compactGauge_of_linearizedConstraints F hR hh hP hφ hπ hC hM
    ((sobolevCutoff n).contDiff.mul hm) (sobolevCutoff n).hasCompactSupport.mul_right
    (fun i => (sobolevCutoff n).contDiff.mul (hY i))
    (fun _ => (sobolevCutoff n).hasCompactSupport.mul_right)

private theorem gaugeTail_lpNorm_tendsto {f : Function3} {p : ENNReal}
    (hf : MemLp f p volume) (h0 : p ≠ 0) (hTop : p ≠ ⊤) :
    Tendsto (fun n => lpNorm ((Metric.ball (0 : Space3) (sobolevRadius n))ᶜ.indicator f)
      p volume) atTop (𝓝 0) := by
  let s (n : ℕ) := (Metric.ball (0 : Space3) (sobolevRadius n))ᶜ
  let g : Function3 := fun x => ‖f x‖ ^ p.toReal
  have hp : 0 < p.toReal := ENNReal.toReal_pos h0 hTop
  have hg : Integrable g := hf.integrable_norm_rpow h0 hTop
  have he (n : ℕ) : (fun x => ‖(s n).indicator f x‖ ^ p.toReal) = (s n).indicator g := by
    funext x
    by_cases hx : x ∈ s n <;> simp [hx, g, Real.zero_rpow hp.ne']
  have hTail : Tendsto (fun n => ∫ x, (s n).indicator g x) atTop (𝓝 0) := by
    simp_rw [s, integral_indicator Metric.isOpen_ball.measurableSet.compl,
      setIntegral_compl Metric.isOpen_ball.measurableSet hg]
    simpa only [sub_self, Function.comp_def] using (tendsto_const_nhds (x := ∫ x, g x)).sub
      ((ball_integral_limit hg).comp sobolevRadius_tendsto)
  have hPow := (Real.continuousAt_rpow_const 0 p.toReal⁻¹ (Or.inr (by positivity))).tendsto.comp hTail
  have hn (n : ℕ) : lpNorm ((s n).indicator f) p volume =
      (∫ x, (s n).indicator g x) ^ p.toReal⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal h0 hTop
      (hf.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl), he n]
  simpa only [← hn, Function.comp_def, Real.zero_rpow (inv_ne_zero hp.ne')] using hPow

private theorem gaugeCutoffJet_support (b : List Axis) (n : ℕ) :
    HasCompactSupport (spatialDerivative (sobolevCutoff n) b) := by
  induction b with
  | nil => exact (sobolevCutoff n).hasCompactSupport
  | cons i b ih => exact ih.fderiv_apply ℝ (axis i)

private theorem gaugeCutoffJet_zero (b : List Axis) (hb : b ≠ []) {n : ℕ} {x : Space3}
    (hx : x ∈ Metric.ball 0 (sobolevRadius n)) :
    spatialDerivative (sobolevCutoff n) b x = 0 := by
  have he := (spatial_congr_nhds ((sobolevCutoff n).eventuallyEq_one_of_mem_ball hx) b).eq_of_nhds
  cases b with
  | nil => exact False.elim (hb rfl)
  | cons i b =>
    have hc : spatialDerivative (fun _ : Space3 => (1 : ℝ)) (i :: b) = 0 := by
      exact spatial_const_cons 1 i b
    change spatialDerivative (sobolevCutoff n) (i :: b) x = spatialDerivative (fun _ : Space3 => (1 : ℝ)) (i :: b) x at he
    simpa only [hc, Pi.zero_apply] using he

private theorem gaugeCutoffJet_continuous (b : List Axis) (n : ℕ) :
    Continuous (spatialDerivative (sobolevCutoff n) b) :=
  (spatial_smooth (fun _ => (sobolevCutoff n).contDiff) b 0).continuous

private theorem gaugeCutoffJet_lpNorm_eq (b : List Axis) (n : ℕ)
    {p : ENNReal} (h0 : p ≠ 0) (hTop : p ≠ ⊤) (hd : (b.length : ℝ) * p.toReal = 3) :
    lpNorm (spatialDerivative (sobolevCutoff n) b) p volume =
      lpNorm (spatialDerivative (sobolevCutoff 0) b) p volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal h0 hTop (gaugeCutoffJet_continuous b n).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal h0 hTop (gaugeCutoffJet_continuous b 0).aestronglyMeasurable]
  congr 1
  let R := sobolevRadius n
  let D := spatialDerivative (sobolevCutoff 0) b
  have hR : 0 < R := sobolevRadius_pos n
  have he : spatialDerivative (sobolevCutoff n) b =
      (fun x : Space3 => R⁻¹ ^ b.length * D (R⁻¹ • x)) := by
    rw [sobolevCutoff_dilate, spatial_dilate]
  rw [he]
  simp_rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _),
    Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hR.le) _) (norm_nonneg _),
    ← Real.rpow_natCast_mul (inv_nonneg.mpr hR.le), hd, Real.rpow_ofNat, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖D x‖ ^ p.toReal) hR.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hR.ne', one_pow, one_mul]

/-- A derivative of order j of the expanding cutoff tends to zero against
every L^q coefficient, for 1/p + 1/q = 1 and jp = 3. The convergence is in
L¹, and includes critical order two against an L³ coefficient. -/
theorem gaugeCutoffJet_mul_tendsto_L1
    (b : List Axis) (hb : b ≠ []) {p q : ENNReal} [ENNReal.HolderTriple p q 1]
    (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) (hq0 : q ≠ 0) (hqTop : q ≠ ⊤)
    (hd : (b.length : ℝ) * p.toReal = 3) {f : Function3} (hf : MemLp f q volume) :
    (∀ n, Integrable (fun x => spatialDerivative (sobolevCutoff n) b x * f x)) ∧
    Tendsto (fun n => lpNorm (spatialDerivative (sobolevCutoff n) b * f) 1 volume)
      atTop (𝓝 0) := by
  have hJ (n : ℕ) : MemLp (spatialDerivative (sobolevCutoff n) b) p volume :=
    (gaugeCutoffJet_continuous b n).memLp_of_hasCompactSupport (gaugeCutoffJet_support b n)
  refine ⟨fun n => memLp_one_iff_integrable.mp ((hJ n).mul hf), ?_⟩
  have hl := (gaugeTail_lpNorm_tendsto hf hq0 hqTop).const_mul
    (lpNorm (spatialDerivative (sobolevCutoff 0) b) p volume)
  simp only [mul_zero] at hl
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hl
  let s := (Metric.ball (0 : Space3) (sobolevRadius n))ᶜ
  have hE : spatialDerivative (sobolevCutoff n) b * f =
      spatialDerivative (sobolevCutoff n) b * s.indicator f := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space3) (sobolevRadius n)
    · simp [gaugeCutoffJet_zero b hb hx]
    · simp [s, hx]
  rw [hE, ← gaugeCutoffJet_lpNorm_eq b n hp0 hpTop hd]
  exact spatial_lpNorm_mul (hJ n) (hf.indicator Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet)

private theorem tendsto_integral_cutoffJet_mul (b : List Axis) (hb : b ≠ [])
    {p q : ENNReal} [ENNReal.HolderTriple p q 1]
    (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) (hq0 : q ≠ 0) (hqTop : q ≠ ⊤)
    (hd : (b.length : ℝ) * p.toReal = 3) {f : Function3} (hf : MemLp f q volume) :
    (∀ n, Integrable (fun x => spatialDerivative (sobolevCutoff n) b x * f x)) ∧
      Tendsto (fun n => ∫ x, spatialDerivative (sobolevCutoff n) b x * f x) atTop (𝓝 0) := by
  obtain ⟨hI, hL⟩ := gaugeCutoffJet_mul_tendsto_L1 b hb hp0 hpTop hq0 hqTop hd hf
  refine ⟨hI, squeeze_zero_norm (fun n => ?_) hL⟩
  change _ ≤ lpNorm (fun x => spatialDerivative (sobolevCutoff n) b x * f x) 1 volume
  rw [lpNorm_one_eq_integral_norm (hI n).aestronglyMeasurable]
  exact norm_integral_le_integral_norm _

/-- A first- and second-order cutoff error converges in the spatial pairing
when its coefficients are in the critical dual classes. -/
theorem gaugeCutoff_error_tendsto_of_dual
    {E : ℕ → Function3} {A : Axis → Function3} {B : Axis → Axis → Function3}
    (hA : ∀ i, MemLp (A i) (3/2) volume) (hB : ∀ i j, MemLp (B i j) 3 volume)
    (hE : ∀ n x, E n x = (∑ i, partialD (sobolevCutoff n) i x * A i x) +
      ∑ i, ∑ j, partialD (partialD (sobolevCutoff n) j) i x * B i j x) :
    Tendsto (fun n => ∫ x, E n x) atTop (𝓝 0) := by
  let _ : ENNReal.HolderTriple (3/2) 3 1 := holder_three_halves_three
  have hcap : (3/2 : ENNReal) ≠ ⊤ :=
    ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h₁ (i : Axis) := tendsto_integral_cutoffJet_mul [i] (by simp) (p := 3)
    (q := 3/2) (by norm_num) (by norm_num) (by norm_num) hcap (by norm_num)
    (hA i)
  have h₂ (i j : Axis) := tendsto_integral_cutoffJet_mul [i,j] (by simp) (p := 3/2)
    (q := 3) (by norm_num) hcap (by norm_num) (by norm_num) (by norm_num)
    (hB i j)
  have ht₁ := tendsto_finsetSum Finset.univ (fun i _ => (h₁ i).2)
  have ht₂ := tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => (h₂ i j).2))
  have he n : (∫ x, E n x) =
      (∑ i, ∫ x, spatialDerivative (sobolevCutoff n) [i] x * A i x) +
      ∑ i, ∑ j, ∫ x, spatialDerivative (sobolevCutoff n) [i,j] x * B i j x := by
    simp_rw [hE]
    change (∫ x, (∑ i, spatialDerivative (sobolevCutoff n) [i] x * A i x) +
      ∑ i, ∑ j, spatialDerivative (sobolevCutoff n) [i,j] x * B i j x) = _
    rw [integral_add (integrable_finsetSum _ fun i _ => (h₁ i).1 n)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h₂ i j).1 n),
      integral_finsetSum _ (fun i _ => (h₁ i).1 n),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (h₂ i j).1 n)]
    simp_rw [integral_finsetSum _ (fun j _ => (h₂ _ j).1 n)]
  simpa only [he, Finset.sum_const_zero, add_zero] using ht₁.add ht₂

/-- Orthogonality for the uncut generator from compact linearized constraints
and critical duality of the differentiated-cutoff coefficients. -/
theorem fullCanonicalForm_gauge_of_dual
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {m : Function3} {Y : Vector3} {U : Space3 → Direction}
    (hI : Integrable (fun x => pairing (generator c z p m Y x) (U x)))
    (hCut : ∀ n, Integrable (fun x => pairing (compactGaugeDirection c z p m Y n x) (U x)) ∧
      fullCanonicalForm (compactGaugeDirection c z p m Y n) U = 0)
    {A : Axis → Function3} {B : Axis → Axis → Function3}
    (hA : ∀ i, MemLp (A i) (3/2) volume) (hB : ∀ i j, MemLp (B i j) 3 volume)
    (hE : ∀ n x, pairing (compactGaugeDirection c z p m Y n x) (U x) -
      sobolevCutoff n x * pairing (generator c z p m Y x) (U x) =
      (∑ i, partialD (sobolevCutoff n) i x * A i x) +
        ∑ i, ∑ j, partialD (partialD (sobolevCutoff n) j) i x * B i j x) :
    fullCanonicalForm (generator c z p m Y) U = 0 :=
  fullCanonicalForm_gauge_of_cutoff_error hI hCut (gaugeCutoff_error_tendsto_of_dual hA hB hE)

end QG.Scalar.Fields
