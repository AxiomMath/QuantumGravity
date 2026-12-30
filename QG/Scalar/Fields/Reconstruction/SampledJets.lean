import QG.Scalar.Fields.Reconstruction.Sampling
import QG.Canonical.Evolution
import Mathlib.Topology.TietzeExtension

/-! Compact-uniform quadrature for the classical sampled-reading kernels. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

private theorem quadrature_tendsto_on_ball {ρ : ℝ} {A : ∀ n, Sampling n}
    (hA : Quadrature ρ A) {f : Function4} (hf : ContinuousOn f (Metric.closedBall (0 : Four) ρ)) :
    Tendsto (fun n => ∑ j, (A n).weight j * f ((A n).offset j)) atTop
      (𝓝 (∫ z in Metric.closedBall (0 : Four) ρ, f z)) := by
  let B := Metric.closedBall (0 : Four) ρ
  let F : C(B, ℝ) := ⟨fun z => f z, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := F.exists_restrict_eq Metric.isClosed_closedBall
  have heq : EqOn (fun z => g z) f B := fun z hz => congrArg (fun G : C(B, ℝ) => G ⟨z, hz⟩) hg
  have hsum (n : ℕ) : (∑ j, (A n).weight j * g ((A n).offset j)) =
      ∑ j, (A n).weight j * f ((A n).offset j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((A n).weight j * ·)
      (heq (by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hA.1 n j))
  simpa only [hsum, setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet heq] using
    hA.2 (fun z => g z) g.continuous

theorem quadrature_weight_sum_tendsto {ρ : ℝ} {A : ∀ n, Sampling n} (hA : Quadrature ρ A) :
    Tendsto (fun n => ∑ j, (A n).weight j) atTop (𝓝 (volume.real (Metric.closedBall (0 : Four) ρ))) := by
  simpa only [mul_one, setIntegral_const, smul_eq_mul] using hA.2 (fun _ => (1 : ℝ)) continuous_const

/-- Positive quadrature converges uniformly for kernels continuous on a compact parameter set
    times the sampling ball. -/
theorem quadrature_uniform_on {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {ρ : ℝ} {A : ∀ n, Sampling n} (hA : Quadrature ρ A)
    (F : P × Four → ℝ) (hF : ContinuousOn F (K ×ˢ Metric.closedBall (0 : Four) ρ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖(∑ j, (A n).weight j * F (p, (A n).offset j)) -
        ∫ z in Metric.closedBall (0 : Four) ρ, F (p, z)‖ < ε := by
  let B := Metric.closedBall (0 : Four) ρ
  let V : ℝ := volume.real B
  let η := ε / (4 * (V + 1))
  let S (n : ℕ) (p : P) := ∑ j, (A n).weight j * F (p, (A n).offset j)
  let I (p : P) := ∫ z in B, F (p, z)
  have hV : 0 ≤ V := measureReal_nonneg
  have hVpos : 0 < V + 1 := by positivity
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hVpos)
  have hηV : η * (V + 1) = ε / 4 := by
    dsimp [η]
    field_simp [hVpos.ne']
  have hB : IsCompact B := isCompact_closedBall _ _
  have hnode (n : ℕ) (j : Fin (A n).count) : (A n).offset j ∈ B := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hA.1 n j
  have hsection {p : P} (hp : p ∈ K) : ContinuousOn (fun z => F (p, z)) B :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hp, hz⟩)
  have hm : Tendsto (fun n => ∑ j, (A n).weight j) atTop (𝓝 V) := quadrature_weight_sum_tendsto hA
  have hmass : ∀ᶠ n in atTop, (∑ j, (A n).weight j) < V + 1 :=
    hm.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hB).uniformContinuousOn_of_continuous hF) η hη
  obtain ⟨T, hTK, hT, hcover⟩ := hK.finite_cover_balls hδ
  have hcentres : ∀ᶠ n in atTop, ∀ q ∈ T, ‖S n q - I q‖ < ε / 4 := by
    apply hT.eventually_all.mpr
    intro q hq
    have htend := quadrature_tendsto_on_ball hA (hsection (hTK hq))
    simpa only [dist_eq_norm, S, I, B] using
      Metric.tendsto_nhds.mp htend (ε / 4) (by positivity)
  change ∀ᶠ n in atTop, ∀ p ∈ K, ‖S n p - I p‖ < ε
  filter_upwards [hmass, hcentres] with n hmassn hcentren
  intro p hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hp)
  obtain ⟨hqT, hpq⟩ := mem_iUnion.mp hq
  have hclose (z : Four) (hz : z ∈ B) : ‖F (p, z) - F (q, z)‖ ≤ η := by
    have hd : dist (p, z) (q, z) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using (Metric.mem_ball.mp hpq)
    simpa only [dist_eq_norm] using (hmod (p, z) ⟨hp, hz⟩ (q, z) ⟨hTK hqT, hz⟩ hd).le
  have hS : ‖S n p - S n q‖ ≤ ε / 4 := by
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖(A n).weight j * F (p, (A n).offset j) -
          (A n).weight j * F (q, (A n).offset j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (A n).weight j * η := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg ((A n).positive j).le]
        exact mul_le_mul_of_nonneg_left (hclose _ (hnode n j)) ((A n).positive j).le
      _ = (∑ j, (A n).weight j) * η := (Finset.sum_mul ..).symm
      _ ≤ (V + 1) * η := mul_le_mul_of_nonneg_right hmassn.le hη.le
      _ = ε / 4 := by rw [mul_comm, hηV]
  have hI : ‖I p - I q‖ ≤ ε / 4 := by
    dsimp only [I]
    rw [← integral_sub ((hsection hp).integrableOn_compact hB)
      ((hsection (hTK hqT)).integrableOn_compact hB)]
    calc
      _ ≤ η * V := norm_setIntegral_le_of_norm_le_const hB.measure_lt_top hclose
      _ ≤ η * (V + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε / 4 := hηV
  calc
    _ ≤ ‖S n p - S n q‖ + ‖S n q - I p‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ ‖S n p - S n q‖ + (‖S n q - I q‖ + ‖I p - I q‖) := by
      gcongr
      rw [norm_sub_rev (I p)]
      exact norm_sub_le_norm_sub_add_norm_sub ..
    _ < ε := by linarith [hcentren q hqT]

/-- A uniform error at the quadrature nodes vanishes in the same joint sampling limit. -/
theorem quadrature_sampled_uniform_on {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {ρ : ℝ} {A : ∀ n, Sampling n} (hA : Quadrature ρ A)
    (F : P × Four → ℝ) (hF : ContinuousOn F (K ×ˢ Metric.closedBall (0 : Four) ρ))
    (G : ∀ n, P → Fin (A n).count → ℝ)
    (hG : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ p ∈ K, ∀ j,
      ‖G n p j - F (p, (A n).offset j)‖ ≤ η)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖(∑ j, (A n).weight j * G n p j) - ∫ z in Metric.closedBall (0 : Four) ρ, F (p, z)‖ < ε := by
  let V := volume.real (Metric.closedBall (0 : Four) ρ)
  let η := ε / (2 * (V + 1))
  have hV : 0 ≤ V := measureReal_nonneg
  have hVpos : 0 < V + 1 := by positivity
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hVpos)
  have hm : ∀ᶠ n in atTop, (∑ j, (A n).weight j) < V + 1 :=
    (quadrature_weight_sum_tendsto hA).eventually_lt_const (by linarith)
  filter_upwards [hm, hG η hη, quadrature_uniform_on hK hA F hF (ε := ε / 2) (by positivity)]
    with n hmn hGn hquadrature
  intro p hp
  have hd : ‖(∑ j, (A n).weight j * G n p j) -
      (∑ j, (A n).weight j * F (p, (A n).offset j))‖ ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖(A n).weight j * G n p j - (A n).weight j * F (p, (A n).offset j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (A n).weight j * η := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg ((A n).positive j).le]
        exact mul_le_mul_of_nonneg_left (hGn p hp j) ((A n).positive j).le
      _ = (∑ j, (A n).weight j) * η := (Finset.sum_mul ..).symm
      _ ≤ (V + 1) * η := mul_le_mul_of_nonneg_right hmn.le hη.le
      _ = ε / 2 := by dsimp [η]; field_simp [hVpos.ne']
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans_lt (by linarith [hquadrature p hp])

theorem jet4_smooth_of_smooth {φ : Function4} (hφ : ∀ n : ℕ, ContDiff ℝ n φ)
    (indices : List Index) : ∀ n : ℕ, ContDiff ℝ n (jet4 φ indices) := by
  induction indices with
  | nil => exact hφ
  | cons i indices ih =>
    intro n
    change ContDiff ℝ n (d4 (jet4 φ indices) i)
    exact ((ih (n + 1)).fderiv_right (by simp)).clm_apply contDiff_const

private theorem d4_translated_sum {ι : Type*} [Fintype ι] {φ : Function4}
    (hφ : Differentiable ℝ φ) (w : ι → ℝ) (q : ι → Four) (i : Index) (p : Four) :
    d4 (fun z => ∑ j, w j * φ (z - q j)) i p = ∑ j, w j * d4 φ i (p - q j) := by
  have h (j : ι) : DifferentiableAt ℝ (fun z => φ (z - q j)) p :=
    (differentiableAt_comp_sub (q j)).mpr (hφ (p - q j))
  rw [d4, fderiv_fun_sum (fun j _ => (h j).const_mul (w j)), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_const_mul (h j), fderiv_comp_sub, smul_apply]
  rfl

/-- Every finite sampled jet differentiates the translated mollifier at each node. -/
theorem jet4_translated_sum {ι : Type*} [Fintype ι] {φ : Function4}
    (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (w : ι → ℝ) (q : ι → Four)
    (indices : List Index) (p : Four) :
    jet4 (fun z => ∑ j, w j * φ (z - q j)) indices p =
      ∑ j, w j * jet4 φ indices (p - q j) := by
  induction indices generalizing p with
  | nil => rfl
  | cons i indices ih =>
    change d4 (jet4 (fun z => ∑ j, w j * φ (z - q j)) indices) i p =
      ∑ j, w j * d4 (jet4 φ indices) i (p - q j)
    rw [funext ih]
    exact d4_translated_sum ((jet4_smooth_of_smooth hφ indices 1).differentiable one_ne_zero) w q i p

private theorem sub_center (p z : Four) : p - (p + z) = -z := by abel

/-- The canonical finite metric read uses the prescribed values and the differentiated kernel. -/
theorem finiteRead_metric_jet_eq {c : Constants} {x : Realized c} {n : ℕ}
    (e : QG.Canonical.Background x) (b : ℕ → Amp) {φ : Function4}
    (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (p : Four) (a : Sampling n) (u : SampleSpace a)
    (i k : Index) (indices : List Index) (ho : indices.length ≤ 2) :
    QG.Canonical.finiteRead e b φ p a u (.metric i k indices ho) = ∑ j,
      let y := combination b (u j)
      a.weight j * jet4 φ indices (-a.offset j) * liftMetric c y (e.lift y) (p + a.offset j).2 i k := by
  let Y (j : Fin a.count) : Tensor :=
    let y := combination b (u j)
    liftMetric c y (e.lift y) (p + a.offset j).2
  change jet4 (fun z => (∑ j, (a.weight j * φ (z - (p + a.offset j))) • Y j) i k) indices p = _
  have hsum : (fun z => (∑ j, (a.weight j * φ (z - (p + a.offset j))) • Y j) i k) =
      fun z => ∑ j, (a.weight j * Y j i k) * φ (z - (p + a.offset j)) := by
    funext z
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum, jet4_translated_sum hφ]
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_center]
  change (a.weight j * Y j i k) * jet4 φ indices (-a.offset j) =
    a.weight j * jet4 φ indices (-a.offset j) * Y j i k
  ring

/-- The order-zero canonical scalar read uses the undifferentiated mollifier. -/
theorem finiteRead_scalar_value_eq {c : Constants} {x : Realized c} {n : ℕ}
    (e : QG.Canonical.Background x) (b : ℕ → Amp) (φ : Function4) (p : Four)
    (a : Sampling n) (u : SampleSpace a) :
    QG.Canonical.finiteRead e b φ p a u (.scalar [] (by simp)) = ∑ j,
      a.weight j * φ (-a.offset j) * position (combination b (u j)) sc (p + a.offset j).2 := by
  simp only [QG.Canonical.finiteRead, QG.Canonical.sampledComponent, Reading.value, jet4,
    List.foldr_nil, sub_center]

/-- The first canonical scalar jet samples the prescribed gradient with the undifferentiated kernel. -/
theorem finiteRead_scalar_gradient_eq {c : Constants} {x : Realized c} {n : ℕ}
    (e : QG.Canonical.Background x) (b : ℕ → Amp) (φ : Function4) (p : Four)
    (a : Sampling n) (u : SampleSpace a) (i : Index) :
    QG.Canonical.finiteRead e b φ p a u (.scalar [i] (by simp)) = ∑ j,
      let y := combination b (u j)
      a.weight j * φ (-a.offset j) * QG.Canonical.scalarGradient c y (e.lift y) (p + a.offset j).2 i := by
  simp only [QG.Canonical.finiteRead, QG.Canonical.sampledComponent, sub_center]

/-- Compact-uniform quadrature of an actual mollifier jet times any jointly continuous sample. -/
theorem quadrature_mollifier_jet_uniform {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {ρ : ℝ} {A : ∀ n, Sampling n} (hA : Quadrature ρ A)
    {φ : Function4} (hφ : Mollifier ρ φ) (indices : List Index)
    (F : P × Four → ℝ) (hF : ContinuousOn F (K ×ˢ Metric.closedBall (0 : Four) ρ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖(∑ j, (A n).weight j * (jet4 φ indices (-(A n).offset j) * F (p, (A n).offset j))) -
        ∫ z in Metric.closedBall (0 : Four) ρ, jet4 φ indices (-z) * F (p, z)‖ < ε :=
  quadrature_uniform_on hK hA (fun y => jet4 φ indices (-y.2) * F y)
    (((jet4_smooth_of_smooth hφ.2.1 indices 0).continuous.comp continuous_snd.neg).continuousOn.mul hF) hε

end QG.Scalar.Fields
