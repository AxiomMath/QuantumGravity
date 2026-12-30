import QG.Scalar.Fields.Reconstruction.SourcedInverseBase
import QG.Scalar.Fields.Reconstruction.SourcedInversePlane
import QG.ScalarModel.StressSource

/-! Persistence of the canonical Dirichlet inverse for a compact metric source. -/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open QG.Scalar.Geometry
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

private theorem sourceFieldCoordinates_pointwise (c : Constants) :
    ∃ A > (0 : ℝ), ∀ (y : Amp) (a : Aux) (R : ℝ) (src : Space3 → Tensor),
      SmoothEnergy y → Energy.Stationary c y src a → SmallBranch.smallAux R a →
      ∀ x, dist (sourceFieldCoordinates c y a x) sourceFieldOrigin ≤ A * (xNorm 2 y + SmallBranch.auxNorm a) := by
  obtain ⟨B,hB,hbase⟩ := baseDensityValues_pointwise_at_source c
  obtain ⟨M,hM,hphys⟩ := pointwiseFields_xNorm_two
  refine ⟨max B M, hB.trans_le (le_max_left _ _), fun y a R src hy hs ha x => ?_⟩
  have hy₀ : 0 ≤ xNorm 2 y := by unfold xNorm normAmp; positivity
  have ha₀ : 0 ≤ SmallBranch.auxNorm a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum : 0 ≤ xNorm 2 y + SmallBranch.auxNorm a := add_nonneg hy₀ ha₀
  have hvel : ‖velocity y sc x‖ ≤ M * xNorm 2 y := by
    have hh := hphys y hy sc x
    have h₁ : 0 ≤ ∑ j : Axis, ‖partialD (position y sc) j x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hh, h₁, norm_nonneg (position y sc x)]
  have hGrad (j : Axis) : ‖partialD (position y sc) j x‖ ≤ M * xNorm 2 y := by
    have hh := hphys y hy sc x
    have h₁ : ‖partialD (position y sc) j x‖ ≤ ∑ j : Axis, ‖partialD (position y sc) j x‖ :=
      Finset.single_le_sum (f := fun j : Axis => ‖partialD (position y sc) j x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith only [hh, h₁, norm_nonneg (position y sc x), norm_nonneg (velocity y sc x)]
  rw [dist_eq_norm, Prod.norm_def]
  change max ‖(baseDensityValues c y a x).coords - ((fun i j => kr i j),0,0)‖
      ‖((velocity y sc x), fun i => partialD (position y sc) i x) - 0‖ ≤ _
  rw [sub_zero, Prod.norm_def]
  have hM' : M * xNorm 2 y ≤ max B M * (xNorm 2 y + SmallBranch.auxNorm a) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha₀) hM.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)
  exact max_le ((hbase y a R src hy hs ha x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum))
    (max_le (hvel.trans hM') ((pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hy₀)).2 hGrad |>.trans hM'))

private theorem spatialSource_support {m : Metric4} (hm : MetricSource m) :
    ∃ (K : Set Space3), IsCompact K ∧ ∀ t x, x ∉ K → m (t,x) = 0 := by
  refine ⟨Prod.snd '' tsupport m, hm.1.image continuous_snd, fun t x hx => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun ht => hx ⟨(t,x), ht, rfl⟩

private theorem spatialSource_continuous {m : Metric4} (hm : MetricSource m) (t : ℝ) :
    Continuous (fun x : Space3 => m (t,x)) :=
  (hm.2.1 1).continuous.comp (continuous_const.prodMk continuous_id)

private theorem spatialSource_uniform_bound {m : Metric4} (hm : MetricSource m) :
    ∃ B > (0 : ℝ), ∀ p, ‖(fun i j : Index => m p i j)‖ ≤ B := by
  let q (p : ScalarModel.Four) (i j : Index) := m p i j
  have hC : Continuous q := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp ((continuous_apply i).comp (hm.2.1 1).continuous)
  have hS : HasCompactSupport q := hm.1
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuous hC
  exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun p => (hB p).trans (le_max_right _ _)⟩

private theorem coefficientControl_of_uniform_on_support {K : Set Space3} (hK : IsCompact K)
    {f : Function3} (hf : Continuous f) (hoff : ∀ x ∉ K, f x = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hpt : ∀ x ∈ K, ‖f x‖ ≤ ε) (p : ℝ≥0∞) :
    MemLp f p volume ∧ lpNorm f p volume ≤ ε * lpNorm (K.indicator (fun _ => (1 : ℝ))) p volume := by
  let q := K.indicator (fun _ => (1 : ℝ))
  let : IsFiniteMeasure ((volume : Measure Space3).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hq : MemLp q p volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 (memLp_const 1)
  have hbound (x : Space3) : ‖f x‖ ≤ ε * q x := by
    by_cases hx : x ∈ K
    · simpa only [q, indicator_of_mem hx, mul_one] using hpt x hx
    · simp only [q, indicator_of_notMem hx, mul_zero, hoff x hx, norm_zero, le_rfl]
  have hεq := hq.const_mul ε
  have hnorm : lpNorm (fun x => ε * q x) p volume = ε * lpNorm q p volume := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_of_nonneg hε] using
      lpNorm_const_smul ε q volume (p := p)
  exact ⟨hεq.mono' hf.aestronglyMeasurable (.of_forall hbound),
    (lpNorm_mono_real hεq hbound).trans_eq hnorm⟩

/-- The true compact source changes the original Dirichlet form by any
prescribed tolerance on one fixed small strong data and lift ball. The
strength radius can depend on the compact metric source and the tolerance. -/
theorem sourceDirichletFormClose_uniform (c : Constants) :
    ∃ r > 0, ∀ (m : Metric4), MetricSource m → ∀ δ > 0, ∃ η > 0,
      ∀ (t s : ℝ) (y : Amp) (a : Aux) (R : ℝ), SmoothEnergy y →
        Energy.Stationary c y (fun x => s • m (t,x)) a → SmallBranch.smallAux R a →
        xNorm 2 y + SmallBranch.auxNorm a ≤ r → |s| ≤ η →
        DirichletFormClose (Energy.action c y (fun x => s • m (t,x))) (Energy.action c y 0) a a δ := by
  obtain ⟨r₀,hr₀,hcoef⟩ := sourceJetCoefficient_uniform_small
  obtain ⟨A,hA,hphys⟩ := sourceFieldCoordinates_pointwise c
  refine ⟨r₀/A, div_pos hr₀ hA, fun m hm δ hδ => ?_⟩
  obtain ⟨K,hK,hoff⟩ := spatialSource_support hm
  obtain ⟨B,hB,hBnd⟩ := spatialSource_uniform_bound hm
  let N := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  have hN : 0 < N := by
    have hcard : (0 : ℝ) < Fintype.card AuxiliaryJet := by exact_mod_cast Fintype.card_pos
    exact mul_pos (pow_pos hcard _) (pow_pos testSobolevConstant_pos _)
  let L (i j : AuxiliaryJet) := lpNorm (K.indicator (fun _ => (1 : ℝ))) (coefficientExponent i j) volume
  let T := 1 + ∑ i, ∑ j, L i j
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
  have hL (i j : AuxiliaryJet) : L i j ≤ T := by
    have h₁ : L i j ≤ ∑ j, L i j := Finset.single_le_sum (fun _ _ => lpNorm_nonneg) (Finset.mem_univ j)
    have h₂ : ∑ j, L i j ≤ ∑ i, ∑ j, L i j :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)
    exact (h₁.trans h₂).trans (le_add_of_nonneg_left zero_le_one)
  let ε := (δ/N)/T
  have hε := div_pos (div_pos hδ hN) hT
  obtain ⟨σ,hσ,hu⟩ := hcoef ε hε
  refine ⟨σ/B, div_pos hσ hB, fun t s y a R hy hs ha hsize hstrength => ?_⟩
  let m₀ (x : Space3) := s • m (t,x)
  have hm₀ : Continuous m₀ := (spatialSource_continuous hm t).const_smul s
  have hoff₀ (x : Space3) (hx : x ∉ K) : m₀ x = 0 := by simp only [m₀, hoff t x hx, smul_zero]
  have hp (x : Space3) :
      ((sourceFieldCoordinates c y a x, fun i j => m₀ x i j),0) ∈ sourceMarginDomain ∧
        ∀ i j, ‖sourceAuxiliaryKernel c y a m₀ i j x‖ ≤ ε := by
    have hfield := (hphys y a R m₀ hy hs ha x).trans (by
      simpa only [mul_comm A] using (le_div_iff₀ hA).mp hsize)
    have hM : ‖fun i j : Index => m₀ x i j‖ ≤ σ := by
      change ‖s • (fun i j : Index => m (t,x) i j)‖ ≤ σ
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hBnd (t,x)) (abs_nonneg s)).trans
        ((le_div_iff₀ hB).mp hstrength)
    exact hu _ _ hfield hM
  have hmar (x : Space3) := (hp x).1
  have hloc : AuxiliaryKernelBound (sourceAuxiliaryKernel c y a m₀) (δ/N) := by
    intro i j
    have hc := sourceAuxiliaryKernel_continuous (Energy.regularPoint_of_stationary hs hy) hy hm₀ hmar i j
    obtain ⟨hLp,hLpN⟩ := coefficientControl_of_uniform_on_support hK hc
      (fun x hx => sourceAuxiliaryKernel_off (hoff₀ x hx) (hmar x) i j)
      hε.le (fun x _ => (hp x).2 i j) (coefficientExponent i j)
    refine ⟨hLp,hLpN.trans ?_⟩
    calc
      _ ≤ ε * T := mul_le_mul_of_nonneg_left (hL i j) hε.le
      _ = δ/N := div_mul_cancel₀ _ hT.ne'
  have hform := dirichletFormClose_of_kernel hloc
    (fun _ hv _ hw => source_mixedHessian_eq_kernel hs hy hm₀ hK hoff₀ hmar hv hw)
  have hn : N * (δ/N) = δ := by rw [mul_comm, div_mul_cancel₀ _ hN.ne']
  change DirichletFormClose (Energy.action c y m₀) (Energy.action c y 0) a a (N * (δ/N)) at hform
  rw [hn] at hform
  exact hform

private theorem dirichletFormClose_triangle {F G H : Aux → ℝ} {a b d : Aux} {δ η : ℝ}
    (h : DirichletFormClose F G a b δ) (g : DirichletFormClose G H b d η) :
    DirichletFormClose F H a d (δ+η) := by
  intro v hv w hw
  refine (abs_sub_le _ _ _).trans ((add_le_add (h v hv w hw) (g v hv w hw)).trans_eq ?_)
  ring

/-- The actual sourced canonical action has its original Dirichlet inverse bound on a
common small strong ball at the sourced stationary lift. The inverse constant and strong
ball are fixed before choosing the source. -/
theorem canonicalSourcedInverseBound_near_vacuum (c : Constants) :
    ∃ r > 0, ∃ C > 0, ∀ (m : Metric4), MetricSource m → ∃ η > 0,
      ∀ (t s : ℝ) (y : Amp) (a : Aux) (R : ℝ), SmoothEnergy y →
        Energy.Stationary c y (fun x => s • m (t,x)) a → SmallBranch.smallAux R a →
        xNorm 2 y + SmallBranch.auxNorm a ≤ r → |s| ≤ η →
        InverseBound (Energy.action c y (fun x => s • m (t,x))) a C := by
  obtain ⟨C,hC,_,hstable⟩ := vacuum_inverseBound_stable c
  let δ := (4*C)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) hC)
  let d := δ + δ
  have hd : 0 < d := add_pos hδ hδ
  have hmargin : C*d < 1 := by
    have he : C*d = 1/2 := by dsimp [d,δ]; field_simp; norm_num
    rw [he]
    norm_num
  obtain ⟨r₀,hr₀,hbase⟩ := canonicalDirichletFormClose_at_sourced_lift c hδ
  obtain ⟨r₁,hr₁,hsrc⟩ := sourceDirichletFormClose_uniform c
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, max (C+d) (C/(1-C*d)),
    (add_pos hC hd).trans_le (le_max_left _ _), fun m hm => ?_⟩
  obtain ⟨η,hη,hclose⟩ := hsrc m hm δ hδ
  refine ⟨η,hη,fun t s y a R hy hs ha hsize hstr => ?_⟩
  exact hstable _ _ d hd.le hmargin (dirichletFormClose_triangle
    (hclose t s y a R hy hs ha (hsize.trans (min_le_right _ _)) hstr)
    (hbase y a R _ hy hs ha (hsize.trans (min_le_left _ _))))

end QG.Scalar.Fields
