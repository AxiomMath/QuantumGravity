import QG.Scalar.Fields.Reconstruction.Sampling
import QG.Canonical.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Local mollified spacetime readings on compact parameter sets. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields
open QG.ScalarModel

local instance : (volume : Measure Four).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

private theorem jet4_tsupport_subset (f : Function4) (a : List Index) :
    tsupport (jet4 f a) ⊆ tsupport f := by
  induction a with
  | nil => exact Subset.rfl
  | cons i a ih => exact (tsupport_fderiv_apply_subset ℝ (unit4 i)).trans ih

private theorem reflected_jet_zero {ρ : ℝ} {φ : Function4} (hφ : Mollifier ρ φ)
    (a : List Index) {z : Four} (hz : z ∉ closedBall 0 ρ) : jet4 φ a (-z) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  have hball := hφ.2.2.2.1 (jet4_tsupport_subset φ a hs)
  exact hz (ball_subset_closedBall (by simpa only [mem_ball, dist_zero_right, norm_neg] using hball))

/-- Reflection of the permitted mollifier preserves its unit mass on the
quadrature ball. -/
theorem mollifier_reflected_mass {ρ : ℝ} {φ : Function4} (hφ : Mollifier ρ φ) :
    (∫ z in closedBall (0 : Four) ρ, φ (-z)) = 1 := by
  have hz (z : Four) (h : z ∉ closedBall 0 ρ) : φ (-z) = 0 := reflected_jet_zero hφ [] h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hneg := (volume : Measure Four).integral_comp_smul φ (-1)
  simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
    one_smul, hφ.2.2.2.2] using hneg

/-- The reflected mollifier approximates the centre uniformly in the compact
parameter set. The same threshold works for every allowed mollifier. -/
theorem mollifier_uniform_on {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {R : ℝ} (hR : 0 < R) (F : P × Four → ℝ)
    (hF : ContinuousOn F (K ×ˢ closedBall (0 : Four) R)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ φ, Mollifier ρ φ → ∀ p ∈ K,
      ‖(∫ z in closedBall (0 : Four) ρ, φ (-z) * F (p,z)) - F (p,0)‖ < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hF) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hδ)] with ρ hρ
  intro φ hφ p hp
  let B := closedBall (0 : Four) ρ
  have hBR : B ⊆ closedBall (0 : Four) R :=
    closedBall_subset_closedBall (hρ.2.le.trans (min_le_left _ _))
  have hc : ContinuousOn (fun z => F (p,z)) B :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨hp, hBR hz⟩
  have hφc : Continuous (fun z : Four => φ (-z)) := (hφ.2.1 0).continuous.comp continuous_neg
  have hcompact : IsCompact B := isCompact_closedBall _ _
  have h₁ : IntegrableOn (fun z => φ (-z) * F (p,z)) B volume :=
    (hφc.continuousOn.mul hc).integrableOn_compact hcompact
  have h₂ : IntegrableOn (fun z => φ (-z) * F (p,0)) B volume :=
    (hφc.mul continuous_const).continuousOn.integrableOn_compact hcompact
  have hM := mollifier_reflected_mass hφ
  have hconstant : (∫ z in B, φ (-z) * F (p,0)) = F (p,0) := by
    rw [integral_mul_const, hM, one_mul]
  rw [← hconstant, ← integral_sub h₁ h₂]
  have hb (z : Four) (hz : z ∈ B) : ‖F (p,z) - F (p,0)‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    have hdist : dist ((p,z) : P × Four) (p,0) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (show dist z 0 ≤ ρ from hz).trans_lt (hρ.2.trans_le (min_le_right _ _))
    exact (hmod _ ⟨hp, hBR hz⟩ _ ⟨hp, mem_closedBall_self hR.le⟩ hdist).le
  have hi : IntegrableOn (fun z => (ε / 2) * φ (-z)) B volume :=
    (hφc.const_mul (ε / 2)).continuousOn.integrableOn_compact hcompact
  calc
    _ ≤ ∫ z in B, (ε / 2) * φ (-z) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hφ.2.2.1 _), mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left (hb z hz) (hφ.2.2.1 _)
    _ = ε / 2 := by rw [integral_const_mul, hM, mul_one]
    _ < ε := by linarith

private theorem jet4_eqOn_open {f g : Function4} {U : Set Four} (hU : IsOpen U)
    (h : EqOn f g U) (a : List Index) : EqOn (jet4 f a) (jet4 g a) U := by
  induction a with
  | nil => exact h
  | cons i a ih =>
    intro z hz
    have hn : ∀ᶠ y in 𝓝 z, y ∈ U := hU.mem_nhds hz
    have he : jet4 f a =ᶠ[𝓝 z] jet4 g a := hn.mono fun y hy => ih hy
    exact DFunLike.congr_fun he.fderiv_eq (unit4 i)

/-- Extend a locally smooth function off a ball, agreeing on the smaller
open ball and hence on every jet there. -/
theorem smooth_cutoff_ball {p : Four} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {n : ℕ} {f : Function4} (hf : ContDiffOn ℝ n f (ball p R)) :
    ∃ g : Function4, ContDiff ℝ n g ∧ HasCompactSupport g ∧ EqOn g f (ball p r) := by
  let b : ContDiffBump p := ⟨r, (r + R) / 2, hr, by linarith⟩
  let g : Function4 := fun z => b z * f z
  refine ⟨g, ?_, b.hasCompactSupport.mul_right, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball p R
    · exact b.contDiff.contDiffAt.mul ((hf z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    · have hsub : tsupport (b : Function4) ⊆ ball p R := by
        rw [b.tsupport_eq]
        exact closedBall_subset_ball (by dsimp [b]; linarith)
      have hz' : z ∈ (tsupport (b : Function4))ᶜ := fun h => hz (hsub h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (b : Function4)).isOpen_compl.mem_nhds hz'] with y hy
      simp only [g, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro z hz
    simp only [g, b.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]

private theorem d4_contDiff {f : Function4} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) (i : Index) :
    ContDiff ℝ m (d4 f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem d4_reflection {f : Function4} (hf : Differentiable ℝ f) (i : Index) (z : Four) :
    d4 (fun y => f (-y)) i z = -d4 f i (-z) := by
  have h := (hf (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  change fderiv ℝ (f ∘ Neg.neg) z (unit4 i) = _
  rw [h.fderiv]
  simp [d4]

private theorem d4_second_comm {f : Function4} (hf : ContDiff ℝ 2 f) (i j : Index) (z : Four) :
    d4 (d4 f i) j z = d4 (d4 f j) i z := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have he (k l : Index) : d4 (d4 f k) l z = fderiv ℝ (fderiv ℝ f) z (unit4 l) (unit4 k) := by
    unfold d4
    rw [fderiv_clm_apply hfd (differentiableAt_const (unit4 k))]
    simp
  rw [he,he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem reflected_d4_ibp {f k : Function4} (hf : ContDiff ℝ 1 f) (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport (fun z => k (-z))) (i : Index) :
    (∫ z, d4 k i (-z) * f z) = ∫ z, k (-z) * d4 f i z := by
  let ψ : Function4 := fun z => k (-z)
  have hψ : ContDiff ℝ 1 ψ := hk.comp contDiff_neg
  have hψd : Continuous (d4 ψ i) := (d4_contDiff (m := 0) hψ i).continuous
  have hfd : Continuous (d4 f i) := (d4_contDiff (m := 0) hf i).continuous
  have h₁ : Integrable (fun z => d4 ψ i z * f z) :=
    (hψd.mul hf.continuous).integrable_of_hasCompactSupport (hkc.fderiv_apply ℝ (unit4 i)).mul_right
  have h₂ : Integrable (fun z => ψ z * d4 f i z) :=
    (hψ.continuous.mul hfd).integrable_of_hasCompactSupport hkc.mul_right
  have h₃ : Integrable (fun z => ψ z * f z) :=
    (hψ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hkc.mul_right
  have hIBP : (∫ z, ψ z * d4 f i z) = -(∫ z, d4 ψ i z * f z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := unit4 i) h₁ h₂ h₃
      (fun z _ => hψ.differentiable one_ne_zero z) (fun z _ => hf.differentiable one_ne_zero z)
  have he (z : Four) : d4 ψ i z = -d4 k i (-z) :=
    d4_reflection (hk.differentiable one_ne_zero) i z
  simpa only [he, neg_mul, integral_neg, neg_neg] using hIBP.symm

private theorem reflected_jet_compact {ρ : ℝ} {φ : Function4} (hφ : Mollifier ρ φ) (a : List Index) :
    HasCompactSupport (fun z => jet4 φ a (-z)) := by
  apply (isCompact_closedBall (0 : Four) ρ).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  exact hz (reflected_jet_zero hφ a hn)

private theorem reflected_jet_ibp {ρ : ℝ} {φ f : Function4} (hφ : Mollifier ρ φ)
    (hf : ContDiff ℝ 2 f) (a : List Index) (ha : a.length ≤ 2) :
    (∫ z, jet4 φ a (-z) * f z) = ∫ z, φ (-z) * jet4 f a z := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  cases a with
  | nil => rfl
  | cons i a =>
    cases a with
    | nil => exact reflected_d4_ibp hf₁ (hφ.2.1 1) (reflected_jet_compact hφ []) i
    | cons j a =>
      cases a with
      | cons k a => simp at ha
      | nil =>
        change (∫ z, d4 (d4 φ j) i (-z) * f z) = ∫ z, φ (-z) * d4 (d4 f j) i z
        calc
          _ = ∫ z, d4 φ j (-z) * d4 f i z :=
            reflected_d4_ibp hf₁ (d4_contDiff (hφ.2.1 2) j) (reflected_jet_compact hφ [j]) i
          _ = ∫ z, φ (-z) * d4 (d4 f i) j z :=
            reflected_d4_ibp (d4_contDiff hf i) (hφ.2.1 1) (reflected_jet_compact hφ []) j
          _ = _ := integral_congr_ae (.of_forall fun z => by simp only [d4_second_comm hf i j z])

/-- On a positive buffer around the quadrature ball, transfer the derivatives
of the reflected kernel onto the original local field. -/
theorem mollifier_jet_transfer {ρ R : ℝ} {φ f : Function4} (hφ : Mollifier ρ φ) (hρR : ρ < R)
    (hf : ContDiffOn ℝ 2 f (ball 0 R)) (a : List Index) (ha : a.length ≤ 2) :
    (∫ z in closedBall (0 : Four) ρ, jet4 φ a (-z) * f z) =
      ∫ z in closedBall (0 : Four) ρ, φ (-z) * jet4 f a z := by
  let r := (ρ + R) / 2
  have hρr : ρ < r := by dsimp [r]; linarith
  obtain ⟨g, hg, _, hgf⟩ := smooth_cutoff_ball (hφ.1.trans hρr) (show r < R by dsimp [r]; linarith) hf
  have hB : closedBall (0 : Four) ρ ⊆ ball 0 r := closedBall_subset_ball hρr
  have hEq : EqOn (jet4 g a) (jet4 f a) (ball 0 r) := jet4_eqOn_open isOpen_ball hgf a
  calc
    _ = ∫ z in closedBall (0 : Four) ρ, jet4 φ a (-z) * g z :=
      setIntegral_congr_fun measurableSet_closedBall fun z hz => by rw [hgf (hB hz)]
    _ = ∫ z, jet4 φ a (-z) * g z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [reflected_jet_zero hφ a hz, zero_mul]
    _ = ∫ z, φ (-z) * jet4 g a z := reflected_jet_ibp hφ hg a ha
    _ = ∫ z in closedBall (0 : Four) ρ, φ (-z) * jet4 g a z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [show φ (-z) = 0 from reflected_jet_zero hφ [] hz, zero_mul]).symm
    _ = _ := setIntegral_congr_fun measurableSet_closedBall fun z hz => by rw [hEq (hB hz)]

/-- Compact-uniform convergence of the differentiated reflected kernel on
the local jets that enter the metric readings. -/
theorem mollifier_jet_uniform_on {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {R : ℝ} (hR : 0 < R) (F : P × Four → ℝ)
    (hF : ∀ p ∈ K, ContDiffOn ℝ 2 (fun z => F (p,z)) (ball 0 R))
    (a : List Index) (ha : a.length ≤ 2)
    (hjet : ContinuousOn (fun q => jet4 (fun z => F (q.1,z)) a q.2) (K ×ˢ closedBall (0 : Four) R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ φ, Mollifier ρ φ → ∀ p ∈ K,
      ‖(∫ z in closedBall (0 : Four) ρ, jet4 φ a (-z) * F (p,z)) - jet4 (fun z => F (p,z)) a 0‖ < ε := by
  filter_upwards [Ioo_mem_nhdsGT hR, mollifier_uniform_on hK hR _ hjet hε] with ρ hρ h
  intro φ hφ p hp
  rw [mollifier_jet_transfer hφ hρ.2 (hF p hp) a ha]
  exact h φ hφ p hp

/-- Translating a spacetime field translates all of its directional jets. -/
theorem jet4_comp_add_left (f : Function4) (p : Four) (a : List Index) (z : Four) :
    jet4 (fun y => f (p + y)) a z = jet4 f a (p + z) := by
  induction a generalizing z with
  | nil => rfl
  | cons i a ih =>
    change d4 (jet4 (fun y => f (p + y)) a) i z = d4 (jet4 f a) i (p + z)
    rw [funext ih, d4, fderiv_comp_add_left]
    rfl

/-- The spacetime form of the final mollification step, with the same
translated kernel used in the finite metric read. -/
theorem mollifier_spacetime_jet_uniform_on {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {R : ℝ} (hR : 0 < R) (centre : P → Four) (f : P → Function4)
    (hf : ∀ p ∈ K, ContDiffOn ℝ 2 (f p) (ball (centre p) R))
    (a : List Index) (ha : a.length ≤ 2)
    (hjet : ContinuousOn (fun q => jet4 (f q.1) a (centre q.1 + q.2)) (K ×ˢ closedBall (0 : Four) R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ φ, Mollifier ρ φ → ∀ p ∈ K,
      ‖(∫ z in closedBall (0 : Four) ρ, jet4 φ a (centre p - (centre p + z)) * f p (centre p + z)) -
        jet4 (f p) a (centre p)‖ < ε := by
  let F (q : P × Four) := f q.1 (centre q.1 + q.2)
  have hF (p : P) (hp : p ∈ K) : ContDiffOn ℝ 2 (fun z => F (p,z)) (ball 0 R) := by
    change ContDiffOn ℝ 2 (f p ∘ fun z => centre p + z) (ball 0 R)
    have ht : ContDiff ℝ 2 (fun z => centre p + z) := by fun_prop
    apply (hf p hp).comp ht.contDiffOn
    intro z hz
    have he : dist (centre p + z) (centre p) = dist z 0 := by
      simpa only [add_zero] using dist_add_left (centre p) z 0
    exact mem_ball.mpr (he ▸ mem_ball.mp hz)
  have hJ : ContinuousOn (fun q => jet4 (fun z => F (q.1,z)) a q.2) (K ×ˢ closedBall (0 : Four) R) := by
    simpa only [F, jet4_comp_add_left] using hjet
  filter_upwards [mollifier_jet_uniform_on hK hR F hF a ha hJ hε] with ρ h
  intro φ hφ p hp
  have he (z : Four) : centre p - (centre p + z) = -z := by abel
  simpa only [he, F, jet4_comp_add_left, add_zero] using h φ hφ p hp

/-- Continuous postprocessing of a compact-uniform approximation. Continuity
at the limiting compact image suffices, even for approximants outside it. -/
theorem uniform_on_postprocess {ι P E Z : Type*} [TopologicalSpace P]
    [UniformSpace E] [UniformSpace Z] {l : Filter ι} {K : Set P}
    (hK : IsCompact K) {F : ι → P → E} {f : P → E} (hf : ContinuousOn f K)
    (hF : TendstoUniformlyOn F f l K) (g : E → Z) (hg : ∀ y ∈ f '' K, ContinuousAt g y) :
    TendstoUniformlyOn (fun n p => g (F n p)) (fun p => g (f p)) l K := by
  intro u hu
  have hmod := (hK.image_of_continuousOn hf).uniformContinuousAt_of_continuousAt g hg hu
  filter_upwards [hF _ hmod] with n hn
  exact fun p hp => hn p hp ⟨p, hp, rfl⟩

/-- The sampled stress entry is continuous at every nonsingular metric. -/
theorem stressAt_component_continuousAt (g : Tensor) (d : Form4) (hg : g.det ≠ 0) (i j : Index) :
    ContinuousAt (fun q : Tensor × Form4 => QG.Canonical.stressAt q.1 q.2 i j) (g,d) := by
  have hInv : ContinuousAt (fun q : Tensor × Form4 => q.1⁻¹) (g,d) :=
    (continuousAt_matrix_inv g (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hg)).comp
      continuous_fst.continuousAt
  have hd (a : Index) : ContinuousAt (fun q : Tensor × Form4 => q.2 a) (g,d) :=
    (continuous_apply a).continuousAt.comp continuous_snd.continuousAt
  have hentry (a b : Index) : Continuous (fun A : Tensor => A a b) := by fun_prop
  have htrace : ContinuousAt (fun q : Tensor × Form4 =>
      ∑ a, ∑ b, q.1⁻¹ a b * (q.2 a * q.2 b)) (g,d) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      ((hentry a b).continuousAt.comp hInv).mul ((hd a).mul (hd b))
  simp only [QG.Canonical.stressAt, contract, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact ((hd i).mul (hd j)).sub ((htrace.div_const 2).mul
    ((hentry i j).continuousAt.comp continuous_fst.continuousAt))

/-- Uniform convergence of the metric and scalar gradient carries through
to each stress entry on a compact set of nonsingular limiting metrics. -/
theorem stressAt_uniform_on {ι P : Type*} [TopologicalSpace P] {l : Filter ι} {K : Set P}
    (hK : IsCompact K) {F : ι → P → Tensor × Form4} {f : P → Tensor × Form4}
    (hf : ContinuousOn f K) (hF : TendstoUniformlyOn F f l K)
    (hdet : ∀ p ∈ K, (f p).1.det ≠ 0) (i j : Index) :
    TendstoUniformlyOn (fun n p => QG.Canonical.stressAt (F n p).1 (F n p).2 i j)
      (fun p => QG.Canonical.stressAt (f p).1 (f p).2 i j) l K := by
  apply uniform_on_postprocess hK hf hF (fun q : Tensor × Form4 => QG.Canonical.stressAt q.1 q.2 i j)
  rintro _ ⟨p,hp,rfl⟩
  exact stressAt_component_continuousAt _ _ (hdet p hp) i j

end QG.Scalar.Fields
