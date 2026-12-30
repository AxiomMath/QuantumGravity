import QG.Scalar.Fields.Reconstruction.WaveSmoothSystem
import QG.Scalar.Fields.Reconstruction.WaveUncutEquation

/-! Construct the unprojected first-order symmetric wave evolution on
a common time slab. All cutoff comparison constants come from the data. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology LineDeriv SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel

namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

def CutEvolution (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    (a b : ℝ) (U : ℕ → ℝ → ι → WaveFourierL2) : Prop :=
  (∀ n, U n a = waveProject n (data.initial [])) ∧
  ∀ n t, t ∈ Icc a b → waveProject n (U n t) = U n t ∧
    HasDerivAt (U n) (waveProject n (waveCutCore n (s.A [] t) (s.B [] t) (U n t) +
      data.forcing [] t)) t

theorem exists_cutEvolution (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ U, s.CutEvolution data a b U := by
  obtain ⟨M, hA, hB, _⟩ := s.bounds []
  obtain ⟨S, hS⟩ := data.forcing_bound []
  have h (n : ℕ) := waveCut_evolution n hab (s.A []) (s.B []) (data.forcing []) (data.initial [])
    (fun k i j => (s.principal k i j).time []) (fun i j => (s.lower i j).time [])
    (data.forcing_continuous []) M M S hA hB hS
  choose U h₀ hU using h
  refine ⟨U, h₀, fun n t ht => ⟨(hU n t ht).1, ?_⟩⟩
  rw [map_add]
  exact (hU n t ht).2

theorem CutEvolution.firstJet {s : WaveSmoothSystem ι} {data : WaveSmoothData ι} {a b : ℝ}
    {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U) :
    s.firstJet.CutEvolution data.firstJet a b (fun n t => waveFirstJet n (U n t)) :=
  ⟨fun n => (s.firstJet_evolution data n (U n) (h.1 n) (h.2 n)).1,
    fun n => (s.firstJet_evolution data n (U n) (h.1 n) (h.2 n)).2⟩

private def realPrincipal (s : WaveSmoothSystem ι) (t : ℝ) (k : Axis) (x : Space3) :
    Matrix ι ι ℝ := Matrix.of fun i j => (s.principal k i j).point [] t x

private theorem energy_hypotheses (s : WaveSmoothSystem ι) :
    ∃ M N : ℝ≥0,
      (∀ t k i j x, ‖s.realPrincipal t k x i j‖ ≤ M) ∧
      (∀ t k i j x, ‖partialD (fun y => s.realPrincipal t k y i j) k x‖ ≤ N) ∧
      (∀ t i j, ‖s.B [] t i j‖ ≤ M) := by
  obtain ⟨M, _, hB, hM⟩ := s.bounds []
  choose L _ _ hL using fun k : Axis => s.bounds [k]
  let N := ∑ k : Axis, L k
  refine ⟨M, N, hM, fun t k i j x => ?_, hB⟩
  change ‖partialD ((s.principal k i j).point [] t) k x‖ ≤ N
  rw [(s.principal k i j).spatialDerivative]
  exact (hL k t k i j x).trans (by exact_mod_cast
    (Finset.single_le_sum (fun (_ : Axis) _ => zero_le) (Finset.mem_univ k) : L k ≤ N))

/-- All the physical spatial L² components are bounded on a closed
time slab with a constant independent of the Fourier radius. -/
theorem CutEvolution.uniformBound {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2}
    (h : s.CutEvolution data a b U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t ∈ Icc a b → ∀ i, ‖U n t i‖ ≤ C := by
  obtain ⟨M, N, hM, hN, hB⟩ := s.energy_hypotheses
  obtain ⟨S, hS⟩ := data.forcing_bound []
  let E₀ : ℝ := ∑ i, ‖data.initial [] i‖ ^ 2
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let K : ℝ := 1 + 3 * ((N : ℝ) * (Fintype.card ι : ℝ) ^ 2) +
    2 * (Fintype.card ι : ℝ) ^ 3 * (M : ℝ) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let H : ℝ := Fintype.card ι * (S : ℝ) ^ 2
  let C : ℝ := (E₀ + 2 * H / K) * Real.exp (K * (b - a))
  have hHC : 0 ≤ 2 * H / K := by dsimp [H]; positivity
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hE₀ hHC) (Real.exp_nonneg _)
  have hf (t : ℝ) : (∑ i, ‖data.forcing [] t i‖ ^ 2) ≤ H := by
    calc
      _ ≤ ∑ _i : ι, (S : ℝ) ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans (hS t)) 2
      _ = _ := by simp [H, nsmul_eq_mul]
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n t ht i => ?_⟩
  have hinit : (∑ i, ‖U n a i‖ ^ 2) ≤ E₀ := by
    rw [h.1 n]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖spatialWaveCutoff n (data.initial [] i)‖ ≤ ‖data.initial [] i‖
    have hn := mul_le_mul_of_nonneg_right (spatialWaveCutoff_norm n) (norm_nonneg (data.initial [] i))
    exact ((spatialWaveCutoff n).le_opNorm _).trans (by simpa only [one_mul] using hn)
  have he := waveCut_energy_gronwall n s.realPrincipal (s.A []) (s.B []) (U n) (data.forcing [])
    N.coe_nonneg M.coe_nonneg
    (fun t _ k i j => (s.principal k i j).repr [] t)
    (fun t _ k i j => (s.principal k i j).smooth [] t)
    (fun t _ k x => s.symmetric t k x) (fun t _ => hM t) (fun t _ => hN t)
    (fun t _ => hB t) (fun t _ => hf t) (h.2 n) t ht
  change (∑ i, ‖U n t i‖ ^ 2) ≤ gronwallBound (∑ i, ‖U n a i‖ ^ 2) K (2 * H) (t - a) at he
  have hexp := Real.exp_monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK.le)
  have hgr : gronwallBound (∑ i, ‖U n a i‖ ^ 2) K (2 * H) (t - a) ≤ C := by
    rw [gronwallBound_of_K_ne_0 hK.ne']
    change _ ≤ (E₀ + 2 * H / K) * Real.exp (K * (b - a))
    rw [add_mul]
    refine add_le_add (mul_le_mul hinit hexp (Real.exp_nonneg _) hE₀) ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hexp]) hHC
  apply (Real.le_sqrt (norm_nonneg _) hC).mpr
  exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖U n t j‖) (Finset.mem_univ i)).trans
    (he.trans hgr)

/-- Every cut family of a smooth bounded symmetric system has a uniform
strong limit on the full closed slab. -/
theorem CutEvolution.uniformLimit {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U) :
    ∃ V : ℝ → ι → WaveFourierL2, TendstoUniformlyOn U V atTop (Icc a b) ∧
      ContinuousOn V (Icc a b) := by
  obtain ⟨M, N, hM, hN, hB⟩ := s.energy_hypotheses
  obtain ⟨A, hA₀, hB₀, _⟩ := s.bounds []
  choose A' hA' hB' _ using fun j : Axis => s.bounds [j]
  choose F hF using data.forcing_bound
  obtain ⟨K₀, hK₀, h₀⟩ := h.uniformBound
  obtain ⟨K₁, hK₁, h₁⟩ := h.firstJet.uniformBound
  obtain ⟨K₂, hK₂, h₂⟩ := h.firstJet.firstJet.uniformBound
  let L : ℝ≥0 := A + ∑ j : Axis, A' j
  let S : ℝ≥0 := ∑ j : Axis, F [j]
  let C : ℝ := Fintype.card ι * (3 * L * K₂ + L * K₁) +
    Fintype.card ι * (3 * L * K₁ + L * K₀) + S
  have hL (j : Axis) : A' j ≤ L := (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_univ j) : A' j ≤ ∑ k, A' k).trans le_add_self
  have hS (j : Axis) : F [j] ≤ S :=
    Finset.single_le_sum (f := fun k : Axis => F [k]) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine waveCut_uniformLimit_of_rhs_bound s.realPrincipal (s.A []) (s.B []) U (data.forcing [])
    (data.initial []) N.coe_nonneg M.coe_nonneg (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) (sq_nonneg C))
    (fun t _ k i j => (s.principal k i j).repr [] t)
    (fun t _ k i j => (s.principal k i j).smooth [] t)
    (fun t _ k x => s.symmetric t k x) (fun t _ => hM t) (fun t _ => hN t)
    (fun t _ => hB t) h.1 h.2 ?_
  intro n m hnm t ht i
  calc
    _ ≤ ∑ _j : Axis, C ^ 2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖waveProjectDerivative m j (waveCutCore n (s.A [] t) (s.B [] t) (U n t) +
        data.forcing [] t) i‖ ≤ C
      refine waveCut_residualDerivative_norm hnm j (s.A [] t) (s.A [j] t) (s.B [] t) (s.B [j] t)
        (fun k i l x => (s.principal k i l).point [] t x)
        (fun i l x => (s.lower i l).point [] t x)
        (fun k i l => Complex.ofRealCLM.differentiable.comp
          ((s.principal k i l).smooth [] t).differentiable_one)
        (fun i l => Complex.ofRealCLM.differentiable.comp ((s.lower i l).smooth [] t).differentiable_one)
        (fun k i l => (s.principal k i l).repr [] t) (fun i l => (s.lower i l).repr [] t)
        (fun k i l => (s.principal k i l).lp_derivative_repr [] t j)
        (fun i l => (s.lower i l).lp_derivative_repr [] t j)
        (U n t) (data.forcing [] t) (h.2 n t ht).1 L.coe_nonneg L.coe_nonneg
        (fun k i l => (hA₀ t k i l).trans (by exact_mod_cast (show A ≤ L from le_self_add)))
        (fun i l => (hB₀ t i l).trans (by exact_mod_cast (show A ≤ L from le_self_add)))
        (fun k i l => (hA' j t k i l).trans (by exact_mod_cast hL j))
        (fun i l => (hB' j t i l).trans (by exact_mod_cast hL j))
        (h₀ n t ht) (fun k l => h₁ n t ht (some k,l)) ?_ ?_ i
      · exact fun k l => h₂ n t ht (some k,(some j,l))
      · intro l
        rw [data.forcing_derivative]
        exact (norm_le_pi_norm _ l).trans ((waveProject_apply_norm _ _).trans
          ((hF [j] t).trans (by exact_mod_cast hS j)))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Repeated coordinate derivatives of a cut state, applied in the
order of the given list. -/
def cutDerivativeWord (n : ℕ) (u : ι → WaveFourierL2) : List Axis → ι → WaveFourierL2
  | [] => u
  | j :: w => cutDerivativeWord n (waveProjectDerivative n j u) w

private theorem cutDerivativeWord_jet (n : ℕ) (w : List Axis)
    (u : WaveJetIndex ι → WaveFourierL2) (o : Option Axis) :
    (fun i => cutDerivativeWord n u w (o,i)) = cutDerivativeWord n (fun i => u (o,i)) w := by
  induction w generalizing u with
  | nil => rfl
  | cons k w ih =>
    exact ih (waveProjectDerivative n k u)

private def jetBlock (o : Option Axis) :
    (WaveJetIndex ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (o,i)

/-- Each finite derivative word converges uniformly and strongly on the
full closed time slab, using the same original sequence of radii. -/
theorem CutEvolution.allDerivativeLimits {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U) (w : List Axis) :
    ∃ V : ℝ → ι → WaveFourierL2,
      TendstoUniformlyOn (fun n t => cutDerivativeWord n (U n t) w) V atTop (Icc a b) ∧
      ContinuousOn V (Icc a b) := by
  induction w generalizing ι with
  | nil => exact h.uniformLimit
  | cons j w ih =>
    obtain ⟨V, hV, hVc⟩ := ih h.firstJet
    refine ⟨fun t => jetBlock (some j) (V t), ?_,
      (jetBlock (some j)).continuous.comp_continuousOn hVc⟩
    have he (n : ℕ) (t : ℝ) : jetBlock (some j)
        (cutDerivativeWord n (waveFirstJet n (U n t)) w) = cutDerivativeWord n (U n t) (j :: w) :=
      cutDerivativeWord_jet n w _ (some j)
    simpa only [Function.comp_def, he] using
      (jetBlock (some j)).uniformContinuous.comp_tendstoUniformlyOn hV

private theorem spatialRhs_continuousOn (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {a b : ℝ} (V : ℝ → ι → WaveFourierL2) (D : ℝ → Axis → ι → WaveFourierL2)
    (hV : ContinuousOn V (Icc a b)) (hD : ∀ j, ContinuousOn (fun t => D t j) (Icc a b)) :
    ContinuousOn (fun t => waveSpatialCore (s.A [] t) (s.B [] t) (V t) (D t) +
      data.forcing [] t) (Icc a b) := by
  have hc : ContinuousOn (fun t => waveSpatialCore (s.A [] t) (s.B [] t) (V t) (D t)) (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    unfold waveSpatialCore
    refine (continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun j _ => ?_).add
      (continuousOn_finsetSum _ fun j _ => ?_)
    · exact ((waveCoefficientMul.continuous.comp ((s.principal k i j).time [])).continuousOn).clm_apply
        ((continuous_apply j).comp_continuousOn (hD k))
    · exact ((waveCoefficientMul.continuous.comp ((s.lower i j).time [])).continuousOn).clm_apply
        ((continuous_apply j).comp_continuousOn hV)
  exact hc.add (data.forcing_continuous []).continuousOn

/-- The unprojected spatial Lebesgue L² evolution with its true
distributional spatial gradient and actual initial value. The strong
time equation holds at every interior date. -/
theorem exists_uncutEvolution (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ (V : ℝ → ι → WaveFourierL2) (D : ℝ → Axis → ι → WaveFourierL2),
      V a = data.initial [] ∧ ContinuousOn V (Icc a b) ∧
      (∀ k, ContinuousOn (fun t => D t k) (Icc a b)) ∧
      (∀ t ∈ Ioo a b, HasDerivAt V
        (waveSpatialCore (s.A [] t) (s.B [] t) (V t) (D t) + data.forcing [] t) t) ∧
      (∀ t ∈ Icc a b, ∀ k i, (D t k i : 𝓢'(Space3, ℂ)) = ∂_{axis k} (V t i : 𝓢'(Space3, ℂ))) := by
  obtain ⟨U,hU⟩ := s.exists_cutEvolution data hab
  obtain ⟨V,hV,hVc⟩ := hU.uniformLimit
  choose D hD hDc using fun k : Axis => hU.allDerivativeLimits [k]
  let G (t : ℝ) (k : Axis) := D k t
  have hg (k : Axis) : TendstoUniformlyOn (fun n t => waveProjectDerivative n k (U n t))
      (fun t => G t k) atTop (Icc a b) := hD k
  obtain ⟨M, hA, hB, _⟩ := s.bounds []
  have hr := waveCut_rhs_tendstoUniformlyOn (s.A []) (s.B []) U V G (data.forcing [])
    M.coe_nonneg M.coe_nonneg (fun t _ => hA t) (fun t _ => hB t)
    (fun n t ht => (hU.2 n t ht).1) hV hg (s.spatialRhs_continuousOn data V G hVc hDc)
  refine ⟨V, G, ?_, hVc, hDc, waveUncutEquation_of_limits _ _ U V G (data.forcing [])
    hV hg (fun n t ht => (hU.2 n t ht).1) (fun n t ht => (hU.2 n t ht).2) hr⟩
  apply tendsto_nhds_unique (hV.tendsto_at (left_mem_Icc.mpr hab))
  exact (waveProject_tendsto (data.initial [])).congr (fun n => (hU.1 n).symm)

end WaveSmoothSystem
end QG.Scalar.Fields
