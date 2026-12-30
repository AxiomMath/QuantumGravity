import QG.Scalar.Scattering.Trees.Vertices.Bracket
import QG.Scalar.Scattering.Trees.Vertices.FiveKernel
import QG.Scalar.Scattering.Production

/-! The sign of the ordered coefficient propagates to all packets in
sufficiently small closed balls, with the full Bose symmetrization. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate ComplexOrder ContDiff
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem fiveShape_dilate (d η : ℝ) (hd : 0 < d) :
    fiveShape d η = d • fiveShape 1 η := by
  rw [← fiveShape_signed, ← fiveShape_signed, ← signedLegs_smul d hd.le]
  congr 1
  · funext i
    fin_cases i <;> simp [fiveIn, fiveShape, signedLegs, nullVec]
  · funext j
    fin_cases j <;> simp [fiveOut, fiveShape, signedLegs, nullVec, smul_smul, sub_eq_add_neg]

theorem recoil_of_unit (c : Constants)
    (h : ∀ η ∈ Set.Ioo (0 : ℝ) 1, tree c (fiveShape 1 η) (fiveScreen η) = fiveCoefficient c 1 η) :
    Recoil c := by
  intro d hd η hη
  rw [fiveShape_dilate d η hd, tree_dilate c d hd, h η hη, Complex.real_smul,
    ← Complex.ofReal_mul]
  unfold fiveCoefficient
  congr 1
  ring

theorem fiveKernel_real (c : Constants) (η : ℝ) (z : Shell 2 × Shell 3) :
    conj (fiveKernel c η z) = fiveKernel c η z := by
  simp only [fiveKernel, contraction, map_sum, map_mul, map_prod, fiveTrace_real,
    treeEntry_real, apply_ite (starRingEnd ℂ), map_zero, map_one]

theorem fiveKernel_continuousAt (c : Constants) (η : ℝ) (z : Shell 2 × Shell 3)
    (hz : z ∈ treeRegular 2 3) : ContinuousAt (fiveKernel c η) z := by
  let V := fun (q : Shell 3) (j : Spins 3) =>
    ∏ l, traceWith (basisMode (q l) (j l)).1 (fiveScreen η (.inr l)).1
  have hv (j : Spins 3) : ContinuousAt (fun y : Shell 2 × Shell 3 => V y.2 j) z := by
    have h : ContDiffAt ℝ 1 (fun y : Shell 2 × Shell 3 => V y.2 j) z := by
      unfold V
      refine contDiffAt_prod fun l _ => ?_
      exact (smooth_traceWith _ (hz.2.1.1 l) _ _ 1).fun_comp z
        (f := fun y : Shell 2 × Shell 3 => y.2 l) (contDiffAt_pi.mp contDiffAt_snd l)
    exact h.continuousAt
  have hk (i : Spins 2) (j : Spins 3) :=
    (smooth_treeEntry c i j z hz.1.1 hz.2.1.1 hz.2.2).continuousAt
  unfold fiveKernel contraction ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((Complex.continuous_conj.continuousAt.comp (hv j)).mul (hk i j)).mul continuousAt_const

theorem fiveKernel_positive_near (c : Constants) (d η : ℝ) (hd : 0 < d)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < tree c (fiveShape d η) (fiveScreen η)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall (fiveIn d η) δ ×ˢ
        Metric.closedBall (fiveOut d η) δ, 0 < fiveKernel c η z := by
  let z := (fiveIn d η, fiveOut d η)
  have hz : z ∈ treeRegular 2 3 := by
    refine ⟨fiveIn_shell d η hd, fiveOut_shell d η hd hη, ?_⟩
    change ∀ A ∈ internal (PairIndex 2 3), squareMass (signedLegs (fiveIn d η) (fiveOut d η)) A ≠ 0
    rw [fiveShape_signed]
    exact fiveShape_internal d η hd hη
  have h0 : 0 < fiveKernel c η z := (fiveKernel_centre c d η hη).symm ▸ hp
  have hr : ContinuousAt (fun y => (fiveKernel c η y).re) z :=
    Complex.continuous_re.continuousAt.comp (fiveKernel_continuousAt c η z hz)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp
    (hr.eventually (lt_mem_nhds (Complex.pos_iff.mp h0).1))
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ y hy
  have hdist : dist y z < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_closedBall.mp hy.1).trans_lt hδ.2, (Metric.mem_closedBall.mp hy.2).trans_lt hδ.2⟩
  exact Complex.pos_iff.mpr ⟨hb hdist, congrArg Complex.im
    (Complex.conj_eq_iff_re.mp (fiveKernel_real c η y))⟩

variable {c : Constants} {x : Realized c}

theorem five_bracket_positive (p : Packets x) (d η : ℝ) (hd : 0 < d)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < tree c (fiveShape d η) (fiveScreen η)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d η δ u v → 0 < bracketTree p u v := by
  filter_upwards [five_hard d η hd hη, fiveKernel_positive_near c d η hd hη hp] with δ h hk u v huv
  obtain ⟨A, B, hA, hB, hA₀, hB₀, he⟩ := contraction_fiveKernel c huv
  refine bracketTree_pos p le_rfl (by decide) h huv.1 huv.2.1
    (fun i => (huv.2.2.1 i 0).continuous) (fun j => (huv.2.2.2.1 j 0).continuous) ?_
    (fiveIn d η, fiveOut d η) ((fiveIn_total d η hd).trans (fiveOut_total d η hd hη).symm) ?_
  · intro z hz
    rw [he]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨mul_nonneg (hA _) (hB _), rfl⟩) (hk z hz).le
  · rw [he, fiveKernel_centre c d η hη]
    exact mul_pos (Complex.pos_iff.mpr ⟨mul_pos hA₀ hB₀, rfl⟩) hp

theorem recoil_brackets (p : Packets x) (h : Recoil c) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v → 0 < bracketTree p u v := by
  have hη : (199/10000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine five_bracket_positive p d _ hd hη ?_
  rw [h d hd _ hη]
  exact Complex.pos_iff.mpr ⟨fiveCoefficient_pos c d _ hd hη, rfl⟩

theorem probabilities_of_recoil {w : Field x} {f : Factors x} {p : Packets x} {z : Residues p f w}
    (m : Ends z) (h : Recoil c) (hh : HardEstimates m) (hf : Canonical.FiveLegs m)
    (hg : ∀ d > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v →
      DiagonalGram m u ∧ DiagonalGram m v) : BothProbabilities m :=
  both_probabilities m hh hf hg (recoil_brackets p h)

end QG.Scalar.Scattering
