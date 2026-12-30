import QG.Scalar.BlackHoles.Records.Memory.BlockEntropy
import QG.Scalar.BlackHoles.Records.Memory.BellInformation
import QG.Scalar.BlackHoles.Records.Memory.Scores

/-! A binary channel on one output algebra, and the unchanged information
weight when a readable output flag separates the two branches. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexOrder
namespace QG.Scalar.Records
open ScalarModel BH Witness Recognition

variable {H K L : Hilbert} {α : Type} [Fintype α]

def channelMixture [FiniteDimensional ℂ K.E] (A B : Channel H K)
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Channel H K where
  pull := ((1-p:ℝ):ℂ) • A.pull + (p:ℂ) • B.pull
  cp n T h := by
    intro v
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (by exact_mod_cast (sub_nonneg.mpr hp.2)) (A.cp n T h v))
      (mul_nonneg (by exact_mod_cast hp.1) (B.cp n T h v))
  normal ρ := by
    obtain ⟨a,ha⟩ := channelState A ρ
    obtain ⟨b,hb⟩ := channelState B ρ
    obtain ⟨ω,hω⟩ := binary_mixture a b hp
    refine ⟨ω.vec,ω.trace_one.summable,ω.trace_one.tsum_eq.le,fun T => ?_⟩
    change ρ.read (((1-p:ℝ):ℂ) • A.pull T + (p:ℂ) • B.pull T) = ω.read T
    rw [readAdd,readScale,readScale,ha,hb,hω]
  total := by
    simp only [add_apply, smul_apply, A.total, B.total, ← add_smul,
      ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]

theorem channelMixture_pull [FiniteDimensional ℂ K.E] (A B : Channel H K)
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (T : Op K) :
    (channelMixture A B p hp).pull T = ((1-p:ℝ):ℂ) • A.pull T + (p:ℂ) • B.pull T := rfl

/-- An affine equality of pulls determines the same affine combination on
the full joint carrier, including off-diagonal reference blocks. -/
theorem applies_mixture {ι : Type} [Fintype ι] [FiniteDimensional ℂ (joint K ι).E]
    (C A B : Channel H K) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ T, C.pull T = ((1-p:ℝ):ℂ) • A.pull T + (p:ℂ) • B.pull T)
    {ρ : State (joint H ι)} {ω σ τ : State (joint K ι)}
    (hc : Applies C ρ ω) (ha : Applies A ρ σ) (hb : Applies B ρ τ) (T : Op (joint K ι)) :
    ω.read T = ((1-p:ℝ):ℂ) * σ.read T + (p:ℂ) * τ.read T := by
  obtain ⟨u,hu⟩ := binary_mixture σ τ hp
  refine Eq.trans ?_ (hu T)
  apply sameReadings.mp _ T
  intro i j X
  rw [hc,← readBlock u,hu,readBlock,readBlock,ha,hb,h]
  have hf (Y : Op H) : readFunctional (H := joint H ι) ρ (unitBlock i j Y) = block ρ i j Y :=
    readBlock ρ i j Y
  rw [← hf,← hf,← hf]
  simp only [unitBlock, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, map_add,map_smul,smul_eq_mul]

theorem split_left_projection (J : Split H K L) {P : Op H} (hP : IsStarProjection P) :
    IsStarProjection (J.left.pull P) := by
  refine ⟨?_,ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · apply onTotal (pairTotal J)
    rintro ⟨x,y⟩
    have h : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    rw [mul_apply_eq_comp,J.first,J.first,h]
  · rw [← pullAdjoint, hP.isSelfAdjoint.adjoint_eq]

theorem flagged_information [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ L.E]
    (J : Split H K L) {ρ σ τ : State L} {a b c : State H}
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.left.pull σ b) (hc : Reduced J.left.pull τ c)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ T, τ.read T = ((1-p:ℝ):ℂ)*ρ.read T + (p:ℂ)*σ.read T)
    {P : Op H} (hP : IsStarProjection P) (h₀ : a.read P = 0) (h₁ : b.read P = 1)
    (r : ℝ) :
    entropy c + r - entropy τ =
      (1-p)*(entropy a + r - entropy ρ) + p*(entropy b + r - entropy σ) := by
  have hm (T : Op H) : c.read T = ((1-p:ℝ):ℂ)*a.read T + (p:ℂ)*b.read T := by
    rw [hc,h,ha,hb]
  rw [entropy_mixture_orthogonal hp hm P hP h₀ h₁]
  rw [ha] at h₀
  rw [hb] at h₁
  rw [entropy_mixture_orthogonal hp h _ (split_left_projection J hP) h₀ h₁]
  ring

end QG.Scalar.Records
