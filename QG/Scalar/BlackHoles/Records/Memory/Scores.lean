import QG.Scalar.BlackHoles.Records.Memory.Replacement
import QG.Scalar.BlackHoles.Records.Memory.Depolarizing
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! Sharp Bell and complete-error scores from a common success and erasure decomposition. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel BH Witness Recognition

variable {H : Hilbert}

/-- Any recovery whose composition is the specified depolarizing channel
achieves both optima against the common replacement-mixture converse. -/
theorem mixture_scores (C A B : Channel Qubit H) {τ : State H} (hB : Replacement B τ)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ T, C.pull T = (p : ℂ) • A.pull T + ((1 - p : ℝ) : ℂ) • B.pull T)
    (D : Channel H Qubit) {r : State Qubit} (hr : maximallyMixed r)
    (hD : ∀ T, C.pull (D.pull T) =
      (p : ℂ) • T + ((1 - p : ℝ) : ℂ) • (r.read T • (1 : Op Qubit))) :
    bellChance C.pull Set.univ = (1+3*p)/4 ∧ bestError C.pull Set.univ = 3*(1-p)/2 := by
  have hu := bellChance_mixture_upper C A B hB hp.1 h
  have hl := bestError_bell C
  have hd := bestError_le_decoder C D
    ⟨postChannel C D, qubitIdentityChannel, fun T => ⟨rfl,(qubitIdentityChannel_pull T).symm⟩,
      completeError_depolarizing _ hr hp.2 hD⟩
  constructor <;> linarith

theorem erase_fallback (U : Iso Qubit H) (z : H.E) (hz : ‖z‖ = 1)
    (ho : U.toContinuousLinearMap.adjoint z = 0) (r : State Qubit) (T : Op Qubit) :
    (Density.pure z hz).read ((inverseChannel U r).pull T) = r.read T := by
  rw [inverseChannel_pull, pureRead]
  change ⟪z, U (T (U.toContinuousLinearMap.adjoint z)) +
    r.read T • (z - U (U.toContinuousLinearMap.adjoint z))⟫_ℂ = _
  simp only [ho, map_zero, sub_zero, zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hz, RCLike.ofReal_one, one_pow, mul_one]

theorem flagged_scores (C : Channel Qubit H) (U : Iso Qubit H) (z : H.E)
    (hz : ‖z‖ = 1) (ho : U.toContinuousLinearMap.adjoint z = 0)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ T, C.pull T = (p : ℂ) • isometry U T +
      ((1-p : ℝ) : ℂ) • ((Density.pure z hz).read T • (1 : Op Qubit))) :
    bellChance C.pull Set.univ = (1+3*p)/4 ∧ bestError C.pull Set.univ = 3*(1-p)/2 := by
  let r := qubitMixed
  let τ : State H := Density.pure z hz
  refine mixture_scores C (inclusionChannel U) (prepare Qubit τ) (prepareReplacement _ τ)
    hp (fun T => ?_) (inverseChannel U r) qubitMixed_maximallyMixed (fun T => ?_)
  · rw [h]
    simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
    rfl
  · rw [h, inverseChannel_left, erase_fallback U z hz ho]

theorem near_scores (C A : Channel Qubit H) {δ p : ℝ}
    (he : ErrorLE C.pull A.pull δ)
    (h : bellChance A.pull Set.univ = (1+3*p)/4 ∧ bestError A.pull Set.univ = 3*(1-p)/2) :
    |bellChance C.pull Set.univ - (1+3*p)/4| ≤ δ/2 ∧
      |bestError C.pull Set.univ - 3*(1-p)/2| ≤ δ := by
  obtain ⟨X,Y,hp,hd⟩ := he
  have hX : C = X := channel_eq_of_pull_eq fun T => (hp T).1
  have hY : A = Y := channel_eq_of_pull_eq fun T => (hp T).2
  subst X
  subst Y
  rw [← h.1, ← h.2]
  exact ⟨(bellChance_stability C A).trans (div_le_div_of_nonneg_right hd zero_le_two),
    (bestError_stability C A).trans hd⟩

end QG.Scalar.Records
