import QG.Scalar.BlackHoles.Records.Memory.Flagged
import QG.Scalar.BlackHoles.Records.Memory.Complementary

/-! All three peak scores from one flagged experiment and one perturbation. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel BH Witness Recognition

variable {H K : Hilbert} {α : Type} [Fintype α]

theorem entropy_pure [FiniteDimensional ℂ H.E] {ρ : State H} (h : Pure ρ) :
    entropy ρ = 0 := by
  obtain ⟨v,hv,hread⟩ := h
  refine le_antisymm ?_ (finiteEntropy ρ).2.1
  have hs := entropy_le_squares ρ (fun _ : Unit => v) (by simpa using hread)
  simpa [hv,entropyWeight] using hs

theorem bell_error {A B : Channel Qubit K} {δ : ℝ} (h : ErrorLE A.pull B.pull δ)
    {σ ω : State (joint K (Fin 2))} (hσ : Applies A (bellDensity (Fin 2)) σ)
    (hω : Applies B (bellDensity (Fin 2)) ω) : predual σ ω ≤ δ := by
  obtain ⟨X,Y,hp,hd⟩ := h
  have hX : A = X := channel_eq_of_pull_eq fun T => (hp T).1
  have hY : B = Y := channel_eq_of_pull_eq fun T => (hp T).2
  subst X
  subst Y
  obtain ⟨ρ, hm⟩ := marginalExists (bellDensity (Fin 2))
  exact (le_completeError (Set.mem_univ ρ) hm hσ hω).trans hd

theorem applies_idle_left (A : Channel Qubit (Register α))
    {σ : State (joint (Register α) (Fin 2))}
    (hσ : Applies A (bellDensity (Fin 2)) σ) (T : Op (Register α)) :
    σ.read ((idleSplit α (Fin 2)).left.pull T) =
      (bellDensity (Fin 2)).read ((idleSplit (Fin 2) (Fin 2)).left.pull (A.pull T)) := by
  have hp := (productAction_idle (ι := Fin 2) A).2.2.2 T 1
  simp only [id_eq,(idleSplit α (Fin 2)).right.total,
    (idleSplit (Fin 2) (Fin 2)).right.total,mul_one] at hp
  rw [(appliesIffRead A _ _).mp hσ,hp]

theorem inclusion_pull (U : Iso H K) (T : Op K) :
    (inclusionChannel U).pull T = isometry U T := by
  simp only [inclusionChannel,twoBranch,add_apply,sandwichZero,add_zero]
  rfl

theorem included_information (U : Iso Qubit (Register α)) :
    ∃ (σ : State (joint (Register α) (Fin 2))) (a : State (Register α)),
      Applies (inclusionChannel U) (bellDensity (Fin 2)) σ ∧
      Reduced (idleSplit α (Fin 2)).left.pull σ a ∧
      a.read (projector U) = 1 ∧ entropy a + Real.log 2 - entropy σ = 2 * Real.log 2 := by
  let := choi_finite (Fin 2) α
  let σ := includeDensity U (bellDensity (Fin 2))
  have hσ : Applies (inclusionChannel U) (bellDensity (Fin 2)) σ := by
    intro i j T
    rw [includeBlocks,inclusion_pull]
    rfl
  have hp : Pure (H := joint (Register α) (Fin 2)) σ :=
    pure_includeDensity U ⟨bellVector (Fin 2),qubitBell_norm,pureRead _ qubitBell_norm⟩
  let D := idleSplit α (Fin 2)
  obtain ⟨a,ha⟩ := channelState D.left σ
  have ha' : Reduced D.left.pull σ a := fun T => (ha T).symm
  obtain ⟨r,hr,hm⟩ := bellDensity_right_marginal (Fin 2)
  have hr' : Reduced D.right.pull σ r :=
    fun T => (hr T).trans (applies_idle_right _ hσ T).symm
  refine ⟨σ,a,hσ,ha',?_,?_⟩
  · have he : isometry U (projector U) = 1 := by
      apply ContinuousLinearMap.ext
      intro x
      change U.toContinuousLinearMap.adjoint (U (U.toContinuousLinearMap.adjoint (U x))) = x
      rw [adjointIso,adjointIso]
    rw [ha',applies_idle_left _ hσ,inclusion_pull,he,(idleSplit (Fin 2) (Fin 2)).left.total]
    exact readOne (H := joint Qubit (Fin 2)) _
  · rw [pure_entropy_eq D hp ha' hr', entropy_pure hp, entropy_maximallyMixed hm,
      Fintype.card_fin,Nat.cast_ofNat]
    ring

def erasure (U : Iso Qubit (Register α)) (z : (Register α).E) (hz : ‖z‖ = 1)
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Channel Qubit (Register α) :=
  channelMixture (prepare Qubit (Density.pure z hz)) (inclusionChannel U) p hp

theorem erasure_scores (U : Iso Qubit (Register α)) (z : (Register α).E) (hz : ‖z‖ = 1)
    (ho : U.toContinuousLinearMap.adjoint z = 0) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let A := erasure U z hz p hp
    bellChance A.pull Set.univ = (1+3*p)/4 ∧ bestError A.pull Set.univ = 3*(1-p)/2 := by
  apply flagged_scores _ U z hz ho hp
  intro T
  rw [erasure,channelMixture_pull,add_comm,inclusion_pull]
  rfl

theorem erasure_information (U : Iso Qubit (Register α)) (z : (Register α).E) (hz : ‖z‖ = 1)
    (ho : U.toContinuousLinearMap.adjoint z = 0) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    {ω : State (joint (Register α) (Fin 2))} (hω : Applies (erasure U z hz p hp) (bellDensity _) ω) :
    ∃ c, Reduced (idleSplit α (Fin 2)).left.pull ω c ∧
      entropy c + Real.log 2 - entropy ω = 2 * p * Real.log 2 := by
  let := choi_finite (Fin 2) α
  let b : State (Register α) := Density.pure z hz
  let D := idleSplit α (Fin 2)
  obtain ⟨σ,a,hσ,ha,h₁,hi⟩ := included_information U
  obtain ⟨τ,hτ,_⟩ := extendedState (prepare Qubit b) (bellDensity (Fin 2))
  obtain ⟨_,_,_,hb,_⟩ := replacement_choi_product _ (prepareReplacement Qubit b) hτ
  have h₀ : b.read (projector U) = 0 := by
    rw [show b = Density.pure z hz from rfl,pureRead]
    change ⟪z,U (U.toContinuousLinearMap.adjoint z)⟫_ℂ = 0
    rw [ho,map_zero,inner_zero_right]
  obtain ⟨c,hc⟩ := channelState D.left ω
  have hc' : Reduced D.left.pull ω c := fun T => (hc T).symm
  have hm := applies_mixture _ _ _ hp (channelMixture_pull _ _ p hp) hω hτ hσ
  refine ⟨c,hc',?_⟩
  rw [flagged_information D hb ha hc' hp hm (projector_star U) h₀ h₁,hi,
    entropy_replacement_choi _ (prepareReplacement Qubit b) hτ,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem withReference_mono {Φ : Pull Qubit K} {r δ ε : ℝ} (h : Page.withReference Φ r δ)
    (hle : δ ≤ ε) : Page.withReference Φ r ε := by
  obtain ⟨Y,Z,J,D,ρ,Λ,σ,m,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨Y,Z,J,D,ρ,Λ,σ,m,h₁,h₂,h₃,h₄,h₅.trans hle⟩

/-- The calibration and the channel approximation may have different errors. -/
theorem peak_read_near (C A : Channel Qubit (Register α)) {δ p q t ε : ℝ}
    (he : ErrorLE C.pull A.pull δ)
    (scores : bellChance A.pull Set.univ = (1+3*p)/4 ∧ bestError A.pull Set.univ = 3*(1-p)/2)
    {ω : State (joint (Register α) (Fin 2))} (hω : Applies A (bellDensity _) ω)
    (info : ∃ b, Reduced (idleSplit α (Fin 2)).left.pull ω b ∧
      entropy b + Real.log 2 - entropy ω = 2 * p * Real.log 2)
    (ht : 0 < t) (hd : δ ≤ 2*t)
    (hscore : δ + 3*|p-q|/2 ≤ ε)
    (href : conditionalModulus 2 t + 2*|p-q| * Real.log 2 ≤ ε) :
    Page.peakRead C.pull q ε := by
  obtain ⟨σ,hσ,_⟩ := extendedState C (bellDensity (Fin 2))
  obtain ⟨b,hb,hi⟩ := info
  have hh := bell_error he hσ hω
  obtain ⟨h₁,h₂⟩ := near_scores _ _ he scores
  have hδ := le_trans (abs_nonneg _) h₂
  refine ⟨?_,?_,withReference_mono (reference_near C hσ hb ht (hh.trans hd) ?_) href⟩
  · rw [abs_le] at h₁ ⊢
    constructor <;> linarith [le_abs_self (p-q),neg_le_abs (p-q),abs_nonneg (p-q)]
  · rw [abs_le] at h₂ ⊢
    constructor <;> linarith [le_abs_self (p-q),neg_le_abs (p-q)]
  · rw [hi,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem erasure_peak_read (C : Channel Qubit (Register α))
    (U : Iso Qubit (Register α)) (z : (Register α).E) (hz : ‖z‖ = 1)
    (ho : U.toContinuousLinearMap.adjoint z = 0) {p q δ t ε : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (he : ErrorLE C.pull (erasure U z hz p hp).pull δ) (ht : 0 < t) (hd : δ ≤ 2*t)
    (hscore : δ + 3*|p-q|/2 ≤ ε)
    (href : conditionalModulus 2 t + 2*|p-q| * Real.log 2 ≤ ε) :
    Page.peakRead C.pull q ε := by
  obtain ⟨ω,hω,_⟩ := extendedState (erasure U z hz p hp) (bellDensity (Fin 2))
  exact peak_read_near C _ he (erasure_scores U z hz ho hp) hω
    (erasure_information U z hz ho hp hω) ht hd hscore href

theorem logicalBit_blank : logicalBit.toContinuousLinearMap.adjoint (ket (0 : Fin 3)) = 0 := by
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).repr.injective
  ext i
  rw [map_zero,PiLp.zero_apply,OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪logicalBit (ket i),ket (0 : Fin 3)⟫_ℂ = 0
  rw [logicalBit_ket,ket_inner,ite_eq_right (Fin.succ_ne_zero i)]

end QG.Scalar.Records
