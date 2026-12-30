import QG.Scalar.BlackHoles.Records.Memory.PeakRead

/-! Quantitative privacy and recovery with the Bell information on each actual output. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open ScalarModel BH Witness Recognition

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- Transfer a numerical information calculation on the comparison channel
to the physical channel. Only the size of the reference enters the loss. -/
theorem reference_transfer {C A : Channel Qubit (Register α)} {δ t r ε : ℝ}
    (he : ErrorLE C.pull A.pull δ) (ht : 0 < t) (hd : δ ≤ 2*t)
    {ω : State (joint (Register α) (Fin 2))} (hω : Applies A (bellDensity _) ω)
    {b : State (Register α)} (hb : Reduced (idleSplit α (Fin 2)).left.pull ω b)
    (hr : |entropy b + Real.log 2 - entropy ω - r| ≤ ε) :
    Page.withReference C.pull r (conditionalModulus 2 t + ε) := by
  obtain ⟨σ,hσ,_⟩ := extendedState C (bellDensity (Fin 2))
  exact reference_near C hσ hb ht ((bell_error he hσ hω).trans hd) hr

theorem early_read {C A : Channel Qubit (Register α)} {δ t u early ε : ℝ}
    (he : ErrorLE C.pull A.pull δ) (ht : 0 < t) (hd : δ ≤ 2*t)
    (b : State (Register α)) {σ ω : State (joint (Register α) (Fin 2))}
    (hσ : Applies A (bellDensity (Fin 2)) σ)
    (hω : Applies (prepare Qubit b) (bellDensity (Fin 2)) ω)
    (hu : 0 < u) (hnear : predual σ ω ≤ 2*u) (hpriv : δ + 2 * predual σ ω ≤ early)
    (href : conditionalModulus 2 t + conditionalModulus 2 u ≤ ε) :
    PrivateLE C.pull early ∧ Page.withReference C.pull 0 ε := by
  have hp := prepareReplacement Qubit b
  obtain ⟨_,_,_,hb,_⟩ := replacement_choi_product _ hp hω
  obtain ⟨a,ha⟩ := channelState (idleSplit α (Fin 2)).left σ
  have ha' : Reduced (idleSplit α (Fin 2)).left.pull σ a := fun T => (ha T).symm
  let := choi_finite (Fin 2) α
  have hc := conditional_continuity _ ha' hb hu hnear
  change _ ≤ conditionalModulus (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) u at hc
  rw [finrank_euclideanSpace,Fintype.card_fin,entropy_replacement_choi _ hp hω,
    Fintype.card_fin,Nat.cast_ofNat] at hc
  obtain ⟨D,hD,hp'⟩ := privacy_transfer he (private_reference A b hσ hω hu hnear).1
  refine ⟨⟨D,hD,hp'.trans hpriv⟩,withReference_mono (reference_transfer he ht hd hσ ha' ?_) href⟩
  rw [abs_le] at hc ⊢
  constructor <;> linarith

/-- Decouple the complement before perturbing the observed channel. In particular
the operational error δ is added outside the purification square root. -/
theorem late_read (J : Split (Register α) (Register β) (Register γ))
    (V : Iso Qubit (Register γ)) {C : Channel Qubit (Register α)} {δ t u late ε : ℝ}
    (he : ErrorLE C.pull (process J.left V).pull δ) (ht : 0 < t) (hd : δ ≤ 2*t)
    (b : State (Register β)) {σ ω : State (joint (Register β) (Fin 2))}
    (hσ : Applies (process J.right V) (bellDensity (Fin 2)) σ)
    (hω : Applies (prepare Qubit b) (bellDensity (Fin 2)) ω)
    (hu : 0 < u) (hnear : predual σ ω ≤ 2*u)
    (hrec : δ + 2 * Real.sqrt (2 * predual σ ω) ≤ late)
    (href : conditionalModulus 2 t + conditionalModulus 2 u ≤ ε) :
    CanDecode C.pull late ∧ Page.withReference C.pull (2*Real.log 2) ε := by
  let := choi_finite (Fin 2) β
  obtain ⟨τ,hτ,_⟩ := extendedState (process J.left V) (bellDensity (Fin 2))
  obtain ⟨a,c,ha,hc,hea,hec⟩ := complementary_choi_entropies J V hτ hσ
  have hp := prepareReplacement Qubit b
  obtain ⟨_,_,_,hb,_⟩ := replacement_choi_product _ hp hω
  have hi := conditional_continuity _ hc hb hu hnear
  change _ ≤ conditionalModulus (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) u at hi
  rw [finrank_euclideanSpace,Fintype.card_fin,entropy_replacement_choi _ hp hω,
    Fintype.card_fin,Nat.cast_ofNat] at hi
  have hdecoder := finiteDecode J V b hσ hω Set.univ
  rw [Nat.cast_ofNat] at hdecoder
  obtain ⟨hC,D,X,Y,hXY,herr⟩ := decode_transfer he hdecoder
  refine ⟨⟨hC,D,X,Y,hXY,herr.trans hrec⟩,
    withReference_mono (reference_transfer he ht hd hτ ha ?_) href⟩
  rw [abs_le] at hi ⊢
  constructor <;> linarith

end QG.Scalar.Records
