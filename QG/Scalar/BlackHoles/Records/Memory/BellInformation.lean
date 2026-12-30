import QG.Scalar.BlackHoles.Records.Memory.Conditional
import QG.Scalar.BlackHoles.Records.Memory.ProductEntropy
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Reference measurements on the Choi carrier, with a uniform modulus across all cuts. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open ScalarModel BH Witness Recognition

variable {α : Type} [Fintype α] {H K L : Hilbert}

theorem reference_read (A : Channel Qubit (Register α))
    {σ : State (joint (Register α) (Fin 2))} (hσ : Applies A (bellDensity (Fin 2)) σ)
    {a : State (Register α)} (ha : Reduced (idleSplit α (Fin 2)).left.pull σ a) :
    InformationRead (idleSplit α (Fin 2)) σ (entropy a + Real.log 2 - entropy σ) := by
  let := choi_finite (Fin 2) α
  obtain ⟨r,hr,hm⟩ := bellDensity_right_marginal (Fin 2)
  have hr' : Reduced (idleSplit α (Fin 2)).right.pull σ r :=
    fun Y => (hr Y).trans (applies_idle_right A hσ Y).symm
  refine ⟨a,r,_,_,_,ha,hr',finiteEntropy a,finiteEntropy r,finiteEntropy σ,?_⟩
  rw [entropy_maximallyMixed hm, Fintype.card_fin, Nat.cast_ofNat]

theorem reference_near (A : Channel Qubit (Register α))
    {σ : State (joint (Register α) (Fin 2))} (hσ : Applies A (bellDensity (Fin 2)) σ)
    {ω : State (joint (Register α) (Fin 2))} {b : State (Register α)}
    (hb : Reduced (idleSplit α (Fin 2)).left.pull ω b)
    {t r ε : ℝ} (ht : 0 < t) (hd : predual σ ω ≤ 2*t)
    (hr : |entropy b + Real.log 2 - entropy ω - r| ≤ ε) :
    Page.withReference A.pull r (conditionalModulus 2 t + ε) := by
  let := choi_finite (Fin 2) α
  let D := idleSplit α (Fin 2)
  obtain ⟨a,ha⟩ := channelState D.left σ
  have ha' : Reduced D.left.pull σ a := fun T => (ha T).symm
  have hc := conditional_continuity D ha' hb ht hd
  change _ ≤ conditionalModulus (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) t at hc
  rw [finrank_euclideanSpace, Fintype.card_fin] at hc
  refine ⟨_,_,idleSplit (Fin 2) (Fin 2),D,bellDensity (Fin 2),extendChannel (Fin 2) A,σ,_,
    bellState_idle _,productAction_idle A,(appliesIffRead A _ _).mp hσ,reference_read A hσ ha',?_⟩
  rw [abs_le] at hc hr ⊢
  constructor <;> linarith

/-- Complete privacy and vanishing Bell information from the *same* replacement test. -/
theorem private_reference (A : Channel Qubit (Register α)) (b : State (Register α))
    {σ ω : State (joint (Register α) (Fin 2))} (hσ : Applies A (bellDensity (Fin 2)) σ)
    (hω : Applies (prepare Qubit b) (bellDensity (Fin 2)) ω)
    {t : ℝ} (ht : 0 < t) (hd : predual σ ω ≤ 2*t) :
    PrivateLE A.pull (2 * predual σ ω) ∧
      Page.withReference A.pull 0 (conditionalModulus 2 t) := by
  have hp := prepareReplacement Qubit b
  obtain ⟨r,hprod,hm,hb,_⟩ := replacement_choi_product _ hp hω
  refine ⟨by simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    choi_private A b hσ hω Set.univ,?_⟩
  rw [← add_zero (conditionalModulus 2 t)]
  apply reference_near A hσ hb ht hd
  rw [entropy_product _ hprod,entropy_maximallyMixed hm,Fintype.card_fin,Nat.cast_ofNat]
  simp

/-- For a pure tripartite state, the two complementary information readings
sum to twice the reference entropy. -/
theorem complementary_information [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    [FiniteDimensional ℂ L.E] {M N W : Hilbert}
    [FiniteDimensional ℂ M.E] [FiniteDimensional ℂ N.E]
    (J : Split H L M) (D : Split K L N) (X : Split M K W) (Y : Split H N W)
    {ρ : State W} (hρ : Pure ρ)
    {a : State H} {b : State K} {u : State M} {v : State N}
    (hu : Reduced X.left.pull ρ u) (hb : Reduced X.right.pull ρ b)
    (ha : Reduced Y.left.pull ρ a) (hv : Reduced Y.right.pull ρ v)
    (hu' : Reduced J.left.pull u a) (hv' : Reduced D.left.pull v b)
    {r : State L} (hr : Reduced J.right.pull u r) (hr' : Reduced D.right.pull v r) :
    ∃ i j, InformationRead J u i ∧ InformationRead D v j ∧ i+j = 2*entropy r := by
  refine ⟨_,_,⟨a,r,_,_,_,hu',hr,finiteEntropy a,finiteEntropy r,finiteEntropy u,rfl⟩,
    ⟨b,r,_,_,_,hv',hr',finiteEntropy b,finiteEntropy r,finiteEntropy v,rfl⟩,?_⟩
  rw [pure_entropy_eq X hρ hu hb,pure_entropy_eq Y hρ ha hv]
  ring

end QG.Scalar.Records
