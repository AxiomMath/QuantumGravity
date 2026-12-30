import QG.Scalar.BlackHoles.Records.Memory.Optima
import QG.Scalar.BlackHoles.Records.Memory.Reference
import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Witness.Processing

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

theorem pure_includeDensity {H K : Hilbert} {ι : Type} [Countable ι]
    (V : Iso H K) {ρ : State (joint H ι)} (hρ : Pure ρ) :
    Pure (H := joint K ι) (includeDensity V ρ) := by
  obtain ⟨u, hu, hread⟩ := hρ
  let W := amplify ι V.toContinuousLinearMap
  have hn (i : ι) : ‖W u i‖ = ‖u i‖ := V.norm_map (u i)
  have hW : ‖W u‖ = ‖u‖ := le_antisymm
    (lp.norm_mono (by norm_num) fun i => (hn i).le)
    (lp.norm_mono (by norm_num) fun i => (hn i).ge)
  refine ⟨W u, hW.trans hu, fun T => ?_⟩
  rw [pushReading, hread]
  change ⟪u, W.adjoint (T (W u))⟫_ℂ = ⟪W u, T (W u)⟫_ℂ
  exact ContinuousLinearMap.adjoint_inner_right W u (T (W u))

private theorem unitBlock_idleAxis {K : Hilbert} {ι : Type} (i j k : ι) (T : Op K) (x : K.E) :
    unitBlock i j T (idleAxis K k x) = if j = k then idleAxis K i (T x) else 0 := by
  rw [unitBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, idleAxisAdjoint]
  change idleAxis K i (T ((lp.single (E := fun _ : ι => K.E) 2 k x) j)) = _
  rw [lp.single_apply, Pi.single_apply]
  split <;> simp

variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

private theorem reassociate_right_unitBlock
    (J : Split (Register α) (Register β) (Register γ))
    (C : Split (Register α) (joint (Register β) ι) (joint (Register γ) ι))
    (hC : ∀ x y z, C.pair x ((idleSplit β ι).pair y z) =
      (idleSplit γ ι).pair (J.pair x y) z) (i j : ι) (T : Op (Register β)) :
    C.right.pull (unitBlock i j T) = unitBlock i j (J.right.pull T) := by
  have hpair (k : ι) (x : (Register α).E) (y : (Register β).E) :
      C.pair x (idleAxis (Register β) k y) = idleAxis (Register γ) k (J.pair x y) := by
    simpa only [idleSplit_pair_ket] using hC x y (ket k)
  let e := idleProductBasis ι
    (productBasis J (EuclideanSpace.basisFun α ℂ) (EuclideanSpace.basisFun β ℂ))
  have ht : Total e := by
    apply (totalSpan _).mpr
    change Dense (Submodule.span ℂ (Set.range e.toBasis) : Set (joint (Register γ) ι).E)
    rw [Module.Basis.span_eq]
    exact dense_univ
  apply onTotal ht
  rintro ⟨k, a, b⟩
  simp only [e, idleProductBasis_apply]
  rw [productBasis_apply]
  conv_lhs => rw [← hpair, C.second]
  rw [unitBlock_idleAxis i j k T, unitBlock_idleAxis i j k (J.right.pull T)]
  by_cases h : j = k
  · simp only [h, ite_true]
    rw [hpair, J.second]
  · simp only [h, ite_false]
    exact map_zero (pairWith (swapLegs C) (EuclideanSpace.basisFun α ℂ a))

private theorem reduced_reassociated_choi
    (J : Split (Register α) (Register β) (Register γ)) (V : Iso Qubit (Register γ))
    (C : Split (Register α) (joint (Register β) (Fin 2)) (joint (Register γ) (Fin 2)))
    (hC : ∀ x y z, C.pair x ((idleSplit β (Fin 2)).pair y z) =
      (idleSplit γ (Fin 2)).pair (J.pair x y) z)
    {ω : State (joint (Register β) (Fin 2))} (hω : Applies (process J.right V) (bellDensity _) ω) :
    Reduced C.right.pull (includeDensity V (bellDensity (Fin 2))) ω := by
  let ρ := includeDensity V (bellDensity (Fin 2))
  have hω' : Applies J.right ρ ω := by
    intro i j T
    rw [includeBlocks]
    exact hω i j T
  obtain ⟨τ, hτ⟩ := channelState C.right ρ
  have hτ' : Applies J.right ρ τ := by
    intro i j T
    calc
      block τ i j T = τ.read (unitBlock i j T) := (readBlock τ i j T).symm
      _ = ρ.read (C.right.pull (unitBlock i j T)) := (hτ _).symm
      _ = ρ.read (unitBlock i j (J.right.pull T)) := by rw [reassociate_right_unitBlock J C hC]
      _ = block ρ i j (J.right.pull T) := readBlock ρ i j _
  have hs := sameReadings.mp (fun i j T => (hω' i j T).trans (hτ' i j T).symm)
  exact fun T => (hs T).trans (hτ T).symm

omit [Fintype ι] in
/-- Each output marginal has the entropy of the other output together with the Bell reference. -/
theorem complementary_choi_entropies
    (J : Split (Register α) (Register β) (Register γ)) (V : Iso Qubit (Register γ))
    {σ : State (joint (Register α) (Fin 2))} {ω : State (joint (Register β) (Fin 2))}
    (hσ : Applies (process J.left V) (bellDensity (Fin 2)) σ)
    (hω : Applies (process J.right V) (bellDensity (Fin 2)) ω) :
    ∃ a b, Reduced (idleSplit α (Fin 2)).left.pull σ a ∧ Reduced (idleSplit β (Fin 2)).left.pull ω b ∧
      entropy a = entropy ω ∧ entropy b = entropy σ := by
  let A := idleSplit α (Fin 2)
  let B := idleSplit β (Fin 2)
  let Q := idleSplit γ (Fin 2)
  let ρ := includeDensity V (bellDensity (Fin 2))
  have hbell : Pure (H := joint Qubit (Fin 2)) (bellDensity (Fin 2)) :=
    ⟨bellVector (Fin 2), qubitBell_norm, pureRead _ qubitBell_norm⟩
  have hρ : Pure (H := joint (Register γ) (Fin 2)) ρ := pure_includeDensity V hbell
  obtain ⟨C, hC, hCL, hCR, _⟩ := reassociateSplit_exists J Q B
  obtain ⟨D, hD, hDL, hDR, _⟩ := reassociateSplit_exists (swapLegs J) Q A
  have hω' : Reduced C.right.pull ρ ω := reduced_reassociated_choi J V C hC hω
  have hσ' : Reduced D.right.pull ρ σ := reduced_reassociated_choi (swapLegs J) V D hD hσ
  obtain ⟨a, ha⟩ := channelState A.left σ
  obtain ⟨b, hb⟩ := channelState B.left ω
  have ha' : Reduced C.left.pull ρ a := fun T => by
    rw [← ha T, hσ' _, hDR, hCL]
    rfl
  have hb' : Reduced D.left.pull ρ b := fun T => by
    rw [← hb T, hω' _, hCR, hDL]
    rfl
  let := choi_finite (Fin 2) α
  let := choi_finite (Fin 2) β
  exact ⟨a, b, fun T => (ha T).symm, fun T => (hb T).symm,
    pure_entropy_eq C hρ ha' hω', pure_entropy_eq D hρ hb' hσ'⟩

end QG.Scalar.Records
