import QG.Geometry.Hamiltonian.UnitMultiplier

/-! Independent symmetric tensor variables, scalar variables and potentials for the local
variational identities of Volume I. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

private def symTensor (n d : ℕ) : SobSlice n d →L[ℝ] SobSlice n d :=
  let q := ContinuousLinearMap.fst ℝ (SobMatrix n d) (Sob n d)
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (max i j) ∘L ContinuousLinearMap.proj (min i j) ∘L q).prod
      (ContinuousLinearMap.snd ℝ _ _)

/-- Fill both tensor slots from the upper triangles, leaving the
two scalar slots and the independent potentials free. -/
def symData (s : ℕ) : FreeData s →L[ℝ] FreeData s :=
  (symTensor (s+3) 0).prodMap (symTensor (s+2) 1)

theorem symData_fixed {s : ℕ} (Z : FreeData s)
    (hq : ∀ i j, Z.1.1 i j = Z.1.1 j i) (hp : ∀ i j, Z.2.1 i j = Z.2.1 j i) :
    symData s Z = Z := by
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · funext i j
    change Z.1.1 (min i j) (max i j) = Z.1.1 i j
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, hq]
  · funext i j
    change Z.2.1 (min i j) (max i j) = Z.2.1 i j
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, hp]

theorem symmetric_state (c : Constants) {s : ℕ} (Z : FreeData s) (p : Potentials) :
    Symmetric c (readData (symData s Z)) p := by
  have he (i j : Axis) : kr i j = kr j i := by simp [kr, eq_comm]
  have hz (i j : Axis) :
      (symData s Z).1.1 i j = (symData s Z).1.1 j i ∧
      (symData s Z).2.1 i j = (symData s Z).2.1 j i := by
    change Z.1.1 (min i j) (max i j) = Z.1.1 (min j i) (max j i) ∧
      Z.2.1 (min i j) (max i j) = Z.2.1 (min j i) (max j i)
    rw [min_comm i j, max_comm i j]
    exact ⟨rfl, rfl⟩
  constructor
  · intro x
    exact Matrix.IsSymm.ext fun i j => by
      simp only [Fields.metric, Matrix.of_apply, readData, (hz i j).1, he i j]
  · intro x
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [Fields.momentum, Matrix.of_apply, readData, (hz i j).2, he i j]
    ring

def IndependentVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (c : Constants) (L : E →L[ℝ] FreeData s) : Prop :=
  let z := fun y : E × Unknown s => readData (L y.1)
  let p := fun y : E × Unknown s => readPotential y.2
  ∀ᶠ y in 𝓝 (0 : E × Unknown s), ∀ u : Unknown s,
    LocalAt c z p (readPotential u) y ∧ FrozenAt c z p (readPotential u) y

theorem linear_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (c : Constants) (L : E →L[ℝ] FreeData s)
    (hs : ∀ y p, Symmetric c (readData (L y)) p) : IndependentVariation c L := by
  let Z := L ∘L ContinuousLinearMap.fst ℝ E (Unknown s)
  exact all_multipliers (c := c) (Z := Z) (P := Prod.snd) (map_zero Z) rfl
    (Z.analyticAt _) analyticAt_snd (.of_forall fun y => hs y.1 (readPotential y.2))

theorem ambient_variation (c : Constants) (s : ℕ) :
    IndependentVariation c (symData s) :=
  linear_variation c (symData s) (symmetric_state c)

end QG.Geometry.Hamiltonian
