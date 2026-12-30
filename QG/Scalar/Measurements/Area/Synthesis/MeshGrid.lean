import QG.Scalar.Measurements.Area.Synthesis.MeshMono
import Mathlib.MeasureTheory.Function.Floor

/-! A finite measurable mesh in the exterior centre coordinates. -/

noncomputable section

open MeasureTheory Set Finset

namespace QG.Scalar.Measurements.Area.Synthesis

/-- Each coordinate of the mesh is an integer between `-N` and `N`. -/
abbrev MeshCoordinate (N : ℕ) := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))

def meshRound (N : ℕ) (ρ z : ℝ) : MeshCoordinate N :=
  ⟨max (-(N : ℤ)) (min (N : ℤ) ⌊z / ρ⌋), Finset.mem_Icc.mpr
    ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩⟩

def meshPoint {ι : Type*} {N : ℕ} (ρ : ℝ) (j : ι → MeshCoordinate N) (i : ι) : ℝ :=
  ρ * (j i : ℤ)

def meshCell {ι Ω : Type*} (N : ℕ) (ρ : ℝ) (a : Ω → ι → ℝ)
    (j : ι → MeshCoordinate N) : Set Ω :=
  {y | ∀ i, meshRound N ρ (a y i) = j i}

theorem meshCell_measurable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (N : ℕ) (ρ : ℝ) {a : Ω → ι → ℝ} (ha : ∀ i, Measurable fun y => a y i)
    (j : ι → MeshCoordinate N) : MeasurableSet (meshCell N ρ a j) := by
  have hset : meshCell N ρ a j =
      ⋂ i, {y | max (-(N : ℤ)) (min (N : ℤ) ⌊a y i / ρ⌋) = (j i : ℤ)} := by
    ext y
    simp only [meshCell, mem_ofPred_eq, mem_iInter]
    exact forall_congr' fun i => Subtype.ext_iff
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_eq_fun (measurable_const.max
    (measurable_const.min (Int.measurable_floor.comp ((ha i).div_const ρ)))) measurable_const

theorem meshCell_disjoint {ι Ω : Type*} (N : ℕ) (ρ : ℝ) (a : Ω → ι → ℝ) :
    Pairwise (fun i j => Disjoint (meshCell N ρ a i) (meshCell N ρ a j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  exact hij (funext fun k => (hi k).symm.trans (hj k))

theorem meshCell_cover {ι Ω : Type*} (N : ℕ) (ρ : ℝ) (a : Ω → ι → ℝ) (y : Ω) :
    ∃ j, y ∈ meshCell N ρ a j :=
  ⟨fun i => meshRound N ρ (a y i), fun _ => rfl⟩

theorem meshCoordinate_card (N : ℕ) : Fintype.card (MeshCoordinate N) = 2 * N + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

theorem mesh_card (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Fintype.card (ι → MeshCoordinate N) = (2 * N + 1) ^ Fintype.card ι := by
  classical
  rw [Fintype.card_fun, meshCoordinate_card]

theorem meshPoint_bound {ι : Type*} {N : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (j : ι → MeshCoordinate N) (i : ι) :
    |meshPoint ρ j i| ≤ ρ * N := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (j i).2
  have hl : -(N : ℝ) ≤ ((j i : ℤ) : ℝ) := by exact_mod_cast h₁
  have hu : ((j i : ℤ) : ℝ) ≤ N := by exact_mod_cast h₂
  rw [meshPoint, abs_mul, abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl, hu⟩) hρ

/-- On the clipping box the deterministic point in a cell differs from its
random centre by at most one grid spacing in each coordinate. -/
theorem meshCell_error {ι Ω : Type*} {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {a : Ω → ι → ℝ} {j : ι → MeshCoordinate N} {y : Ω}
    (hy : y ∈ meshCell N ρ a j) (i : ι) (hCut : |a y i| ≤ ρ * N) :
    |meshPoint ρ j i - a y i| ≤ ρ := by
  let z := a y i / ρ
  have hCut' := abs_le.mp hCut
  have hlow : ((-(N : ℤ)) : ℝ) ≤ z := by
    push_cast
    exact (le_div_iff₀ hρ).2 (by linarith only [hCut'.1])
  have hhigh : z ≤ ((N : ℤ) : ℝ) := by
    push_cast
    exact (div_le_iff₀ hρ).2 (by linarith only [hCut'.2])
  have hlow' : -(N : ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by simpa only [Int.cast_neg] using hlow)
  have hhigh' : ⌊z⌋ ≤ (N : ℤ) := by
    exact_mod_cast (Int.floor_le z).trans hhigh
  have hj := congrArg Subtype.val (hy i)
  change max (-(N : ℤ)) (min (N : ℤ) ⌊z⌋) = (j i : ℤ) at hj
  rw [min_eq_right hhigh', max_eq_right hlow'] at hj
  have hsub := Int.sub_one_lt_floor z
  have hle := Int.floor_le z
  have hz : ρ * z = a y i := by
    dsimp [z]
    field_simp
  rw [meshPoint, ← hj, ← hz, ← mul_sub, abs_mul, abs_of_pos hρ]
  refine (mul_le_mul_of_nonneg_left (show |(⌊z⌋ : ℤ) - z| ≤ 1 from ?_) hρ.le).trans_eq (mul_one _)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hsub]
  · linarith only [hle]

end QG.Scalar.Measurements.Area.Synthesis
