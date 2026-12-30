import QG.Recognition.StateInclusion

/-! The joint state is determined by its reference blocks. Recover all
bounded readings by a limit of finite sections, with arbitrary reference. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open scoped Classical

variable {H K : Hilbert} {R : Type}

def idleAxis (H : Hilbert) (i : R) : H.E →L[ℂ] Idle H R :=
  lp.singleContinuousLinearMap ℂ (fun _ : R => H.E) 2 i

theorem idleAxisAdjoint (i : R) (v : Idle H R) : (idleAxis H i).adjoint v = v i := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left _ _ _

theorem blockSeries (ρ : Density (Idle H R)) (i j : R) (B : Op H) :
    HasSum (fun n => ⟪ρ.vec n i, B (ρ.vec n j)⟫_ℂ) (block ρ i j B) := by
  let T := (idleAxis H i).comp (B.comp (idleAxis H j).adjoint)
  have he (x : Idle H R) : ⟪x, T x⟫_ℂ = ⟪x i, B (x j)⟫_ℂ := by
    rw [show T x = idleAxis H i (B ((idleAxis H j).adjoint x)) from rfl, idleAxisAdjoint]
    exact lp.inner_single_right _ _ _
  simpa only [Density.read, block, he] using readSum ρ T

theorem readBlock (ρ : Density (Idle H R)) (i j : R) (B : Op H) :
    ρ.read ((idleAxis H i).comp (B.comp (idleAxis H j).adjoint)) = block ρ i j B := by
  refine tsum_congr fun n => ?_
  simp only [ContinuousLinearMap.comp_apply, idleAxisAdjoint]
  exact lp.inner_single_right _ _ _

def finitePart (s : Finset R) (x : Idle H R) : Idle H R :=
  ∑ i ∈ s, idleAxis H i (x i)

theorem finitePartBound (s : Finset R) (x : Idle H R) : ‖finitePart s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  have he : finitePart s x i = if i ∈ s then x i else 0 := by
    simp only [finitePart, lp.coeFn_sum, Finset.sum_apply, idleAxis,
      lp.singleContinuousLinearMap_apply, lp.single_apply, Pi.single_apply, Finset.sum_ite_eq]
  rw [he]
  split <;> simp

theorem readSections (ρ : Density (Idle H R)) (T : Idle H R →L[ℂ] Idle H R) :
    Tendsto (fun s : Finset R => ∑ i ∈ s, ∑ j ∈ s,
      block ρ i j ((idleAxis H i).adjoint.comp (T.comp (idleAxis H j)))) atTop (𝓝 (ρ.read T)) := by
  let u (s : Finset R) (n : ℕ) := finitePart s (ρ.vec n)
  have hl (n : ℕ) : Tendsto (fun s => u s n) atTop (𝓝 (ρ.vec n)) :=
    lp.hasSum_single ENNReal.ofNat_ne_top (ρ.vec n)
  have hb (s : Finset R) (n : ℕ) :
      ‖⟪u s n, T (u s n)⟫_ℂ‖ ≤ ‖T‖ * ‖ρ.vec n‖ ^ 2 :=
    (diagonalBound (T := T) le_rfl _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (finitePartBound s (ρ.vec n)) 2) (norm_nonneg _))
  have h := tendsto_tsum_of_dominated_convergence (ρ.trace_one.summable.mul_left ‖T‖)
    (fun n => (hl n).inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp (hl n)))
    (Eventually.of_forall hb)
  apply h.congr
  intro s
  have hs := hasSum_sum (s := s) fun i _ => hasSum_sum (s := s) fun j _ =>
    blockSeries ρ i j ((idleAxis H i).adjoint.comp (T.comp (idleAxis H j)))
  simp only [u, finitePart, Function.comp_apply, map_sum, sum_inner]
  simpa only [inner_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] using hs.tsum_eq

theorem sameReadings {ρ σ : Density (Idle H R)} :
    (∀ i j T, block ρ i j T = block σ i j T) ↔ ∀ T, ρ.read T = σ.read T := by
  constructor
  · intro hb T
    apply tendsto_nhds_unique _ (readSections σ T)
    simpa only [hb] using readSections ρ T
  intro h i j T
  rw [← readBlock, ← readBlock, h]

theorem includedIffRead (J : Iso H K) (ρ : Density (Idle H R)) (σ : Density (Idle K R)) :
    Included J ρ σ ↔ ∀ T : Idle K R →L[ℂ] Idle K R,
      σ.read T = ρ.read ((amplify R J.toContinuousLinearMap).adjoint.comp
        (T.comp (amplify R J.toContinuousLinearMap))) := by
  simp_rw [← pushReading J ρ]
  rw [← sameReadings]
  have hi : Included J ρ (includeDensity J ρ) := includeBlocks J ρ
  unfold Included at hi ⊢
  simp only [hi]

theorem includedLimitIff {hbar : ℝ} (A : Arrays hbar) (C : Continuum hbar)
    (J : Identifications A C) (ρ : ∀ i, Density (Idle (A.H i) R)) (σ : Density (Idle C.H R)) :
    IncludedLimit A C J ρ σ ↔
      Tendsto (fun i => predual (includeDensity (J i) (ρ i)) σ) A.grid.tail (𝓝 0) := by
  refine ⟨?_, fun h => ⟨_, fun i => includeBlocks (J i) (ρ i), h⟩⟩
  rintro ⟨τ, hi, hl⟩
  apply hl.congr
  intro i
  have hr : ∀ T, (τ i).read T = (includeDensity (J i) (ρ i)).read T :=
    sameReadings.mp fun a b T => ((hi i) a b T).trans ((includeBlocks (J i) (ρ i)) a b T).symm
  simp only [predual, hr]

end QG.Recognition
