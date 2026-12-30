import QG.Registration.Exact
import QG.Foundations.Frame

/-! Registration with varying spaces and varying ranks. The frame placement in H
depends only on the limiting family. -/

noncomputable section
open Filter TopologicalSpace
open scoped InnerProductSpace Topology ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace QG.Registration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {E : ι → Type*} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℂ (E a)] {n : ℕ}

theorem gram_embedded_frame (B : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H)
    {G : Matrix (Fin n) (Fin n) ℂ} (h : G.PosSemidef) :
    Matrix.gram ℂ (B ∘ frame G) = G := by
  calc
    _ = Matrix.gram ℂ (frame G) := Matrix.ext fun i j => B.inner_map_map _ _
    _ = G := gram_frame h

theorem placeFrame [CompleteSpace H] [SeparableSpace H]
    (hH : ¬FiniteDimensional ℂ H) (w : Fin n → H) :
    ∃ B : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H, ∀ j, B (frame (Matrix.gram ℂ w) j) = w j := by
  let I := euclideanEmbedding hH n
  obtain ⟨U, hU⟩ := exactRegistration inferInstance inferInstance inferInstance inferInstance
    hH hH n (I ∘ frame (Matrix.gram ℂ w)) w (gram_embedded_frame I (gram_positive w))
  exact ⟨U.toLinearIsometry.comp I, hU⟩

/-- The same placement works for every setting, independently of the rank. -/
theorem placeFamily [CompleteSpace H] [SeparableSpace H]
    [∀ a, CompleteSpace (E a)] [∀ a, SeparableSpace (E a)]
    (hE : ∀ a, ¬FiniteDimensional ℂ (E a)) (v : ∀ a, Fin n → E a)
    (B : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (hH : ¬FiniteDimensional ℂ H) :
    ∃ J : ∀ a, E a ≃ₗᵢ[ℂ] H, ∀ a j, J a (v a j) = B (frame (Matrix.gram ℂ (v a)) j) := by
  apply Classical.axiomOfChoice (r := fun a (J : E a ≃ₗᵢ[ℂ] H) =>
    ∀ j, J (v a j) = B (frame (Matrix.gram ℂ (v a)) j))
  intro a
  exact exactRegistration inferInstance inferInstance inferInstance inferInstance (hE a)
    hH n (v a) _ (gram_embedded_frame B (gram_positive (v a))).symm

/-- Volume I, finite registration identity in the Euclidean coefficient norm. -/
theorem frameDifference (G D : Matrix (Fin n) (Fin n) ℂ)
    (B : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (c : Fin n → ℂ) :
    ‖∑ j, c j • (B (frame G j) - B (frame D j))‖ =
      ‖WithLp.toLp 2 ((CFC.sqrt G - CFC.sqrt D) *ᵥ c)‖ := by
  simp only [← map_sub, ← map_smul, ← map_sum, B.norm_map]
  congr 1
  ext i
  simp [frame, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Column convergence controls the whole closed Euclidean ball, also at n = 0. -/
theorem boundedCoefficients {l : Filter ι} {e : ι → Fin n → H}
    (he : ∀ j, Tendsto (fun a => e a j) l (𝓝 0)) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ c : EuclideanSpace ℂ (Fin n), ‖c‖ ≤ R →
      ‖∑ j, c j • e a j‖ < ε := by
  have hs : Tendsto (fun a => ∑ j, R * ‖e a j‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => (he j).norm.const_mul R)
  filter_upwards [hs.eventually_lt_const hε] with a ha c hc
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ha
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le c j).trans hc) (norm_nonneg _)

theorem registerFamily [CompleteSpace H] [SeparableSpace H]
    [∀ a, CompleteSpace (E a)] [∀ a, SeparableSpace (E a)]
    (hE : ∀ a, ¬FiniteDimensional ℂ (E a)) (hH : ¬FiniteDimensional ℂ H)
    {l : Filter ι} (v : ∀ a, Fin n → E a) (w : Fin n → H)
    (hg : ∀ i j, Tendsto (fun a => ⟪v a i, v a j⟫_ℂ) l (𝓝 ⟪w i, w j⟫_ℂ)) :
    ∃ J : ∀ a, E a ≃ₗᵢ[ℂ] H,
      (∀ j, Tendsto (fun a => J a (v a j)) l (𝓝 (w j))) ∧
      (∀ a (c : Fin n → ℂ), ‖∑ j, c j • (J a (v a j) - w j)‖ =
        ‖WithLp.toLp 2 ((CFC.sqrt (Matrix.gram ℂ (v a)) - CFC.sqrt (Matrix.gram ℂ w)) *ᵥ c)‖) ∧
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ c : EuclideanSpace ℂ (Fin n), ‖c‖ ≤ R →
        ‖∑ j, c j • (J a (v a j) - w j)‖ < ε) := by
  obtain ⟨B, hB⟩ := placeFrame hH w
  obtain ⟨J, hJ⟩ := placeFamily hE v B hH
  have ht (j : Fin n) : Tendsto (fun a => J a (v a j)) l (𝓝 (w j)) := by
    simp_rw [hJ, ← hB j]
    exact (B.continuous.tendsto _).comp
      (tendsto_frame (gram_positive w) (fun a => gram_positive (v a)) hg j)
  refine ⟨J, ht, ?_, boundedCoefficients (e := fun a j => J a (v a j) - w j) ?_⟩
  · intro a c
    simpa only [hB, ← hJ] using frameDifference (Matrix.gram ℂ (v a)) (Matrix.gram ℂ w) B c
  · intro j
    simpa using (ht j).sub_const (w j)

theorem finiteRegistration (E : ι → Type*) [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℂ (E a)] (l : Filter ι) : QG.Targets.FiniteRegistration H E l := by
  intro _ _ _ _ _ hE hH n v w hg ε hε
  obtain ⟨J, ht, _⟩ := registerFamily hE hH v w hg
  have hu : ∀ᶠ a in l, ∀ j, ‖J a (v a j) - w j‖ < ε := by
    apply eventually_all.mpr
    intro j
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (ht j) ε hε
  exact hu.mono fun a ha => ⟨J a, ha⟩

end QG.Registration
