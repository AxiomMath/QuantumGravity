import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeSpin
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCosinePair

/-! Exact physical amplitude pairings for the half-open cube modes. -/

noncomputable section

open Set MeasureTheory Metric
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson

open private wickVertexCubeMode_core from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode

/-- Distinct physical cells give a zero pairing, independent of their
individual frame patches and mode labels. -/
theorem wickVertexCubeMode_pair_disjoint (P Q : WickVertexFramePatch)
    (s t s' t' : ℝ) (i i' : Axis → ℤ)
    (hd : Disjoint (wickVertexHalfOpenCube (s * t) i) (wickVertexHalfOpenCube (s' * t') i'))
    (b b' : Option Bool) (n n' : Axis → ℕ) :
    pairAmp (wickVertexCubeMode P s t i b n) (wickVertexCubeMode Q s' t' i' b' n') = 0 := by
  unfold pairAmp
  rw [← integral_zero (α := Space3) (G := ℂ) (μ := volume)]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i
  · have hk' : k ∉ wickVertexHalfOpenCube (s' * t') i' := fun h => Set.disjoint_left.mp hd hk h
    simp [wickVertexCubeMode, hk', indicator_of_notMem]
  · simp [wickVertexCubeMode, hk, indicator_of_notMem]

/-- On the same physical cell, the spin and cosine indices are both
orthonormal for the exact one-particle pairing. -/
theorem wickVertexCubeMode_pair (P : WickVertexFramePatch) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (i : Axis → ℤ) (hP : wickVertexClosedCube t i ⊆ ball P.center P.bump.rIn)
    (b b' : Option Bool) (n n' : Axis → ℕ) :
    pairAmp (wickVertexCubeMode P s t i b n) (wickVertexCubeMode P s t i b' n') =
      if (b, n) = (b', n') then 1 else 0 := by
  let E := wickVertexHalfOpenCube (s * t) i
  let z (d : Axis → ℕ) (k : Space3) :=
    relativeEntry_wickShell_normalizedMode (fun _ : Axis => s * t) d (fun a => k a / (s * t) - i a)
  let f (k : Space3) := conj (z n k) * z n' k * (if b = b' then 1 else 0)
  have hInt : pairAmp (wickVertexCubeMode P s t i b n) (wickVertexCubeMode P s t i b' n') =
      ∫ k in E, f k := by
    rw [pairAmp, ← integral_indicator (wickVertexHalfOpenCube_measurable (s * t) i)]
    apply integral_congr_ae
    apply ae_of_all
    intro k
    by_cases hk : k ∈ E
    · have hk' := ball_subset_closedBall (hP (wickVertexCubeMode_core hs hk))
      rw [indicator_of_mem hk]
      have hcell : k ∈ wickVertexHalfOpenCube (s * t) i := hk
      simp only [wickVertexCubeMode, indicator_of_mem hcell, Pi.smul_apply, smul_eq_mul, map_mul]
      change (∑ a, (conj (z n k) * conj (wickVertexCubePatchFibre P b (s⁻¹ • k) a)) *
        (z n' k * wickVertexCubePatchFibre P b' (s⁻¹ • k) a)) = f k
      calc
        _ = (conj (z n k) * z n' k) *
            (∑ a, conj (wickVertexCubePatchFibre P b (s⁻¹ • k) a) *
              wickVertexCubePatchFibre P b' (s⁻¹ • k) a) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by rw [wickVertexCubePatchFibre_pair P hk']
    · rw [indicator_of_notMem hk]
      have hcell : k ∉ wickVertexHalfOpenCube (s * t) i := hk
      simp only [wickVertexCubeMode, indicator_of_notMem hcell, Pi.zero_apply, map_zero, mul_zero,
        Finset.sum_const_zero]
  rw [hInt]
  by_cases hb : b = b'
  · subst b'
    simpa [f, E, z] using wickVertexCubeNormalizedMode_pair (mul_pos hs ht) i n n'
  · simp [f, hb]

end QG.Scalar.Fields
