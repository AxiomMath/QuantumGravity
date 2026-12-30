import QG.Scalar.Measurements.Stations.Writing.StationNuclearFactor

/-! Weighted amplitude probes for the exact finite nuclear expansion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private faceOneBodyOfAmp_rep faceOneBody_pair from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false
set_option maxHeartbeats 800000

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

/-- The finite nuclear expansion of the weighted low-momentum truncation
can be realized by amplitude probes with reciprocal real scaling on the two legs. -/
theorem stationNuclearProbe_exists {c : Constants} {N : Submodule ℝ FaceOneBody}
    {K : ℝ} {m : ℕ} {R t : ℝ} {ι : Type} [Finite ι]
    (h : StationRealNuclear c N K m) (hK : 0 ≤ K) (hR : 0 < R) (ht : 0 < t)
    (f : ι → Amp) (hf : ∀ i, Amplitude (f i))
    (hN : ∀ i, faceOneBodyOfAmp (f i) (hf i) ∈ N) :
    let W (k : Space3) := 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
    let B := K * (1 + R) ^ m + 1
    ∃ (n : ℕ) (g : Fin n → Amp) (u : Fin n → FaceOneBody),
      (∀ j, Amplitude (g j)) ∧ (∀ j, Amplitude (weightAmp W (g j))) ∧
      Real.sqrt (∑ j, (normAmp (weightAmp W (g j))) ^ 2) ≤ t * K * Real.sqrt B ∧
      Real.sqrt (∑ j, ‖u j‖ ^ 2) ≤ t⁻¹ * Real.sqrt B ∧
      ∀ i, frameRep (∑ j, (pairAmp (g j) (f i)).re • u j : FaceOneBody) =ᵐ[volume]
        {k : Space3 | c.hbar * ‖k‖ ≤ R}.indicator (weightAmp W (f i)) := by
  intro W B
  let x (i : ι) : N := ⟨faceOneBodyOfAmp (f i) (hf i), hN i⟩
  have hCut := h
  obtain ⟨_, _, _, hCut⟩ := hCut
  obtain ⟨T, _, hRep, hSeries⟩ := hCut R hR
  obtain ⟨n, g₀, u₀, hg₀, hu₀, hExpand⟩ := stationNuclearFactor_exists hSeries x
  let g (j : Fin n) : Amp := frameRep ((t • g₀ j : N) : FaceOneBody)
  let u (j : Fin n) : FaceOneBody := t⁻¹ • u₀ j
  have hgW (j : Fin n) :
      Amplitude (weightAmp W (g j)) ∧ normAmp (weightAmp W (g j)) ≤ (t * K) * ‖g₀ j‖ := by
    obtain ⟨ha, hn⟩ := h.weight (t • g₀ j)
    refine ⟨ha, hn.trans_eq ?_⟩
    have hs : ‖t • g₀ j‖ = t * ‖g₀ j‖ :=
      @norm_smul_of_nonneg N _ (faceOneBodySubmoduleNormed N) t ht.le (g₀ j)
    rw [hs, ← mul_assoc, mul_comm K t]
  refine ⟨n, g, u, fun j => faceOneBodyBand_valid _, fun j => (hgW j).1, ?_, ?_, ?_⟩
  · have hbudget : (∑ j, (normAmp (weightAmp W (g j))) ^ 2) ≤ (t * K) ^ 2 * B := calc
      _ ≤ ∑ j, ((t * K) * ‖g₀ j‖) ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgW j).2 _
      _ = (t * K) ^ 2 * ∑ j, ‖g₀ j‖ ^ 2 := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hg₀ (sq_nonneg _)
    calc
      _ ≤ Real.sqrt ((t * K) ^ 2 * B) := Real.sqrt_le_sqrt hbudget
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg ht.le hK)]
  · have hti : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
    have hs (j : Fin n) : ‖u j‖ = t⁻¹ * ‖u₀ j‖ :=
      @norm_smul_of_nonneg FaceOneBody _ faceOneBodyRealNormed t⁻¹ hti (u₀ j)
    simp only [hs, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hti]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu₀) hti
  · intro i
    have hPair (j : Fin n) : (pairAmp (g j) (f i)).re = t * ⟪g₀ j, x i⟫_ℝ := by
      have hComplex : ⟪((t • g₀ j : N) : FaceOneBody), (x i : FaceOneBody)⟫_ℂ =
          pairAmp (g j) (f i) := by
        rw [faceOneBody_pair]
        exact realFrame_pair_congr EventuallyEq.rfl (faceOneBodyOfAmp_rep (f i) (hf i))
      calc
        _ = ⟪t • g₀ j, x i⟫_ℝ := (congrArg Complex.re hComplex).symm
        _ = _ := @real_inner_smul_left N _ (faceOneBodySubmoduleInner N) (g₀ j) (x i) t
    have hExact : (∑ j, (pairAmp (g j) (f i)).re • u j : FaceOneBody) = T (x i) := calc
      _ = ∑ j, ⟪g₀ j, x i⟫_ℝ • u₀ j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [hPair, u, smul_smul]
        rw [mul_right_comm t, mul_inv_cancel₀ ht.ne', one_mul]
      _ = _ := (hExpand i).symm
    rw [hExact]
    apply (hRep (x i)).trans
    filter_upwards [faceOneBodyOfAmp_rep (f i) (hf i)] with k hk
    by_cases hS : k ∈ {k : Space3 | c.hbar * ‖k‖ ≤ R}
    · rw [indicator_of_mem hS, indicator_of_mem hS]
      exact congrArg (fun a => (W k : ℂ) • a) hk
    · rw [indicator_of_notMem hS, indicator_of_notMem hS]

end QG.Scalar.Measurements.Stations
