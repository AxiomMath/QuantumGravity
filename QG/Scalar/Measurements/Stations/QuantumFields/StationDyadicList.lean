import QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseCompletion
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy

/-! Split the dyadic one-body basis into an exact finite prefix and its tail. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

private theorem stationDyadicPrefix_floor {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ a > 0, ∀ i : Fin n, 2*a < w i := by
  let W (i : Option (Fin n)) : ℝ := i.elim 1 (fun j => w j)
  obtain ⟨p, hp⟩ := Finite.exists_min W
  have hPos : 0 < W p := by
    cases p with
    | none => exact zero_lt_one
    | some j => exact hw j
  refine ⟨W p / 4, div_pos hPos (by norm_num), fun i => ?_⟩
  exact (show 2*(W p/4) < W p by linarith).trans_le (hp (some i))

set_option maxHeartbeats 1000000 in
/-- The unused list of the physical one-body decomposition is exactly the
basis tail after the first `n` vectors, including when the retained list is empty. -/
theorem stationDyadicList_exists {hbar R R' : ℝ} (hh : 0 < hbar) (hR : 0 < R) (hRR' : R ≤ R')
    (b : HilbertBasis ℕ ℂ (faceOneBodyBand {k : Space3 | hbar * ‖k‖ ≤ R})) (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ R' ∧
      ∀ᵐ k ∂volume, faceDyadicSymbol hbar R' k ≠ w i → frameRep (b i) k = 0) (n : ℕ) :
    ∃ a > 0, ∃ M : FaceBandwiseOneBody hbar R a, ∀ j, M.unused j = frameRep (b (n+j)) := by
  let S : Set Space3 := {k | hbar * ‖k‖ ≤ R}
  let u (i : ℕ) : Amp := frameRep (b i)
  let retained (i : Fin n) : Amp := u i.val
  let unused (j : ℕ) : Amp := u (n+j)
  have hValid (i : ℕ) : Amplitude (u i) := faceOneBodyBand_valid (b i)
  have hLow (i : ℕ) : ∀ᵐ k ∂volume, R < hbar * ‖k‖ → u i k = 0 := by
    simpa only [mem_ofPred_eq, not_le] using faceOneBodyBand_support (b i)
  obtain ⟨a, ha, hFloor⟩ := stationDyadicPrefix_floor (n := n) w fun i => (hw i).1
  have hRetainedFloor (i : Fin n) : ∀ᵐ k ∂volume, hbar * ‖k‖ ≤ a → retained i k = 0 := by
    filter_upwards [(hw i.val).2.2] with k hk hSmall
    have hRound := (faceDyadicRound_bounds (hR.trans_le hRR')
      (mul_nonneg hh.le (norm_nonneg k))).2
    apply hk
    exact ne_of_lt (hRound.trans_lt ((mul_le_mul_of_nonneg_left hSmall (by norm_num)).trans_lt (hFloor i)))
  have hSplit (i : Fin n ⊕ ℕ) : Sum.elim retained unused i = u (finSumNatEquiv n i) := by
    cases i <;> rfl
  have hOrthonormal (i j : Fin n ⊕ ℕ) : pairAmp (Sum.elim retained unused i)
      (Sum.elim retained unused j) = if i = j then 1 else 0 := by
    rw [hSplit i, hSplit j, ← ampLp_inner (hValid _) (hValid _)]
    simp only [u, ampLp_faceOneBodyBand_rep]
    change ⟪b (finSumNatEquiv n i), b (finSumNatEquiv n j)⟫_ℂ = _
    simpa only [(finSumNatEquiv n).injective.eq_iff] using
      (orthonormal_iff_ite.mp b.orthonormal) (finSumNatEquiv n i) (finSumNatEquiv n j)
  have hComplete (f : Amp) (hf : Amplitude f)
      (hfLow : ∀ᵐ k ∂volume, R < hbar * ‖k‖ → f k = 0) :
      HasSum (fun j => pairAmp (unused j) f • ampLp (unused j))
        (ampLp f - ampLp (faceFamilyAmplitude retained Finset.univ f)) := by
    have hfS : ∀ᵐ k ∂volume, k ∉ S → f k = 0 := by simpa only [S, mem_ofPred_eq, not_le] using hfLow
    let y := faceAmpOfBand f hf hfS
    let C := (faceOneBodyBand S).subtypeL
    have hFull : HasSum (fun i => pairAmp (u i) f • ampLp (u i)) (ampLp f) := by
      refine ((b.hasSum_repr y).mapL C).congr_fun fun i => ?_
      rw [map_smul, b.repr_apply_apply, ← ampLp_inner (hValid i) hf]
      simp only [u, ampLp_faceOneBodyBand_rep]
      rfl
    have hPrefix : ampLp (faceFamilyAmplitude retained Finset.univ f) =
        ∑ i : Fin n, pairAmp (u i.val) f • ampLp (u i.val) := by
      unfold faceFamilyAmplitude
      rw [faceAmpLp_sum Finset.univ (u := fun i : Fin n => pairAmp (retained i) f • retained i)
        (fun i => amplitude_smul _ (hValid i.val))]
      apply Finset.sum_congr rfl
      intro i _
      exact ampLp_smul _ (hValid i.val)
    have hTail := (hasSum_nat_add_iff' (f := fun i => pairAmp (u i) f • ampLp (u i)) n).mpr hFull
    have hPrefixRange := hPrefix.trans
      (Finset.sum_range (n := n) (fun i : ℕ => pairAmp (u i) f • ampLp (u i))).symm
    rw [← hPrefixRange] at hTail
    simpa only [unused, Nat.add_comm n] using hTail
  exact ⟨a, ha, ⟨n, retained, unused, fun i => hValid i.val, fun j => hValid (n+j),
    fun i => hLow i.val, fun j => hLow (n+j), hRetainedFloor, hOrthonormal, hComplete⟩, fun _ => rfl⟩

end QG.Scalar.Measurements.Stations
