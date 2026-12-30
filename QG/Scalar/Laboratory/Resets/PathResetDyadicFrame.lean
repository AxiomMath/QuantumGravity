import QG.Scalar.Laboratory.Resets.PathResetMomentBasis

/-! A single smooth adjustment of the dyadic white frame contains the
physical reset directions at every polynomial momentum order. -/

noncomputable section

open Set Submodule Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.Paths QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private whiteWeighted_const_mem from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

private theorem resetDyadicPower_mem {j : ℤ} (u : realFrameSpace) (p : ℕ)
    (hu : WhiteSupported (whiteDyadicBand j) u) :
    u ∈ whiteWeightedDomain (fun x => (1 + ‖x‖)^p) := by
  let w (x : Space3) := (1 + ‖x‖)^p
  let D : ℝ := (1 + (2 : ℝ)^(j+1))^p
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdom (x : Space3) (hx : x ∈ whiteDyadicBand j) : |w x| ≤ D * |(1 : ℝ)| := by
    rw [abs_of_nonneg (show 0 ≤ w x by dsimp [w]; positivity), abs_one, mul_one]
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right hx.2.le 1) p
  exact (whiteWeighted_of_support (show Measurable w by dsimp [w]; fun_prop) hD hdom
    ⟨u, whiteWeighted_const_mem 1 u⟩ hu).choose

private theorem resetLabelPower_mem (p : ℕ) {u : realFrameSpace}
    (h : Amplitude (weightAmp (labelWeight p) (frameRep u))) :
    u ∈ whiteWeightedDomain (fun x => (1 + ‖x‖)^p) := by
  let w (x : Space3) := (1 + ‖x‖)^p
  have hl : u ∈ whiteWeightedDomain (labelWeight p) := by
    refine (packFrame_memLp _ h).ae_eq (ae_of_all _ fun x => ?_)
    apply PiLp.ext
    intro a
    rfl
  have hdom (x : Space3) (_ : x ∈ (univ : Set Space3)) : |w x| ≤ 1 * |labelWeight p x| := by
    have hw₀ : 0 ≤ w x := by dsimp [w]; positivity
    have hlw : w x ≤ labelWeight p x := by
      unfold labelWeight
      exact le_mul_of_one_le_right hw₀
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) (-3/4 : ℝ)))
    simpa only [abs_of_nonneg hw₀, abs_of_nonneg (hw₀.trans hlw), one_mul] using hlw
  exact (whiteWeighted_of_support (show Measurable w by dsimp [w]; fun_prop) zero_le_one hdom
    ⟨u, hl⟩ (ae_of_all _ fun x hx => (hx (mem_univ x)).elim)).choose

set_option maxHeartbeats 1200000 in
/-- The physical head fits into one finite-rank adjustment of a dyadic
white basis. Its correction space lies in all polynomial momentum domains,
and the adjusted head keeps all original label weights. -/
theorem pathReset_dyadicFrame {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c) :
    ∃ (b₀ : WhiteBasis) (band : ℕ → ℤ) (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace)
      (K : Submodule ℝ realFrameSpace) (m : ℕ),
      (∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i)) ∧
      FiniteDimensional ℝ K ∧ (∀ x, U x - x ∈ K) ∧
      (∀ p : ℕ, K ≤ whiteWeightedDomain (fun x => (1 + ‖x‖)^p)) ∧
      (∀ i : Paths.Slot,
        let V := span ℝ (whiteBasisMove b₀ U '' Iio m)
        shift (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ V) ∧
      (∀ i < m, ∀ p : ℕ,
        Amplitude (weightAmp (labelWeight p) (Boson.frame (whiteBasisMove b₀ U) i))) := by
  classical
  obtain ⟨b₀, band, hb⟩ := exists_dyadicWhiteBasis
  obtain ⟨target, m, hR, hr⟩ := pathReset_weightedWhiteSpan R
  let e (i : Fin m) := b₀ i.val
  let f (i : Fin m) := target i.val
  let K := span ℝ (range e ∪ range f)
  have hKdim : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite _ ((finite_range e).union (finite_range f))
  have hK (p : ℕ) : K ≤ whiteWeightedDomain (fun x => (1 + ‖x‖)^p) := by
    apply span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact resetDyadicPower_mem (b₀ i.val) p (hb i.val)
    · exact resetLabelPower_mem p (hr i.val i.isLt p)
  obtain ⟨U, hUf, hU⟩ := orthogonalAdjustment e f
    (b₀.orthonormal.comp Fin.val Fin.val_injective)
    (target.orthonormal.comp Fin.val Fin.val_injective) Finset.univ K
    (fun i _ => subset_span (Or.inl (mem_range_self i)))
    (fun i _ => subset_span (Or.inr (mem_range_self i)))
  have hmove (i : ℕ) (hi : i < m) : whiteBasisMove b₀ U i = target i :=
    (whiteBasisMove_apply b₀ U i).trans (hUf ⟨i, hi⟩ (Finset.mem_univ _))
  have hprefix : whiteBasisMove b₀ U '' Iio m = target '' Iio m :=
    Set.image_congr fun i hi => hmove i hi
  refine ⟨b₀, band, U, K, m, hb, hKdim, hU, hK, fun i => ?_, fun i hi p => ?_⟩
  · rw [hprefix]
    exact hR i
  · change Amplitude (weightAmp (labelWeight p) (frameRep (whiteBasisMove b₀ U i)))
    rw [hmove i hi]
    exact hr i hi p

end QG.Scalar.Laboratory
