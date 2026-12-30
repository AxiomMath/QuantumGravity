import QG.Witness.Idle
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.Measurements.Stations.Recovery.StationRestricted
import QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial

/-! Finite pure tests bound the complete channel error on countable idle extensions. -/

noncomputable section

open Filter
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open private idleEntry from QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
open private identityChannel identity_pull from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression
open private accessible_matrixBound from QG.Scalar.Measurements.Stations.Recovery.StationRestricted
open private trialMatrix trialMatrix_entry from QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {H K : Hilbert} {R : Type} {n : ℕ} {δ : ℝ}

private def axisIsometry (K : Hilbert) (i : R) : K.E →ₗᵢ[ℂ] Idle K R :=
  { (idleAxis K i).toLinearMap with
    norm_map' := by
      intro v
      change ‖idleAxis K i v‖ = ‖v‖
      rw [idleAxis, lp.singleContinuousLinearMap_apply]
      exact lp.norm_single (E := fun _ : R => K.E) (by norm_num : 0 < (2 : ℝ≥0∞)) i v }

private theorem axisFamily (K : Hilbert) (e : Fin n ↪ R) :
    OrthogonalFamily ℂ (fun _ : Fin n => K.E) (fun i => axisIsometry K (e i)) := by
  intro i j hij v w
  change ⟪idleAxis K (e i) v, idleAxis K (e j) w⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, idleAxisAdjoint, idleAxis,
    lp.singleContinuousLinearMap_apply,
    lp.single_apply_ne (E := fun _ : R => K.E) 2 (e j) w (fun h => hij (e.injective h)),
    inner_zero_right]

variable [Countable R]

private def idleEmbedding (K : Hilbert) (e : Fin n ↪ R) :
    Iso (joint K (Fin n)) (joint K R) :=
  (axisFamily K e).linearIsometry

private theorem idleEmbedding_axis (e : Fin n ↪ R) (i : Fin n) (v : K.E) :
    idleEmbedding K e (idleAxis K i v) = idleAxis K (e i) v := by
  let : DecidableEq (Fin n) := Classical.decEq _
  change (axisFamily K e).linearIsometry (lp.single 2 i v) = axisIsometry K (e i) v
  exact (axisFamily K e).linearIsometry_apply_single (i := i) v

private theorem compressedEntry (e : Fin n ↪ R) (T : Op (joint K R)) (i j : Fin n) :
    idleEntry (sandwich (idleEmbedding K e).toContinuousLinearMap T) i j =
      (idleAxis K (e i)).adjoint.comp (T.comp (idleAxis K (e j))) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  simp only [idleEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [sandwichEntry (idleEmbedding K e).toContinuousLinearMap T,
    LinearIsometry.coe_toContinuousLinearMap, idleEmbedding_axis, idleEmbedding_axis]

private theorem scalePure {B : Op (joint H (Fin n))}
    (h : ∀ v : Idle H (Fin n), ‖v‖ = 1 → ‖⟪v, B v⟫_ℂ‖ ≤ δ)
    (v : Idle H (Fin n)) : ‖⟪v, B v⟫_ℂ‖ ≤ δ * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [normalizedEntry (H := joint H (Fin n)) v hv B, pureRead, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), mul_comm δ]
  exact mul_le_mul_of_nonneg_left (h _ (NormedSpace.norm_normalize hv)) (sq_nonneg _)

/-- The same unhalved constant controls every countable idle extension. -/
theorem stationCompletePure {H K : Hilbert} {Φ Ψ : Pull H K} {δ : ℝ}
    (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) (hδ : 0 ≤ δ)
    (h : ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → Op K, matrixBound A →
      ∀ v : Fin n → H.E, ∑ i, ‖v i‖^2 = 1 →
        ‖(∑ i, ∑ j, ⟪v i, Φ (A i j) (v j)⟫_ℂ) -
          (∑ i, ∑ j, ⟪v i, Ψ (A i j) (v j)⟫_ℂ)‖ ≤ δ) :
    ErrorLE Φ Ψ δ := by
  obtain ⟨V, hV⟩ := hΦ
  obtain ⟨W, hW⟩ := hΨ
  refine ⟨V, W, fun T => ⟨hV T, hW T⟩, ?_⟩
  apply Real.sSup_le _ hδ
  rintro _ ⟨R, hR, ρ, _, _, _, σ, τ, hσ, hτ, rfl⟩
  let : Countable R := hR
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
  rintro _ ⟨T, _, hT, rfl⟩
  rw [(appliesIffRead V ρ σ).mp hσ T, (appliesIffRead W ρ τ).mp hτ T]
  apply le_of_tendsto' (((sliceLimit V.toOperation ρ T).1.sub
    (sliceLimit W.toOperation ρ T).1).norm)
  intro s
  by_cases hs : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa only [sliceRead, Finset.sum_empty, sub_self, norm_zero] using hδ
  let n := Fintype.card ↥s
  have hn : 0 < n := by
    obtain ⟨i, hi⟩ := hs
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  let enum := (Fintype.equivFin ↥s).symm
  let e : Fin n ↪ R := ⟨fun i => (enum i).val, Subtype.val_injective.comp enum.injective⟩
  have reindex {X : Type} [AddCommMonoid X] (g : R → X) :
      ∑ i, g (e i) = ∑ i ∈ s, g i :=
    (enum.sum_comp (fun i => g i)).trans (Finset.sum_coe_sort s g)
  let S := sandwich (idleEmbedding K e).toContinuousLinearMap T
  have hS : ‖S‖ ≤ 1 := by
    have he : (inclusionChannel (idleEmbedding K e)).pull T = S := by
      simp only [S, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
    rw [← he]
    exact (pullNorm (inclusionChannel (idleEmbedding K e)).toOperation T).trans hT
  let A := idleEntry S
  have hA : matrixBound A := by
    simpa only [A, identity_pull] using accessible_matrixBound (identityChannel K) S hS
  have hEntry (i j : Fin n) : A i j =
      (idleAxis K (e i)).adjoint.comp (T.comp (idleAxis K (e j))) :=
    compressedEntry e T i j
  let B := trialMatrix (fun i j => V.pull (A i j) - W.pull (A i j))
  have hUnit (v : Idle H (Fin n)) (hv : ‖v‖ = 1) : ‖⟪v, B v⟫_ℂ‖ ≤ δ := by
    have hsq : ∑ i, ‖v i‖ ^ 2 = 1 := by
      simpa only [tsum_fintype, hv, one_pow] using (idleSquare v).tsum_eq
    unfold B
    rw [trialMatrix_entry (H := H)]
    simpa only [sub_apply, inner_sub_right, Finset.sum_sub_distrib, hV, hW] using
      h n hn A hA (fun i => v i) hsq
  let z (m : ℕ) : Idle H (Fin n) := ⟨fun i => ρ.vec m (e i), Memℓp.all _⟩
  have hz (m : ℕ) : ‖z m‖ ^ 2 ≤ ‖ρ.vec m‖ ^ 2 := by
    rw [← (idleSquare (z m)).tsum_eq, tsum_fintype]
    change (∑ i, ‖ρ.vec m (e i)‖ ^ 2) ≤ _
    rw [reindex (fun i => ‖ρ.vec m i‖ ^ 2), ← (idleSquare (ρ.vec m)).tsum_eq]
    exact (idleSquare (ρ.vec m)).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hSeries (M : Operation H K) :
      HasSum (fun m => ∑ i, ∑ j, ⟪z m i, M.pull (A i j) (z m j)⟫_ℂ)
        (sliceRead M ρ T s) := by
    unfold sliceRead
    rw [← reindex]
    simp_rw [← reindex, ← hEntry]
    exact hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
      blockSeries ρ (e i) (e j) (M.pull (A i j))
  have hSum : HasSum (fun m => ⟪z m, B (z m)⟫_ℂ)
      (sliceRead V.toOperation ρ T s - sliceRead W.toOperation ρ T s) := by
    simpa only [B, trialMatrix_entry (H := H), sub_apply, inner_sub_right,
      Finset.sum_sub_distrib] using (hSeries V.toOperation).sub (hSeries W.toOperation)
  simpa only [mul_one] using hSum.norm_le_of_bounded (ρ.trace_one.mul_left δ) (fun m =>
    (scalePure hUnit (z m)).trans (mul_le_mul_of_nonneg_left (hz m) hδ))

end QG.Scalar.Measurements.Stations
