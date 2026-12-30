import QG.ScalarModel.Processes
import QG.Witness.Idle

/-! The normalized Choi test controls complete error for a finite input register. -/

noncomputable section
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {ι R : Type} [Fintype ι] {H K : Hilbert}

private def bellColumn (ι : Type) [Fintype ι] : Idle (Register ι) ι :=
  ⟨ket, Memℓp.all _⟩

private theorem bellColumn_norm_sq (ι : Type) [Fintype ι] :
    ‖bellColumn ι‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [← (idleSquare (bellColumn ι)).tsum_eq, tsum_fintype]
  simp [bellColumn, ket, OrthonormalBasis.norm_eq_one]

private theorem bellColumn_ne_zero (ι : Type) [Fintype ι] [Nonempty ι] : bellColumn ι ≠ 0 := by
  intro h
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [← bellColumn_norm_sq, h, norm_zero, zero_pow (by decide)] at hp
  exact (lt_irrefl 0) hp

/-- The unit Bell vector in the same coordinate model as the idle extension. -/
def bellVector (ι : Type) [Fintype ι] : Idle (Register ι) ι :=
  NormedSpace.normalize (bellColumn ι)

theorem bellVector_apply (ι : Type) [Fintype ι] (i : ι) :
    bellVector ι i = (Real.sqrt (Fintype.card ι))⁻¹ • ket i := by
  have hn : ‖bellColumn ι‖ = Real.sqrt (Fintype.card ι) := by
    rw [← bellColumn_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change ‖bellColumn ι‖⁻¹ • ket i = _
  rw [hn]

def bellDensity (ι : Type) [Fintype ι] [Nonempty ι] : Density (Idle (Register ι) ι) :=
  Density.pure (bellVector ι) (NormedSpace.norm_normalize (bellColumn_ne_zero ι))

private theorem idleMatrix_coordinate_bound (v : Idle (Register ι) R) (x : Idle H ι) (r : R) :
    ‖∑ i, v r i • x i‖ ≤ ‖v r‖ * ‖x‖ := by
  have hx : ∑ i, ‖x i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← (idleSquare x).tsum_eq, tsum_fintype]
  calc
    _ ≤ ∑ i, ‖v r i‖ * ‖x i‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => v r i • x i)
    _ ≤ Real.sqrt (∑ i, ‖v r i‖ ^ 2) * Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v r i‖) (fun i => ‖x i‖)
    _ = _ := by rw [← EuclideanSpace.norm_sq_eq, hx, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]

/-- The matrix of the input vector acts on the idle index and leaves system vectors unchanged. -/
private def idleMatrix (H : Hilbert) (v : Idle (Register ι) R) :
    Idle H ι →L[ℂ] Idle H R :=
  let f : Idle H ι →ₗ[ℂ] Idle H R := {
    toFun x := ⟨fun r => ∑ i, v r i • x i,
      Memℓp.mono ((lp.memℓp v).norm.const_mul ‖x‖)
        (fun r => (idleMatrix_coordinate_bound v x r).trans_eq (mul_comm _ _))⟩
    map_add' x y := lp.ext (funext fun r => by
      change (∑ i, v r i • (x i + y i)) = (∑ i, v r i • x i) + ∑ i, v r i • y i
      simp only [smul_add, Finset.sum_add_distrib])
    map_smul' c x := lp.ext (funext fun r => by
      change (∑ i, v r i • (c • x i)) = c • ∑ i, v r i • x i
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm (v r i) c (x i)) }
  f.mkContinuous ‖v‖ fun x =>
    (idleBound (v := v) (w := f x) (norm_nonneg x)
      (fun r => (idleMatrix_coordinate_bound v x r).trans_eq (mul_comm _ _))).trans_eq (mul_comm _ _)

private theorem idleMatrix_norm (H : Hilbert) (v : Idle (Register ι) R) :
    ‖idleMatrix H v‖ ≤ ‖v‖ := by
  unfold idleMatrix
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private theorem idleMatrix_bellColumn (v : Idle (Register ι) R) :
    idleMatrix (Register ι) v (bellColumn ι) = v := by
  apply lp.ext
  funext r
  change (∑ i, v r i • ket i) = v r
  simpa only [ket, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun ι ℂ).sum_repr (v r)

private theorem idleMatrix_amplify (W : Between H K) (v : Idle (Register ι) R) (x : Idle H ι) :
    idleMatrix K v (amplify ι W x) = amplify R W (idleMatrix H v x) := by
  apply lp.ext
  funext r
  change (∑ i, v r i • W (x i)) = W (∑ i, v r i • x i)
  simp only [map_sum, map_smul]

variable [Countable R]

private theorem choi_sandwich_norm (v : Idle (Register ι) R) (T : Op (joint K R))
    (hT : ‖T‖ ≤ 1) :
    ‖sandwich (H := joint K ι) (K := joint K R) (idleMatrix K v) T‖ ≤ ‖v‖ ^ 2 := by
  let W := idleMatrix K v
  change ‖W.adjoint.comp (T.comp W)‖ ≤ ‖v‖ ^ 2
  have hW : ‖W‖ ≤ ‖v‖ := idleMatrix_norm K v
  calc
    _ ≤ ‖W.adjoint‖ * ‖T.comp W‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖v‖ * (1 * ‖v‖) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hW ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hT hW (norm_nonneg _) zero_le_one))
        (norm_nonneg (T.comp W)) (norm_nonneg v)
    _ = _ := by rw [one_mul, pow_two]

private theorem choi_sandwich_entry (A : Channel (Register ι) K)
    (v : Idle (Register ι) R) (T : Op (joint K R)) :
    ⟪v, (extendChannel R A).pull T v⟫_ℂ =
      ⟪bellColumn ι, (extendChannel ι A).pull
        (sandwich (H := joint K ι) (K := joint K R) (idleMatrix K v) T) (bellColumn ι)⟫_ℂ := by
  let k := Classical.choice (hasKraus A.toOperation)
  have hr := dilatedPair (H := joint (Register ι) R) (K := joint K R) (k.column R) T v v
  have hi := dilatedPair (H := joint (Register ι) ι) (K := joint K ι) (k.column ι)
    (sandwich (H := joint K ι) (K := joint K R) (idleMatrix K v) T) (bellColumn ι) (bellColumn ι)
  apply hr.unique (hi.congr_fun ?_)
  intro a
  symm
  change ⟪amplify ι (k.V a) (bellColumn ι),
    sandwich (H := joint K ι) (K := joint K R) (idleMatrix K v) T
      (amplify ι (k.V a) (bellColumn ι))⟫_ℂ =
    ⟪amplify R (k.V a) v, T (amplify R (k.V a) v)⟫_ℂ
  rw [sandwichEntry (H := joint K ι) (K := joint K R)]
  rw [idleMatrix_amplify (H := Register ι) (K := K) (k.V a) v (bellColumn ι),
    idleMatrix_bellColumn v]

variable [Nonempty ι]

private theorem choi_vector_read (A : Channel (Register ι) K)
    {σ : Density (Idle K ι)} (hA : Applies A (bellDensity ι) σ)
    (v : Idle (Register ι) R) (T : Op (joint K R)) :
    ⟪v, (extendChannel R A).pull T v⟫_ℂ =
      (Fintype.card ι : ℂ) *
        σ.read (sandwich (H := joint K ι) (K := joint K R) (idleMatrix K v) T) := by
  rw [choi_sandwich_entry]
  have hnorm : (‖bellColumn ι‖ : ℂ) ^ 2 = (Fintype.card ι : ℂ) := by
    exact_mod_cast bellColumn_norm_sq ι
  rw [normalizedEntry (H := joint (Register ι) ι) _ (bellColumn_ne_zero ι), hnorm]
  exact congrArg ((Fintype.card ι : ℂ) * ·)
    (((appliesIffRead A (bellDensity ι) σ).mp hA _).symm)

private theorem choi_vector_bound (A B : Channel (Register ι) K)
    {σ τ : Density (Idle K ι)} (hA : Applies A (bellDensity ι) σ) (hB : Applies B (bellDensity ι) τ)
    (v : Idle (Register ι) R) (T : Op (joint K R)) (hT : ‖T‖ ≤ 1) :
    ‖⟪v, (extendChannel R A).pull T v⟫_ℂ - ⟪v, (extendChannel R B).pull T v⟫_ℂ‖ ≤
      (Fintype.card ι : ℝ) * (‖v‖ ^ 2 * predual σ τ) := by
  by_cases hv : v = 0
  · simp [hv]
  rw [choi_vector_read A hA, choi_vector_read B hB, ← mul_sub, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (predualBound σ τ (sq_pos_of_pos (norm_pos_iff.mpr hv)) (choi_sandwich_norm v T hT))
    (Nat.cast_nonneg _)

/-- A normalized Bell input bounds complete error uniformly over all joint inputs. -/
theorem choi_completeError (A B : Channel (Register ι) K) (S : Set (State (Register ι)))
    {σ τ : Density (Idle K ι)} (hA : Applies A (bellDensity ι) σ) (hB : Applies B (bellDensity ι) τ) :
    completeError A B S ≤ (Fintype.card ι : ℝ) * predual σ τ := by
  have hnonneg := predualPos σ τ
  apply Real.sSup_le _ (mul_nonneg (Nat.cast_nonneg _) hnonneg)
  rintro _ ⟨R, hR, ρ, _, _, _, α, β, hα, hβ, rfl⟩
  let : Countable R := hR
  apply csSup_le (Set.nonempty_of_mem (zeroReading α β))
  rintro _ ⟨T, _, hT, rfl⟩
  rw [(appliesIffRead A ρ α).mp hα, (appliesIffRead B ρ β).mp hβ]
  have hs := ρ.trace_one.mul_left ((Fintype.card ι : ℝ) * predual σ τ)
  have hr := (readSum ρ ((extendChannel R A).pull T)).sub (readSum ρ ((extendChannel R B).pull T))
  simpa only [mul_one] using hr.norm_le_of_bounded hs (fun n => by
    simpa only [mul_assoc, mul_comm (predual σ τ) _] using
      choi_vector_bound A B hA hB (ρ.vec n) T hT)

end QG.Scalar.Records
