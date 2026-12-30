import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicOccupationGraph
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraphTransport

/-! Finite-prefix synthesis from the dyadic coefficient norm to the
physical one-body graph of the adjusted white basis. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

set_option maxHeartbeats 1000000 in
private theorem dyadicSynthesis_step (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (d : ℕ) {n : ℕ} (a : Fin n → ℝ) :
    let w (p : Space3) := oneDatePhysicalDyadicWeight p ^ d
    ∃ hu : Boson.assemble b a ∈ whiteWeightedDomain w,
      ‖whiteWeightedMap w ⟨Boson.assemble b a, hu⟩‖ ^ 2 =
        ∑ i : Fin n, ((oneDateDyadicAdditiveWeight band i) ^ d * a i) ^ 2 := by
  intro w
  let B (i : ℕ) := (oneDateDyadicAdditiveWeight band i) ^ d
  have he (i : ℕ) :
      (fun p => B i • whiteVal (b i) p) =ᵐ[volume] fun p => w p • whiteVal (b i) p := by
    filter_upwards [hs i] with p hp
    by_cases h : p ∈ whiteDyadicBand (band i)
    · simp only [w, B, oneDateDyadicAdditiveWeight, oneDatePhysicalDyadicWeight_onBand h]
    · simp only [hp h, smul_zero]
  let v (i : Fin n) : whiteWeightedDomain w :=
    ⟨b i.val, ((Lp.memLp (b i.val : RealFrameAmbient)).const_smul (B i.val)).ae_eq (he i.val)⟩
  let u : whiteWeightedDomain w := ∑ i, a i • v i
  have hu : u.val = Boson.assemble b a := by
    simp only [u, Boson.assemble, Submodule.coe_sum, Submodule.coe_smul, v]
  have hv (i : Fin n) : whiteWeightedMap w (v i) = B i.val • (b i.val : RealFrameAmbient) := by
    apply Lp.ext
    exact (whiteWeightedMap_ae w (v i)).trans
      ((he i.val).symm.trans (Lp.coeFn_smul (B i.val) (b i.val : RealFrameAmbient)).symm)
  have hmap : whiteWeightedMap w u =
      (Boson.assemble b (fun i => B i.val * a i) : RealFrameAmbient) := by
    simp only [u, map_sum, map_smul, hv, Boson.assemble, Submodule.coe_sum, Submodule.coe_smul,
      smul_smul, mul_comm]
  refine ⟨hu ▸ u.property, ?_⟩
  rw [show (⟨Boson.assemble b a, hu ▸ u.property⟩ : whiteWeightedDomain w) = u from
    Subtype.ext hu.symm, hmap]
  change ‖Boson.assemble b (fun i => B i.val * a i)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, assemble_square]

set_option maxHeartbeats 1000000 in
/-- The real finite-prefix synthesis bound is uniform in the prefix length
after any orthogonal correction of finite rank in the physical weight domain. -/
theorem pathReset_movedDyadicSynthesis (b₀ : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i))
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (K : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ K] (hU : ∀ x, U x - x ∈ K) (d : ℕ)
    (hK : K ≤ whiteWeightedDomain (fun p => (1 + ‖p‖) ^ d)) :
    let w (p : Space3) := (1 + ‖p‖) ^ d
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (a : Fin n → ℝ),
      ∃ hu : Boson.assemble (whiteBasisMove b₀ U) a ∈ whiteWeightedDomain w,
        ‖whiteWeightedMap w ⟨Boson.assemble (whiteBasisMove b₀ U) a, hu⟩‖ ^ 2 ≤
          C * ∑ i : Fin n, ((oneDateDyadicAdditiveWeight band i) ^ d * a i) ^ 2 := by
  intro w
  obtain ⟨M, hM, hTransport, _⟩ := whiteGraph_orthogonal_transport K hK U hU
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨(M * (1 + 2 ^ d)) ^ 2, sq_nonneg _, fun n a => ?_⟩
  let v (p : Space3) := oneDatePhysicalDyadicWeight p ^ d
  obtain ⟨hv, hvSq⟩ := dyadicSynthesis_step b₀ band hs d a
  let u : whiteWeightedDomain v := ⟨Boson.assemble b₀ a, hv⟩
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hcmp (p : Space3) (_ : p ∈ (univ : Set Space3)) : |w p| ≤ 2 ^ d * |v p| := by
    dsimp only [w, v]
    have hp := oneDatePhysicalDyadicWeight_bounds p
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg (zero_le_one.trans hp.1) _),
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hp.2.2 d
  obtain ⟨hwU, hWeighted⟩ := whiteWeighted_of_support hw (by positivity) hcmp u
    (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)
  have hPlainSq : ‖u.val‖ ^ 2 ≤ ‖whiteWeightedMap v u‖ ^ 2 := by
    rw [hvSq]
    change ‖Boson.assemble b₀ a‖ ^ 2 ≤ _
    rw [← real_inner_self_eq_norm_sq, assemble_square]
    apply Finset.sum_le_sum
    intro i _
    have hi : 1 ≤ (oneDateDyadicAdditiveWeight band i) ^ d := by
      apply one_le_pow₀
      exact le_add_of_nonneg_right (by positivity)
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hi)
  have hPlain := (sq_le_sq₀ (norm_nonneg u.val) (norm_nonneg (whiteWeightedMap v u))).mp hPlainSq
  obtain ⟨hMoved, hGraph⟩ := hTransport ⟨u.val, hwU⟩
  have hAssemble : Boson.assemble (whiteBasisMove b₀ U) a = U u.val := by
    simp only [u, Boson.assemble, whiteBasisMove_apply, map_sum, map_smul]
  refine ⟨hAssemble ▸ hMoved, ?_⟩
  rw [show (⟨Boson.assemble (whiteBasisMove b₀ U) a, hAssemble ▸ hMoved⟩ : whiteWeightedDomain w) =
    ⟨U u.val, hMoved⟩ from Subtype.ext hAssemble, ← hvSq, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    _ ≤ whiteGraphSize w ⟨U u.val, hMoved⟩ := le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ M * whiteGraphSize w ⟨u.val, hwU⟩ := hGraph
    _ ≤ M * (‖whiteWeightedMap v u‖ + 2 ^ d * ‖whiteWeightedMap v u‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hPlain hWeighted) hM₀
    _ = _ := by ring

end QG.Scalar.Laboratory
