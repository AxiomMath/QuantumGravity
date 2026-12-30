import QG.Scalar.Measurements.Area.Modular.AreaWickJointRemovalModes
import QG.Scalar.Measurements.Area.Modular.AreaWickOutgoingHalfEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! Two-leg Bessel bound for the transverse contractions of the actual Wick quadratic. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open private spinTensor SpinPlane spinTensor_orthonormal tensor tensor_mem from QG.Boson.PlaneSquare
open private weighted_configuration_even from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option maxHeartbeats 1000000 in
private theorem areaWick_paired_kernel_bessel (b : WhiteBasis) (a₁ a₂ : Component)
    {F : Space3 × Space3 → ℂ} (hF : MemLp F 2 volume) :
    let T (ij : ℕ × ℕ) := ‖∫ q : Space3 × Space3,
      F q * frameRep (b ij.1) q.1 a₁ * frameRep (b ij.2) q.2 a₂‖^2
    Summable T ∧ (∑' ij, T ij) ≤ ∫ q, ‖F q‖^2 := by
  let z : SpinPlane := PiLp.single 2 (a₁, a₂) (sqRep volume (star F))
  let v (ij : ℕ × ℕ) := spinTensor (Boson.frame b ij.1) (Boson.frame b ij.2)
  have hOrth : Orthonormal ℂ v := spinTensor_orthonormal (frame_real b)
  have hNorm (ij : ℕ × ℕ) :
      ‖⟪v ij,z⟫_ℂ‖ = ‖∫ q : Space3 × Space3,
        F q * frameRep (b ij.1) q.1 a₁ * frameRep (b ij.2) q.2 a₂‖ := by
    rw [norm_inner_symm]
    congr 1
    rw [PiLp.inner_apply, Fintype.sum_eq_single (a₁, a₂)]
    · simp only [z, PiLp.single_eq_same]
      change ⟪sqRep volume (star F), sqRep volume (tensor (fun k => frameRep (b ij.1) k a₁)
        (fun k => frameRep (b ij.2) k a₂))⟫_ℂ = _
      rw [sqInner hF.star (tensor_mem ((frameRep_real _).1.1 _) ((frameRep_real _).1.1 _))]
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        simp only [Pi.star_apply, Complex.star_def, starRingEnd_self_apply, tensor]
        ring
    · intro j hj
      simp [z, hj]
  have hS := hOrth.inner_products_summable z
  have hB := hOrth.tsum_inner_products_le z
  simp_rw [hNorm] at hS hB
  refine ⟨hS, hB.trans ?_⟩
  change ‖(PiLp.single 2 (a₁, a₂) (sqRep volume (star F)) : SpinPlane)‖^2 ≤ _
  rw [PiLp.norm_single, sqNorm hF.star]
  simp only [Pi.star_apply, norm_star]
  exact le_rfl

private theorem areaWick_weighted_mode_frame (b : WhiteBasis) (i : ℕ)
    (hf : Amplitude (areaWickJointMode b i)) :
    ∃ u : realFrameSpace, configuration u =ᵐ[volume] areaWickJointMode b i ∧
      frameRep u =ᵐ[volume] weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) (frameRep (b i)) := by
  let w (k : Space3) := Real.sqrt (areaWickJointLeg k)
  obtain ⟨u, hu⟩ := weighted_configuration_even (b i) (w := w)
    (fun k => by simp [w, areaWickJointLeg]) hf
  refine ⟨u, hu, ?_⟩
  filter_upwards [hu] with k hk
  have he : rotateScalar (weightAmp w (configuration (b i))) =
      weightAmp w (frameRep (b i)) := by
    have hUndo : undoScalar (weightAmp w (configuration (b i))) =
        weightAmp w (undoScalar (configuration (b i))) := by
      funext k j
      by_cases hj : j = sc <;> simp [weightAmp, undoScalar, hj, mul_left_comm]
    unfold rotateScalar
    rw [hUndo]
    have hSign : signAmp (weightAmp w (undoScalar (configuration (b i)))) =
        weightAmp w (signAmp (undoScalar (configuration (b i)))) := by
      funext k j
      by_cases hj : j = sc <;> simp [weightAmp, signAmp, hj]
    rw [hSign]
    change weightAmp w (rotateScalar (configuration (b i))) = _
    rw [configuration, rotate_undo]
  rw [← he, ← rotate_undo (frameRep u)]
  funext j
  change (signAmp (undoScalar (configuration u))) k j = _
  simp only [rotateScalar, signAmp, undoScalar, hk]

private theorem areaWick_weighted_pair_eval {F : Space3 × Space3 → ℂ}
    {u : ℕ → realFrameSpace} (b : WhiteBasis)
    (hu : ∀ i, frameRep (u i) =ᵐ[volume]
      weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) (frameRep (b i)))
    (a₁ a₂ : Component) (i j : ℕ) :
    (∫ q : Space3 × Space3, F q * frameRep (u i) q.1 a₁ * frameRep (b j) q.2 a₂) =
      ∫ q : Space3 × Space3, (Real.sqrt (1 + ‖q.1‖) • F q) *
        frameRep (b i) q.1 a₁ * frameRep (b j) q.2 a₂ := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hu i)] with q hq
  rw [hq]
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, areaWickJointLeg,
    one_mul, add_comm ‖q.1‖]
  ring

/-- Square summability for an actual spin-kernel matrix in a real
white basis, using the complex two-particle Bessel bound. -/
theorem areaWick_pair_matrix_sq_sum (b : WhiteBasis) (M : ℕ → ℕ → ℝ)
    {F : Spins 3 → Space3 × Space3 → ℂ} (hF : ∀ a, MemLp (F a) 2 volume)
    (hM : ∀ i j, M i j = 3 * ∑ a : Spins 3,
      (∫ q, F a q * frameRep (b i) q.1 (a 1) * frameRep (b j) q.2 (a 2)).re) :
    let A (ij : ℕ × ℕ) := M ij.1 ij.2 ^ 2
    Summable A ∧ (∑' ij, A ij) ≤
      9 * (Fintype.card (Spins 3) : ℝ) * ∑ a : Spins 3, ∫ q, ‖F a q‖^2 := by
  let T (a : Spins 3) (ij : ℕ × ℕ) :=
    ‖∫ q : Space3 × Space3, F a q *
      frameRep (b ij.1) q.1 (a 1) * frameRep (b ij.2) q.2 (a 2)‖^2
  let C := 9 * (Fintype.card (Spins 3) : ℝ)
  let A (ij : ℕ × ℕ) := M ij.1 ij.2 ^ 2
  have hT (a : Spins 3) : Summable (T a) ∧
      (∑' ij, T a ij) ≤ ∫ q : Space3 × Space3, ‖F a q‖^2 :=
    areaWick_paired_kernel_bessel b (a 1) (a 2) (hF a)
  have hA (ij : ℕ × ℕ) : A ij ≤ C * ∑ a, T a ij := by
    let z (a : Spins 3) := ∫ q : Space3 × Space3, F a q *
      frameRep (b ij.1) q.1 (a 1) * frameRep (b ij.2) q.2 (a 2)
    have he : M ij.1 ij.2 = 3 * ∑ a, (z a).re := hM _ _
    have hN : |∑ a, (z a).re| ≤ ∑ a, ‖z a‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => Complex.abs_re_le_norm _)
    have hCauchy : (∑ a, ‖z a‖)^2 ≤ (Fintype.card (Spins 3) : ℝ) * ∑ a, T a ij := by
      simpa [z, T] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Spins 3 => (1 : ℝ)) (fun a => ‖z a‖)
    calc
      A ij = 9 * |∑ a, (z a).re|^2 := by dsimp only [A]; rw [he, sq_abs]; ring
      _ ≤ 9 * (∑ a, ‖z a‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hN 2) (by norm_num)
      _ ≤ C * ∑ a, T a ij := by
        dsimp only [C]
        linarith
  have hMajor : Summable (fun ij => C * ∑ a, T a ij) :=
    (summable_sum fun a _ => (hT a).1).mul_left C
  have hSum : Summable A := hMajor.of_nonneg_of_le (fun _ => sq_nonneg _) hA
  refine ⟨hSum, ?_⟩
  calc
    _ ≤ ∑' ij, C * ∑ a, T a ij := hSum.tsum_le_tsum hA hMajor
    _ = C * ∑ a, ∑' ij, T a ij := by
      rw [tsum_mul_left, Summable.tsum_finsetSum]
      exact fun a _ => (hT a).1
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ => (hT a).2) (by dsimp [C]; positivity)

/-- One outgoing half weight is sufficient for the square sum of real
Riesz contraction norms. The constants include the finite spin sum. -/
theorem areaWick_weighted_contraction_rows (b : WhiteBasis)
    (hf : ∀ i, Amplitude (areaWickJointMode b i)) (P : WickForm)
    {F : Spins 3 → Space3 × Space3 → ℂ}
    (hB : ∀ u v : realFrameSpace, P.B u v =
      3 * ∑ a : Spins 3, (∫ q, F a q * frameRep u q.1 (a 1) * frameRep v q.2 (a 2)).re)
    (hF : ∀ a, MemLp (fun q : Space3 × Space3 => Real.sqrt (1 + ‖q.1‖) • F a q) 2 volume) :
    ∃ u : ℕ → realFrameSpace,
      (∀ i, configuration (u i) =ᵐ[volume] areaWickJointMode b i) ∧
      Summable (fun i => ‖riesz (P.B (u i))‖^2) ∧
      (∑' i, ‖riesz (P.B (u i))‖^2) ≤
        9 * (Fintype.card (Spins 3) : ℝ) *
          ∑ a : Spins 3, ∫ q : Space3 × Space3, ‖Real.sqrt (1 + ‖q.1‖) • F a q‖^2 := by
  choose u hu huRep using fun i => areaWick_weighted_mode_frame b i (hf i)
  let A (ij : ℕ × ℕ) := P.B (u ij.1) (b ij.2)^2
  let G (a : Spins 3) (q : Space3 × Space3) := Real.sqrt (1 + ‖q.1‖) • F a q
  have hM (i j : ℕ) : P.B (u i) (b j) = 3 * ∑ a : Spins 3,
      (∫ q, G a q * frameRep (b i) q.1 (a 1) * frameRep (b j) q.2 (a 2)).re := by
    rw [hB]
    simp_rw [areaWick_weighted_pair_eval b huRep]
    rfl
  obtain ⟨hSum, hBound⟩ := areaWick_pair_matrix_sq_sum b (fun i j => P.B (u i) (b j)) hF hM
  change Summable A at hSum
  change (∑' ij, A ij) ≤ _ at hBound
  have hRow (i : ℕ) : ∑' j, A (i,j) = ‖riesz (P.B (u i))‖^2 := by
    let v := riesz (P.B (u i))
    have he (j : ℕ) : ⟪v, b j⟫_ℝ * ⟪b j, v⟫_ℝ = A (i,j) := by
      rw [real_inner_comm v (b j)]
      change ⟪v, b j⟫_ℝ * ⟪v, b j⟫_ℝ = _
      rw [show ⟪v, b j⟫_ℝ = P.B (u i) (b j) from riesz_apply _ _]
      exact (pow_two _).symm
    simpa only [he, real_inner_self_eq_norm_sq] using (b.hasSum_inner_mul_inner v v).tsum_eq
  refine ⟨u, hu, ?_, ?_⟩
  · simpa only [hRow] using hSum.prod
  rw [hSum.tsum_prod' hSum.prod_factor] at hBound
  simpa only [hRow] using hBound

end QG.Scalar.Laboratory
