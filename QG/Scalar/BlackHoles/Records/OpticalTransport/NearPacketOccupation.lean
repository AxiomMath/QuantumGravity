import QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltGram

/-! Direct propagation of the occupation normalized at the reference list. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Records

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudeSpace)
open QG.Scalar.Microscopic (visitSectors)
open private InnerSpace InnerSpace.E InnerSpace.mk tensorMap tensorIso tensorIso_map tensorMap_contraction
  tensorPoint_inner occupationTensor tensorMap_occupationTensor ambientWave ambientWave_rep
  ambientOccupation_sum orderedPoint_inner coefficientSpace from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private sectorInner_rep from QG.Boson.Completion
open private screened_amplitude from QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedWaveDifferential
open private frameRep_pair from QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltGram
open private occupationList occupationNormalization occupationWave occupationWave_valid from
  QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private theorem tensorMap_near_norm {V W : InnerSpace} {f g : InnerSpace.E V →L[ℂ] InnerSpace.E W}
    (hf : ‖f‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (hgf : ‖g - f‖ ≤ ε) (n : ℕ) :
    ‖tensorMap g n - tensorMap f n‖ ≤ ε * ∑ j ∈ Finset.range n, (1 + ε) ^ j := by
  have hg : ‖g‖ ≤ 1 + ε := by
    calc
      _ = ‖f + (g - f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f‖ + ‖g - f‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hf hgf
  induction n with
  | zero =>
    change ‖ContinuousLinearMap.id ℂ ℂ - ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    simp
  | succ n ih =>
    let A := tensorMap f n
    let B := tensorMap g n
    change ‖TensorProduct.mapL g B - TensorProduct.mapL f A‖ ≤ _
    have hs : TensorProduct.mapL g B - TensorProduct.mapL f A =
        TensorProduct.mapL (g - f) A + TensorProduct.mapL g (B - A) := by
      have h₁ : TensorProduct.mapL (g - f) A =
          TensorProduct.mapL g A - TensorProduct.mapL f A := by
        rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_left, sub_add_cancel]
      have h₂ : TensorProduct.mapL g (B - A) =
          TensorProduct.mapL g B - TensorProduct.mapL g A := by
        rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_right, sub_add_cancel]
      rw [h₁, h₂]
      abel
    rw [hs]
    calc
      _ ≤ ‖TensorProduct.mapL (g - f) A‖ + ‖TensorProduct.mapL g (B - A)‖ :=
        norm_add_le (TensorProduct.mapL (g - f) A) (TensorProduct.mapL g (B - A))
      _ ≤ ‖g - f‖ * ‖A‖ + ‖g‖ * ‖B - A‖ := add_le_add
        (TensorProduct.norm_mapL_le _ _) (TensorProduct.norm_mapL_le _ _)
      _ ≤ ε + (1 + ε) * (ε * ∑ j ∈ Finset.range n, (1 + ε) ^ j) :=
        add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (tensorMap_contraction hf n)).trans hgf)
          (mul_le_mul hg ih (norm_nonneg _) (by positivity))
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp only [pow_succ', pow_zero, ← Finset.mul_sum]
        ring

private abbrev screenedSpace : InnerSpace := InnerSpace.mk amplitudeSpace

variable {c : Constants} {ι : Type}

/-- Occupation factorial times the physical symmetrized product at an
arbitrary list, using exactly the normalization of the reference word. -/
def occupationProductAt (x : Realized c) (e : ι → amplitudeSpace) (a : ι →₀ ℕ) : x.H.E :=
  occupationNormalization a • occupiedProduct x (occupationList a).length (e ∘ (occupationList a).get)

private theorem occupationProductAt_inner (x : Realized c)
    (e g : ι → amplitudeSpace) (a : ι →₀ ℕ) :
    ⟪occupationTensor (V := screenedSpace) e a, occupationTensor (V := screenedSpace) g a⟫_ℂ =
      ⟪occupationProductAt x e a, occupationProductAt x g a⟫_ℂ := by
  let S := visitSectors x
  let n := (occupationList a).length
  let z := occupationNormalization a
  let ef := fun i => frameRep (e i)
  let gf := fun i => frameRep (g i)
  let ep := occupiedProduct x n (e ∘ (occupationList a).get)
  let gp := occupiedProduct x n (g ∘ (occupationList a).get)
  have he := occupiedProduct_wave x (e ∘ (occupationList a).get)
  have hg := occupiedProduct_wave x (g ∘ (occupationList a).get)
  change _ = ⟪z • ep, z • gp⟫_ℂ
  rw [← (S.inner (z • ep) (z • gp)).tsum_eq, tsum_eq_single n]
  · have hE : S.wave n (z • ep) =ᵐ[volume] occupationWave ef a :=
      (S.wave_smul n z ep).trans (he.1.const_smul z)
    have hG : S.wave n (z • gp) =ᵐ[volume] occupationWave gf a :=
      (S.wave_smul n z gp).trans (hg.1.const_smul z)
    rw [sectorInner_congr hE hG]
    have hL : sectorInner (occupationWave ef a) (occupationWave gf a) =
        ⟪ambientWave _ (occupationWave_valid ef (fun i => screened_amplitude (e i)) a).1,
          ambientWave _ (occupationWave_valid gf (fun i => screened_amplitude (g i)) a).1⟫_ℂ := by
      rw [← sectorInner_rep, sectorInner_congr (ambientWave_rep _ _) (ambientWave_rep _ _)]
    rw [hL, ambientOccupation_sum ef (fun i => screened_amplitude (e i)) a,
      ambientOccupation_sum gf (fun i => screened_amplitude (g i)) a]
    simp only [occupationTensor, inner_smul_left, inner_smul_right, inner_sum, sum_inner,
      tensorPoint_inner, orderedPoint_inner, Function.comp_apply, ef, gf, frameRep_pair]
  · intro m hm
    have hE : S.wave m (z • ep) =ᵐ[volume] 0 :=
      (S.wave_smul m z ep).trans (((he.2 m hm.symm).const_smul z).trans (by simp))
    rw [sectorInner_congr hE EventuallyEq.rfl]
    simp [sectorInner]

variable [Fintype ι]

set_option maxHeartbeats 2000000 in
/-- An isometric reference synthesis and a near-isometric installed
synthesis carry the same occupation word with the reference normalization.
The loss is linear in the synthesis defect with the full finite geometric sum. -/
theorem occupationProductAt_sub_norm_le (x : Realized c)
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] amplitudeSpace)
    (V : EuclideanSpace ℂ ι →L[ℂ] amplitudeSpace)
    (a : ι →₀ ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hVU : ‖V - U.toContinuousLinearMap‖ ≤ ε) :
    let B := EuclideanSpace.basisFun ι ℂ
    ‖occupationProductAt x (V ∘ B) a - occupationProductAt x (U ∘ B) a‖ ≤
      ε * ∑ j ∈ Finset.range (a.sum (fun _ k => k)), (1 + ε) ^ j := by
  let B : ι → InnerSpace.E (coefficientSpace ι) := EuclideanSpace.basisFun ι ℂ
  let v := occupationTensor (V := coefficientSpace ι) B a
  let n := (occupationList a).length
  let ref := occupationTensor (V := screenedSpace) (U ∘ B) a
  let raw := occupationTensor (V := screenedSpace) (V ∘ B) a
  have href : tensorMap (V := coefficientSpace ι) (W := screenedSpace) U.toContinuousLinearMap n v = ref :=
    tensorMap_occupationTensor _ B a
  have hraw : tensorMap (V := coefficientSpace ι) (W := screenedSpace) V n v = raw :=
    tensorMap_occupationTensor _ B a
  have hnorm : ‖v‖ = 1 := by
    have h := occupationProductAt_inner x (U ∘ B) (U ∘ B) a
    have ho : Orthonormal ℂ (U ∘ B) := (EuclideanSpace.basisFun ι ℂ).orthonormal.comp_linearIsometry U
    have hp : ⟪occupationProductAt x (U ∘ B) a, occupationProductAt x (U ∘ B) a⟫_ℂ = 1 := by
      exact (normalizedOccupiedProduct_inner x (U ∘ B) ho a a).trans (ite_eq_left rfl)
    have hr : ‖ref‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, hp, RCLike.one_re]
    let I := tensorIso (V := coefficientSpace ι) (W := screenedSpace) U n
    have hi : ‖I.toContinuousLinearMap v‖ = ‖v‖ := I.norm_map v
    change ‖(tensorIso (V := coefficientSpace ι) (W := screenedSpace) U n).toContinuousLinearMap v‖ = ‖v‖ at hi
    rw [tensorIso_map, href] at hi
    rw [← hi]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hr.trans (one_pow 2).symm)
  have hcompare : ‖occupationProductAt x (V ∘ B) a - occupationProductAt x (U ∘ B) a‖ = ‖raw - ref‖ := by
    have hrr : ⟪raw, raw⟫_ℂ = ⟪occupationProductAt x (V ∘ B) a, occupationProductAt x (V ∘ B) a⟫_ℂ :=
      occupationProductAt_inner x (V ∘ B) (V ∘ B) a
    have hrf : ⟪raw, ref⟫_ℂ = ⟪occupationProductAt x (V ∘ B) a, occupationProductAt x (U ∘ B) a⟫_ℂ :=
      occupationProductAt_inner x (V ∘ B) (U ∘ B) a
    have hff : ⟪ref, ref⟫_ℂ = ⟪occupationProductAt x (U ∘ B) a, occupationProductAt x (U ∘ B) a⟫_ℂ :=
      occupationProductAt_inner x (U ∘ B) (U ∘ B) a
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hrr, hrf, hff]
  have hdegree : n = a.sum (fun _ k => k) := by
    change (occupationList a).length = _
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  dsimp only
  rw [← hdegree, hcompare, ← hraw, ← href]
  let D := tensorMap (V := coefficientSpace ι) (W := screenedSpace) V n -
    tensorMap (V := coefficientSpace ι) (W := screenedSpace) U.toContinuousLinearMap n
  change ‖D v‖ ≤ _
  refine (D.le_opNorm v).trans ?_
  rw [hnorm, mul_one]
  exact tensorMap_near_norm U.norm_toContinuousLinearMap_le hε hVU n

end QG.Scalar.Records
