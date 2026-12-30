import QG.Scalar.Laboratory.Resets.PathResetDyadicSlices
import QG.Scalar.Laboratory.Resets.PathResetCubicMass

/-! Uniform dyadic coefficient moments of the actual masked reset tensor. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private whiteWeighted_const from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
open private whiteCut_pair whiteDyadic_even from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
open private dyadicCut dyadicCutGraph dyadicCut_supported weightedCutSquare_sum_le
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandProjections
open private resetMask_cubicMass from QG.Scalar.Laboratory.Resets.PathResetCubicMass

set_option maxHeartbeats 1200000 in
private theorem resetDyadicAnalysis (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (q n : ℕ) (u : whiteWeightedDomain (fun p => (1 + ‖p‖)^q)) :
    (∑ i ∈ Finset.range n, ((1 + (2 : ℝ)^band i) ^ q * ⟪b i, u.val⟫_ℝ)^2) ≤
      ‖whiteWeightedMap _ u‖^2 := by
  classical
  let w (p : Space3) := (1 + ‖p‖)^q
  let I := Finset.range n
  let J := I.image band
  let block (j : ℤ) := I.filter (fun i => band i = j)
  let F (i : ℕ) := ((1 + (2 : ℝ)^band i) ^ q * ⟪b i, u.val⟫_ℝ)^2
  have hsum : (∑ j ∈ J, ∑ i ∈ block j, F i) = ∑ i ∈ I, F i :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem band hi) _
  have hblock (j : ℤ) : (∑ i ∈ block j, F i) ≤ ‖whiteWeightedMap w (dyadicCutGraph w j u)‖^2 := by
    let B : ℝ := (1 + (2 : ℝ)^j)^q
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hEq (i : ℕ) (hi : i ∈ block j) : F i = B^2 * ⟪b i, dyadicCut j u.val⟫_ℝ^2 := by
      have hj := (Finset.mem_filter.mp hi).2
      have h := whiteCut_pair (measurableSet_whiteDyadicBand j) (whiteDyadic_even j)
        (hj ▸ hs i) u.val
      change ⟪b i, dyadicCut j u.val⟫_ℝ = ⟪b i, u.val⟫_ℝ at h
      change ((1 + (2 : ℝ)^band i) ^ q * ⟪b i, u.val⟫_ℝ)^2 = _
      rw [hj, mul_pow, h]
    have hBessel : (∑ i ∈ block j, ⟪b i, dyadicCut j u.val⟫_ℝ^2) ≤ ‖dyadicCut j u.val‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        b.orthonormal.sum_inner_products_le (s := block j) (dyadicCut j u.val)
    obtain ⟨hconst, hL⟩ := whiteWeighted_of_support (measurable_const (a := B)) zero_le_one
      (w := fun _ => B) (v := w) (s := whiteDyadicBand j) (fun p hp => by
        rw [abs_of_nonneg hB, one_mul, abs_of_nonneg (show 0 ≤ w p by dsimp [w]; positivity)]
        exact pow_le_pow_left₀ (by positivity)
          (add_le_add_right hp.1 1) _) (dyadicCutGraph w j u) (dyadicCut_supported j u.val)
    rw [whiteWeighted_const, norm_smul, Real.norm_of_nonneg hB, one_mul] at hL
    rw [Finset.sum_congr rfl hEq, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hBessel (sq_nonneg B)).trans (by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hL 2)
  change (∑ i ∈ I, F i) ≤ _
  rw [← hsum]
  exact (Finset.sum_le_sum fun j _ => hblock j).trans (weightedCutSquare_sum_le w J u)

private theorem resetMovedDyadicAnalysis (b₀ : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i))
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (K : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ K] (hU : ∀ x, U x - x ∈ K) (q : ℕ)
    (hK : K ≤ whiteWeightedDomain (fun p => (1 + ‖p‖)^q)) :
    let w (p : Space3) := (1 + ‖p‖)^q
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ n (u : whiteWeightedDomain w),
      (∑ i ∈ Finset.range n,
        ((1 + (2 : ℝ)^band i) ^ q * ⟪whiteBasisMove b₀ U i, u.val⟫_ℝ)^2) ≤
          Q^2 * whiteGraphSize w u^2 := by
  intro w
  obtain ⟨Q, hQ, _, hInv⟩ := whiteGraph_orthogonal_transport K hK U hU
  refine ⟨Q, zero_le_one.trans hQ, fun n u => ?_⟩
  obtain ⟨hv, hb⟩ := hInv u
  let v : whiteWeightedDomain w := ⟨U.symm u.val, hv⟩
  have he (i : ℕ) : ⟪whiteBasisMove b₀ U i, u.val⟫_ℝ = ⟪b₀ i, v.val⟫_ℝ := by
    change ⟪U (b₀ i), u.val⟫_ℝ = ⟪b₀ i, U.symm u.val⟫_ℝ
    exact (congrArg (fun x : realFrameSpace => ⟪U (b₀ i), x⟫_ℝ)
      (U.apply_symm_apply u.val).symm).trans (U.inner_map_map (b₀ i) (U.symm u.val))
  simp_rw [he]
  refine (resetDyadicAnalysis b₀ band hs q n v).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_left (norm_nonneg v.val)).trans hb) 2

private theorem resetLabelMoment_power {f : Amp} (hf : Amplitude f) (q : ℕ)
    (hF : Amplitude (weightAmp (labelWeight (q+1)) f)) (a : Component) :
    Integrable (fun p : Space3 => (1 + ‖p‖^2)^(q+1) * ‖f p a‖^2) := by
  let g (p : Space3) := (((1 + ‖p‖)^(q+1) : ℝ) : ℂ) * f p a
  have hm : AEStronglyMeasurable g volume := by
    apply AEStronglyMeasurable.mul _ (hf.1 a).aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hcmp (p : Space3) : (1 + ‖p‖)^(q+1) ≤ labelWeight (q+1) p := by
    unfold labelWeight
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
      (Real.rpow_nonneg (norm_nonneg p) (-3/4 : ℝ)))
  have hg : MemLp g 2 volume := (hF.1 a).norm.mono' hm (ae_of_all _ fun p => by
    simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (1 + ‖p‖)^(q+1) by positivity),
      Real.norm_of_nonneg ((by positivity : 0 ≤ (1 + ‖p‖)^(q+1)).trans (hcmp p))]
    exact mul_le_mul_of_nonneg_right (hcmp p) (norm_nonneg _))
  refine (sqInt hg).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (((continuous_const.add (continuous_norm.pow 2)).pow (q+1)).aestronglyMeasurable).mul
      ((hf.1 a).aestronglyMeasurable.norm.pow 2)
  · rw [Real.norm_of_nonneg (by positivity)]
    simp only [g, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (1 + ‖p‖)^(q+1) by positivity), mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← pow_mul, Nat.mul_comm (q+1) 2, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg p]) _

private theorem resetDyadicHeadSlice {c : Constants} (b₀ : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i))
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (K : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ K] (hU : ∀ x, U x - x ∈ K) (q head : ℕ)
    (hK : K ≤ whiteWeightedDomain (fun p => (1 + ‖p‖)^q))
    (hhead : Amplitude (weightAmp (labelWeight (q+1)) (Boson.frame (whiteBasisMove b₀ U) head))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L → ∀ n,
      let T := comovingResetCoeff A hL (whiteBasisMove b₀ U)
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((1 + (2 : ℝ)^band i) ^ q * T head i j)^2) ≤ D / L := by
  let b := whiteBasisMove b₀ U
  obtain ⟨P, _, hAnalysis⟩ := resetMovedDyadicAnalysis b₀ band hs U K hU q hK
  obtain ⟨D, hD, hSlice⟩ := pathReset_comovingDyadicSlices (c := c) b head q
    (resetLabelMoment_power (frame_real b |>.1 head).1 q hhead)
  refine ⟨P^2 * D, by positivity, fun A L hL hL₁ n => ?_⟩
  obtain ⟨u, hu, hb⟩ := hSlice A hL hL₁
  dsimp only
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range n, P^2 * whiteGraphSize _ (u j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hCoeff (i : ℕ) : ⟪whiteBasisMove b₀ U i, (u j).val⟫_ℝ =
          comovingResetCoeff A hL (whiteBasisMove b₀ U) head i j := hu i j
      simpa only [hCoeff] using hAnalysis n (u j)
    _ ≤ P^2 * D / L := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb n) (sq_nonneg _)

set_option maxHeartbeats 1800000 in
/-- The actual masked cubic has one uniform three-leg coefficient budget
at every integer dyadic order. Each retained entry meets the fixed
reset head, so only the two outgoing legs require a kernel estimate. -/
theorem pathReset_comovingDyadicTensorMass {c : Constants} (b₀ : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b₀ i))
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (K : Submodule ℝ realFrameSpace)
    [FiniteDimensional ℝ K] (hU : ∀ x, U x - x ∈ K)
    (hK : ∀ j : ℕ, K ≤ whiteWeightedDomain (fun p => (1 + ‖p‖)^j))
    (m : ℕ) (hhead : ∀ i < m, ∀ j : ℕ,
      Amplitude (weightAmp (labelWeight j) (Boson.frame (whiteBasisMove b₀ U) i)))
    (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L → ∀ n,
      let B (i j k : Fin n) := resetMask (comovingResetCoeff A hL (whiteBasisMove b₀ U)) m i.val j.val k.val
      let w := fun i => 1 + (2 : ℝ)^band i
      (∑ i, ∑ j, ∑ k, (w i.val^d * w j.val^d * w k.val^d * B i j k)^2) ≤ D / L := by
  classical
  let w := fun i => 1 + (2 : ℝ)^band i
  let q := 2*d
  choose D hD hslice using fun i : Fin m =>
    resetDyadicHeadSlice (c := c) b₀ band hs U K hU q i.val (hK q) (hhead i.val i.isLt (q+1))
  let C := 3 * ∑ i : Fin m, (w i.val^d)^2 * (2 * D i)
  have hC : 0 ≤ C := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hD i))
  refine ⟨C, hC, fun A L hL hL₁ n => ?_⟩
  let T := comovingResetCoeff A hL (whiteBasisMove b₀ U)
  let Tw (i j k : ℕ) := w i^d * w j^d * w k^d * T i j k
  have hs₁ (i j k : ℕ) : Tw i j k = Tw j i k := by
    dsimp only [Tw, T, comovingResetCoeff]
    rw [A.swap₁]
    ring
  have hs₂ (i j k : ℕ) : Tw i j k = Tw i k j := by
    dsimp only [Tw, T, comovingResetCoeff]
    rw [A.swap₂]
    ring
  dsimp only
  have hMask (i j k : ℕ) : w i^d * w j^d * w k^d * resetMask T m i j k =
      resetMask Tw m i j k := by unfold resetMask; split <;> simp [Tw]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    (w i.val^d * w j.val^d * w k.val^d * resetMask T m i.val j.val k.val)^2) ≤ C / L
  simp_rw [hMask]
  refine (resetMask_cubicMass Tw hs₁ hs₂ m n).trans ?_
  have hpair (i j k : ℕ) : (Tw i j k)^2 ≤
      (w i^d)^2 * ((w j^q * T i j k)^2 + (w k^q * T i j k)^2) := by
    have hpow (a : ℕ) : w a^q = (w a^d)^2 := by rw [show q = d*2 by dsimp [q]; omega, pow_mul]
    rw [hpow j, hpow k]
    dsimp only [Tw]
    nlinarith only [mul_nonneg (sq_nonneg (w i^d * T i j k))
      (sq_nonneg ((w j^d)^2 - (w k^d)^2))]
  have hslice' (i : Fin m) :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (w k^q * T i.val j k)^2) ≤ D i / L := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j k, T i.val k j = T i.val j k from fun j k => A.swap₂ _ _ _]
    exact hslice i A hL hL₁ n
  dsimp only [C]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j ∈ Finset.range n,
    ∑ k ∈ Finset.range n, (Tw i j k)^2) m, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (w i.val^d)^2 * ((w j^q * T i.val j k)^2 + (w k^q * T i.val j k)^2) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpair i.val j k
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        ((add_le_add (hslice i A hL hL₁ n) (hslice' i)).trans_eq (by ring)) (sq_nonneg _)

end QG.Scalar.Laboratory
