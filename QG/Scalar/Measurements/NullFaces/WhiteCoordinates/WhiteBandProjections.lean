import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePrefixGraphs

/-! The half-open dyadic decomposition gives a single graph constant for
every finite truncation of any band-supported orthonormal family. -/

noncomputable section

open Set Submodule Filter MeasureTheory Function
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private whiteVal whiteBandWeight whiteBandWeight_nonneg from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
open private whiteCut whiteCut_pair whiteCut_supported whiteCut_weighted_mem whiteCut_weighted_val
  whiteDyadic_even whiteDyadic_disjoint whiteSupport_linear
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts

private theorem normSumSq_orthogonal {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (I : Finset ι) (x : ι → E)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪x i, x j⟫_𝕜 = 0) :
    ‖∑ i ∈ I, x i‖ ^ 2 = ∑ i ∈ I, ‖x i‖ ^ 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, norm_add_sq (𝕜 := 𝕜), inner_sum,
      Finset.sum_eq_zero fun j hj => h i (Finset.mem_insert_self i I) j
        (Finset.mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj)),
      RCLike.zero_re, mul_zero, add_zero, ih (fun j hj k hk =>
        h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))]

private def whiteFiniteProject {ι : Type*} (e : ι → realFrameSpace) (I : Finset ι)
    (u : realFrameSpace) : realFrameSpace :=
  ∑ i ∈ I, ⟪e i, u⟫_ℝ • e i

private theorem whiteFiniteProject_norm {ι : Type*} (e : ι → realFrameSpace)
    (he : Orthonormal ℝ e) (I : Finset ι) (u : realFrameSpace) :
    ‖whiteFiniteProject e I u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let x (i : ι) : realFrameSpace := ⟪e i, u⟫_ℝ • e i
  have horth (i : ι) (_ : i ∈ I) (j : ι) (_ : j ∈ I) (hij : i ≠ j) :
      ⟪x i, x j⟫_ℝ = 0 := by
    change ⟪⟪e i, u⟫_ℝ • e i, ⟪e j, u⟫_ℝ • e j⟫_ℝ = 0
    calc
      _ = ⟪e i, u⟫_ℝ * ⟪e i, ⟪e j, u⟫_ℝ • e j⟫_ℝ :=
        real_inner_smul_left (e i) _ _
      _ = ⟪e i, u⟫_ℝ * (⟪e j, u⟫_ℝ * ⟪e i, e j⟫_ℝ) :=
        congrArg (⟪e i, u⟫_ℝ * ·) (real_inner_smul_right (e i) (e j) _)
      _ = 0 := by rw [he.2 hij, mul_zero, mul_zero]
  change ‖∑ i ∈ I, x i‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [normSumSq_orthogonal (𝕜 := ℝ) I x horth]
  simpa only [x, norm_smul, he.1, mul_one] using he.sum_inner_products_le (s := I) u

private def dyadicCut (j : ℤ) (u : realFrameSpace) : realFrameSpace :=
  whiteCut (whiteDyadicBand j) (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) u

private theorem dyadicCut_supported (j : ℤ) (u : realFrameSpace) :
    WhiteSupported (whiteDyadicBand j) (dyadicCut j u) :=
  whiteCut_supported _ (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) u

private def dyadicCutGraph (w : Space3 → ℝ) (j : ℤ) (u : whiteWeightedDomain w) :
    whiteWeightedDomain w :=
  ⟨dyadicCut j u.val, whiteCut_weighted_mem _ (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) w u⟩

private theorem weightedBandOrthogonal {w : Space3 → ℝ}
    {s t : Set Space3} (hst : Disjoint s t) (u v : whiteWeightedDomain w)
    (hu : WhiteSupported s u.val) (hv : WhiteSupported t v.val) :
    ⟪whiteWeightedMap w u, whiteWeightedMap w v⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [whiteWeightedMap_ae w u, whiteWeightedMap_ae w v, hu, hv] with p h1 h2 h3 h4
  change ⟪whiteWeightedMap w u p, whiteWeightedMap w v p⟫_ℂ = 0
  by_cases hp : p ∈ s
  · rw [h2, h4 (fun h => Set.disjoint_left.mp hst hp h), smul_zero, inner_zero_right]
  · rw [h1, h3 hp, smul_zero, inner_zero_left]

private theorem weightedCutSquare_sum_le (w : Space3 → ℝ) (J : Finset ℤ) (u : whiteWeightedDomain w) :
    (∑ j ∈ J, ‖whiteWeightedMap w (dyadicCutGraph w j u)‖ ^ 2) ≤ ‖whiteWeightedMap w u‖ ^ 2 := by
  let F (j : ℤ) := whiteWeightedMap w (dyadicCutGraph w j u)
  have hsum : ‖∑ j ∈ J, F j‖ ^ 2 = ∑ j ∈ J, ‖F j‖ ^ 2 :=
    normSumSq_orthogonal (𝕜 := ℂ) J F fun i _ j _ hij => weightedBandOrthogonal
      (whiteDyadic_disjoint hij) (dyadicCutGraph w i u) (dyadicCutGraph w j u)
      (dyadicCut_supported i u.val) (dyadicCut_supported j u.val)
  change (∑ j ∈ J, ‖F j‖ ^ 2) ≤ _
  rw [← hsum]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  apply Lp.norm_le_norm_of_ae_le
  have ha : ∀ᵐ p ∂volume, ∀ j : ℤ, F j p = (whiteDyadicBand j).indicator (⇑(whiteWeightedMap w u)) p :=
    ae_all_iff.mpr fun j => whiteCut_weighted_val _ (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) w u
  filter_upwards [Lp.coeFn_finsetSum J F, ha] with p hp h
  rw [hp, Finset.sum_apply]
  by_cases hm : ∃ j ∈ J, p ∈ whiteDyadicBand j
  · obtain ⟨j, hj, hneg⟩ := hm
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [h j, Set.indicator_of_mem hneg]
    · intro i _ hij
      rw [h i, Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp (whiteDyadic_disjoint hij) hi hneg)]
  · have hz (j : ℤ) (hj : j ∈ J) : F j p = 0 :=
      (h j).trans (Set.indicator_of_notMem (fun hn => hm ⟨j, hj, hn⟩) _)
    have hsum0 : (∑ j ∈ J, F j p) = (0 : RealFrameFibre) := Finset.sum_eq_zero hz
    calc
      ‖∑ j ∈ J, F j p‖ = 0 :=
        (congrArg (fun a : RealFrameFibre => ‖a‖) hsum0).trans (norm_zero : ‖(0 : RealFrameFibre)‖ = 0)
      _ ≤ _ := norm_nonneg _

set_option maxHeartbeats 600000 in
private theorem oneBandProject {ι : Type*} (e : ι → realFrameSpace) (he : Orthonormal ℝ e)
    (I : Finset ι) (j : ℤ) (hs : ∀ i ∈ I, WhiteSupported (whiteDyadicBand j) (e i))
    {hbar : ℝ} (hh : 0 ≤ hbar) (u : whiteWeightedDomain (whiteGraphWeight hbar)) :
    ∃ h : whiteFiniteProject e I u.val ∈ whiteWeightedDomain (whiteGraphWeight hbar),
      ‖whiteWeightedMap _ ⟨whiteFiniteProject e I u.val, h⟩‖
        ≤ Real.sqrt 2 * ‖whiteWeightedMap _ (dyadicCutGraph _ j u)‖ := by
  let w := whiteGraphWeight hbar
  have hsup : WhiteSupported (whiteDyadicBand j) (whiteFiniteProject e I u.val) :=
    (whiteSupport_linear (whiteDyadicBand j)).sum_mem (fun i hi =>
      (whiteSupport_linear (whiteDyadicBand j)).smul_mem _ (hs i hi))
  obtain ⟨h, _, hbound⟩ := whiteWeighted_dyadic_vector hh _ hsup
  obtain ⟨hcut, hlo, _⟩ := whiteWeighted_dyadic_vector hh (dyadicCut j u.val)
    (dyadicCut_supported j u.val)
  have hp : whiteFiniteProject e I u.val = whiteFiniteProject e I (dyadicCut j u.val) := by
    unfold whiteFiniteProject
    apply Finset.sum_congr rfl
    intro i hi
    have hp := whiteCut_pair (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) (hs i hi) u.val
    exact congrArg (fun a : ℝ => a • e i) hp.symm
  have hn : ‖whiteFiniteProject e I u.val‖ ≤ ‖dyadicCut j u.val‖ := by
    rw [hp]
    exact whiteFiniteProject_norm e he I _
  have hlo' : whiteBandWeight hbar j * ‖dyadicCut j u.val‖ ≤
      ‖whiteWeightedMap w (dyadicCutGraph w j u)‖ := hlo
  refine ⟨h, hbound.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
  exact (mul_le_mul_of_nonneg_left hn (whiteBandWeight_nonneg hbar j)).trans hlo'

set_option maxHeartbeats 1000000 in
/-- A finite truncation of a band-supported orthonormal family has weighted operator
norm at most √2, uniformly over the selected finite subset and its band multiplicities. -/
theorem dyadicWhiteFiniteProject_bound {ι : Type*} (e : ι → realFrameSpace) (he : Orthonormal ℝ e)
    (band : ι → ℤ) (hband : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (e i))
    (I : Finset ι) {hbar : ℝ} (hh : 0 ≤ hbar) (u : whiteWeightedDomain (whiteGraphWeight hbar)) :
    ∃ h : whiteFiniteProject e I u.val ∈ whiteWeightedDomain (whiteGraphWeight hbar),
      ‖whiteWeightedMap _ ⟨whiteFiniteProject e I u.val, h⟩‖ ≤ Real.sqrt 2 * ‖whiteWeightedMap _ u‖ := by
  classical
  let w := whiteGraphWeight hbar
  let J := I.image band
  let block (j : ℤ) := I.filter (fun i => band i = j)
  let f (j : ℤ) := whiteFiniteProject e (block j) u.val
  have hf (j : ℤ) (i : ι) (hi : i ∈ block j) :
      WhiteSupported (whiteDyadicBand j) (e i) := (Finset.mem_filter.mp hi).2 ▸ hband i
  choose hdom hbound using fun j => oneBandProject e he (block j) j (hf j) hh u
  let v (j : ℤ) : whiteWeightedDomain w := ⟨f j, hdom j⟩
  have hsplit : (∑ j ∈ J, f j) = whiteFiniteProject e I u.val :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem band hi) _
  have hmem : whiteFiniteProject e I u.val ∈ whiteWeightedDomain w :=
    hsplit ▸ (whiteWeightedDomain w).sum_mem (fun j _ => hdom j)
  have hsplit' : (⟨whiteFiniteProject e I u.val, hmem⟩ : whiteWeightedDomain w) =
      ∑ j ∈ J, v j := Subtype.ext (by rw [Submodule.coe_sum, hsplit])
  refine ⟨hmem, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hv (j : ℤ) : WhiteSupported (whiteDyadicBand j) (v j).val := by
    change f j ∈ whiteSupport_linear (whiteDyadicBand j)
    exact (whiteSupport_linear (whiteDyadicBand j)).sum_mem fun i hi =>
      (whiteSupport_linear (whiteDyadicBand j)).smul_mem (⟪e i, u.val⟫_ℝ) (hf j i hi)
  rw [hsplit', map_sum, normSumSq_orthogonal (𝕜 := ℂ) J (fun j => whiteWeightedMap w (v j))
    (fun i _ j _ hij => weightedBandOrthogonal (whiteDyadic_disjoint hij) (v i) (v j) (hv i) (hv j)),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ∑ j ∈ J, 2 * ‖whiteWeightedMap w (dyadicCutGraph w j u)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound j) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weightedCutSquare_sum_le w J u) (by norm_num)

/-- Every prefix of a dyadic white basis is bounded in the physical graph. -/
theorem dyadicWhitePrefixGraphBound (b : WhiteBasis) (band : ℕ → ℤ)
    (hband : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i)) {hbar : ℝ} (hh : 0 ≤ hbar) :
    WhitePrefixGraphBound (whiteGraphWeight hbar) b (Real.sqrt 2) := by
  intro n u
  have hp : project b n u.val = whiteFiniteProject b (Finset.range n) u.val := by
    simp only [project, assemble, readout, whiteFiniteProject]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ⟪b i, u.val⟫_ℝ • b i) n
  obtain ⟨h, hP⟩ := dyadicWhiteFiniteProject_bound b b.orthonormal band hband (Finset.range n) hh u
  have h1 : ‖project b n u.val‖ ≤ ‖u.val‖ := hp ▸ whiteFiniteProject_norm b b.orthonormal _ _
  refine ⟨hp ▸ h, ?_⟩
  have h2 : ‖whiteWeightedMap _ ⟨project b n u.val, hp ▸ h⟩‖ ≤
      Real.sqrt 2 * ‖whiteWeightedMap _ u‖ :=
    (congrArg (fun x : whiteWeightedDomain (whiteGraphWeight hbar) => ‖whiteWeightedMap _ x‖)
      (Subtype.ext hp)).trans_le hP
  have hs : 1 ≤ Real.sqrt 2 := by norm_num
  unfold whiteGraphSize
  rw [mul_add]
  exact add_le_add (h1.trans (le_mul_of_one_le_left (norm_nonneg _) hs)) h2

end QG.Scalar.Laboratory
