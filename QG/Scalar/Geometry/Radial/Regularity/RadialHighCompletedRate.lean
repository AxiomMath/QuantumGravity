import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFourierRate
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumRates
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarGeneratorRates
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMetricRates

/-! Higher regularity of the same screened affine rate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields
open private radial_native_spatial_words from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFourierRate
open private projected_spatial_word_weak from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Flow.FlowSelection

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem radial_selected_high_completed_rate (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ z : Amp, X m z ∧ xNorm m z ≤ B * xNorm (m+1) r.w ∧
        RadialSelectedPhaseRate r (coordinates 6 z) := by
  obtain ⟨Bsc,hBsc,Dsc,hDsc⟩ := HighScalar.selected_scalar_generator_jet_price
    (A := A) (C := C) hK hC m hm
  obtain ⟨Bm,hBm,Dm,hDm⟩ := HighScalar.selected_tensor_momentum_jet_price
    (A := A) (C := C) hK hC m hm
  obtain ⟨Bg,hBg,hG⟩ := HighScalar.radial_affine_tensor_metric_gradient_jet_price A hK hm
  let d := Real.sqrt (Fintype.card RadialTensorIndex)
  let B := Bsc + d * Bm + d * Bg
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨radialScreenedRateConstant m * B,
    mul_nonneg (radialScreenedRateConstant_nonneg m) hB, fun r => ?_⟩
  let W := xNorm (m+1) r.w
  have hW : 0 ≤ W := xNorm_nonneg _ _
  let S (a : Option Axis) := Dsc a r
  have hS (a : Option Axis) : SpatialLpJets 2 m (S a) :=
    ⟨(hDsc a r).1.smooth, fun l hl => ((hDsc a r).1.bound l hl).1⟩
  have hSD (a : Option Axis) := (hDsc a r).2
  let M (i j : Axis) := Dm r (i,j)
  have hM (i j : Axis) : SpatialLpJets 2 m (M i j) :=
    ⟨(hDm r i j).1.smooth, fun l hl => ((hDm r i j).1.bound l hl).1⟩
  have hMD (i j : Axis) := (hDm r i j).2
  choose N hN hND hNBound using fun a i j => hG r.t r.ht r.w r.hw a i j
  obtain ⟨D,hD,hDD,hDCurl⟩ := radial_selected_projected_configuration_curl hK hC r
  let T (V : Axis → Axis → Function3) (H : ∀ i j, SpatialLpJets 2 m (V i j))
      (l : List Axis) (hl : l.length ≤ m) := spatialTT.starProjection
    (spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (V i j) l x)
      (fun i j => (H i j).mem l hl))
  let U (c : Component) (b : Option Axis) (l : List Axis) (hl : l.length ≤ m) : PhysicalL2 :=
    match c, b with
    | .inr _, b => ((hS b).mem l hl).toLp (spatialDerivative (S b) l)
    | .inl ij, none => T M hM l hl ij
    | .inl ij, some a => T (N a) (hN a) l hl ij
  have hWeak (c : Component) (a : Option Axis) : RadialWeakWords (U c a) := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · cases a with
      | none => exact projected_spatial_word_weak hM i j
      | some a => exact projected_spatial_word_weak (hN a) i j
    · exact radial_native_spatial_words (hS a)
  have hDN (a : Axis) : D a = fun x => Matrix.of (fun i j => N a i j x) := by
    funext x
    ext i j
    exact (hDD a i j x).unique (hND a i j x)
  have hZero (a : Axis) : T (N a) (hN a) [] (by simp) =
      spatialTT.starProjection (spatialTensorL2 (D a) (hD a)) := by
    unfold T
    simp only [spatialDerivative, List.foldr_nil]
    congr 1
    generalize_proofs h
    congr
    exact (hDN a).symm
  have hCurl (c : Component) (a b : Axis) (q : Test) :
      ⟪scalarL2 (testD a q), U c (some b) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD b q), U c (some a) [] (by simp)⟫_ℝ := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · change ⟪scalarL2 (testD a q), T (N b) (hN b) [] (by simp) (i,j)⟫_ℝ =
        ⟪scalarL2 (testD b q), T (N a) (hN a) [] (by simp) (i,j)⟫_ℝ
      rw [hZero a, hZero b]
      exact hDCurl a b i j q
    · change ⟪scalarL2 (testD a q), U sc (some b) [] (by simp)⟫_ℝ =
        ⟪scalarL2 (testD b q), U sc (some a) [] (by simp)⟫_ℝ
      obtain ⟨V,hV,hV'⟩ := radial_selected_configuration_potential hK r sc
      have hEq (a : Axis) : S (some a) = partialD V a :=
        funext fun x => (hSD (some a) x).unique (hV' a x)
      have hDab : partialD (S (some b)) a = partialD (S (some a)) b := by
        rw [hEq b,hEq a]
        exact (partialD_comm hV a b).symm
      have hWords : U sc (some b) [a] (by simp; omega) =
          U sc (some a) [b] (by simp; omega) := by
        apply Lp.ext
        filter_upwards [((hS (some b)).mem [a] (by simp; omega)).coeFn_toLp,
          ((hS (some a)).mem [b] (by simp; omega)).coeFn_toLp] with x hx hy
        exact hx.trans ((congrFun hDab x).trans hy.symm)
      apply neg_injective
      rw [← hWeak sc (some b) a [] (by simp; omega) q,
        ← hWeak sc (some a) b [] (by simp; omega) q, hWords]
  have hTT (b : Option Axis) :
      WithLp.toLp 2 (fun ij : Axis × Axis => U (tt ij.1 ij.2) b [] (by simp)) ∈ spatialTT := by
    cases b with
    | none => exact spatialTT.starProjection_apply_mem _
    | some a => exact spatialTT.starProjection_apply_mem _
  have hTensor (V : Axis → Axis → Function3) (H : ∀ i j, SpatialLpJets 2 m (V i j))
      (l : List Axis) (hl : l.length ≤ m) {b : ℝ} (hb : 0 ≤ b)
      (hV : ∀ i j, lpNorm (spatialDerivative (V i j) l) 2 volume ≤ b * W)
      (i j : Axis) : ‖T V H l hl (i,j)‖ ≤ d * b * W := by
    let L := spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (V i j) l x)
      (fun i j => (H i j).mem l hl)
    have hL : ‖L‖ ≤ d * (b * W) := by
      rw [PiLp.norm_eq_of_L2]
      calc
        _ ≤ Real.sqrt (∑ _ : RadialTensorIndex, (b * W) ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          rintro ⟨i,j⟩ -
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (Lp.norm_toLp _ ((H i j).mem l hl)).trans_le (hV i j)
        _ = d * (b * W) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hb hW)]
    calc
      _ ≤ ‖spatialTT.starProjection L‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖L‖ := spatialTT.norm_starProjection_apply_le L
      _ ≤ _ := hL.trans_eq (by ring)
  have hU (c : Component) (a : Option Axis) (l : List Axis) (hl : l.length ≤ m) :
      ‖U c a l hl‖ ≤ B * W := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · cases a with
      | none =>
        exact (hTensor M hM l hl hBm (fun i j => ((hDm r i j).1.bound l hl).2) i j).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith [mul_nonneg hd hBg]) hW)
      | some a =>
        exact (hTensor (N a) (hN a) l hl hBg (fun i j => hNBound a i j l hl) i j).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith [mul_nonneg hd hBm]) hW)
    · exact ((Lp.norm_toLp _ ((hS a).mem l hl)).trans_le ((hDsc a r).1.bound l hl).2).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith [mul_nonneg hd hBm, mul_nonneg hd hBg]) hW)
  obtain ⟨z,hz,hPrice,hRows⟩ := radial_screened_amplitude_of_weak_rows_with_price hm U hWeak hCurl hTT
  refine ⟨z,hz,(hPrice (B * W) (mul_nonneg hB hW) hU).trans_eq (by ring),⟨?_,?_,?_⟩⟩
  · intro a V hV hDV
    have he : V = S a := funext fun x => (hDV x).unique (hSD a x)
    subst V
    exact hRows sc a [] (by simp)
  · intro V hV hDV
    have he : V = M := funext fun i => funext fun j => funext fun x =>
      (hDV i j x).unique (hMD i j x)
    subst V
    ext ⟨i,j⟩ : 1
    exact hRows (tt i j) none [] (by simp)
  · intro a V hV hDV i j
    have he : V = fun x => Matrix.of (fun k l => N a k l x) := by
      funext x
      ext k l
      exact (hDV k l x).unique (hND a k l x)
    subst V
    exact hRows (tt i j) (some a) [] (by simp)

/-- The actual order-six rate is represented by one smooth screened
amplitude at every date and on every smooth free direction. -/
theorem radial_affine_completed_rate_smooth (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ a : Amp, SmoothEnergy a ∧ RadialAffinePhaseRate A t w (coordinates 6 a) := by
  obtain ⟨C,hC,hDirs⟩ := radial_selected_direction_on_compact A (isCompact_singleton (x := t))
  obtain ⟨r,ht,he⟩ := hDirs t (mem_singleton t) w hw
  obtain ⟨_,_,hBase⟩ := radial_selected_high_completed_rate isCompact_singleton hC (m := 6) le_rfl
  obtain ⟨a,ha,_,hRate⟩ := hBase r
  refine ⟨a,fun m => ?_,by rw [← ht, ← he]; exact (radial_selected_phase_rate_iff_affine r _).1 hRate⟩
  have hm : 6 ≤ max m 6 := le_max_right _ _
  obtain ⟨_,_,hHigher⟩ := radial_selected_high_completed_rate isCompact_singleton hC hm
  obtain ⟨b,hb,_,hBRate⟩ := hHigher r
  have hb₆ := (lower_X hm hb).1
  have hEq := radial_affine_phase_rate_unique A r.t r.hw
    (coordinates_mem_freeSpace_of_order ha) (coordinates_mem_freeSpace_of_order hb₆)
    ((radial_selected_phase_rate_iff_affine r _).1 hRate)
    ((radial_selected_phase_rate_iff_affine r _).1 hBRate)
  have hAE := Canonical.SmallBranch.ae_eq_of_coordinates_eq ha hb₆ hEq
  exact (amplitude_congr (xWeight_congr hAE)).2 ((lower_X (le_max_left m 6) hb).1)

/-- On compact date sets, the original selected affine rate loses at most one
free energy order at every fixed order at least six. Uniqueness at order six
identifies this estimate on every smooth amplitude realizing that rate. -/
theorem radial_affine_completed_rate_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z : Amp}, SmoothEnergy w → X m z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      xNorm m z ≤ B * xNorm (m+1) w := by
  obtain ⟨C,hC,hDirs⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B,hB,hApprox⟩ := radial_selected_high_completed_rate hK hC hm
  refine ⟨B,hB,fun t ht w z hw hz hRate => ?_⟩
  obtain ⟨r,hr,he⟩ := hDirs t ht w hw
  obtain ⟨b,hb,hPrice,hBRate⟩ := hApprox r
  have hb₆ := (lower_X hm hb).1
  have hz₆ := (lower_X hm hz).1
  have hEq := radial_affine_phase_rate_unique A t hw
    (coordinates_mem_freeSpace_of_order hz₆) (coordinates_mem_freeSpace_of_order hb₆)
    hRate (by rw [← hr, ← he]; exact (radial_selected_phase_rate_iff_affine r _).1 hBRate)
  rw [xNorm_eq_of_ae _ (Canonical.SmallBranch.ae_eq_of_coordinates_eq hz₆ hb₆ hEq), ← he]
  exact hPrice

end QG.Scalar.Geometry.Dirichlet
