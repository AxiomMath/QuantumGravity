import QG.Scalar.Geometry.Radial.Regularity.RadialHigherRawRows
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeProjectedRemainder
import QG.Scalar.Geometry.Radial.Regularity.RadialRateWordIdentification
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeScalarCommuted
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorGradientProjected

/-! Ordered physical scalar and tensor ADM rates with the original
frozen principal row at higher phase order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Fields
open private projected_spatial_word_weak from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull
open private radial_native_spatial_words from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFourierRate
open private radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Scalar remainders in the completed smooth affine rate itself. -/
theorem radial_affine_scalar_physical_remainder_orderThree (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z}, SmoothEnergy w → SmoothEnergy z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      ∀ b (l : List Axis), l.length ≤ m → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m w ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField z sc b) l -
          radialFrozenPhysicalRow A t w sc b l := by
  obtain ⟨B,hB,hRates⟩ := HighScalar.OrderThree.radial_affine_scalar_commuted_price A hK m hm
  obtain ⟨_,_,hJets⟩ := HighScalar.radial_affine_scalar_generator_jet_price A hK 6 le_rfl
  refine ⟨B,hB,fun t ht w z hw hz hRate b l hl => ?_⟩
  obtain ⟨X,hXD,_,hRem⟩ := hRates t ht w hw
  obtain ⟨Y,hY,hYD⟩ := hJets t ht w hw b
  have he : Y = X b := funext fun x => (hYD x).unique (hXD b x)
  let H : SpatialLpJets 2 m (X b) := by
    rw [← he]
    exact ⟨hY.smooth, fun l hl => (hY.bound l (hl.trans (by omega))).1⟩
  let U (l : List Axis) (hl : l.length ≤ m) := (H.mem l hl).toLp (spatialDerivative (X b) l)
  have hW : RadialWeakWords U := radial_native_spatial_words H
  have h0 : radialLinearWord (coordinates 6 z) sc b [] (by simp) = U [] (by simp) :=
    hRate.scalar b (X b) H.value (hXD b)
  have hId := radial_physical_word_identified hz sc b U hW h0 l hl
  have hA : spatialDerivative (X b) l =ᵐ[volume] spatialDerivative (radialPhysicalField z sc b) l :=
    ((H.mem l hl).coeFn_toLp).symm.trans hId
  have hEq : HighScalar.NoLoss.scalarCommutedPrincipal A t w b l = radialFrozenPhysicalRow A t w sc b l := by
    have hV := velocity_smooth_order hw sc
    have hQ (k : Axis) (n : ℕ) := partialD_smooth (position_smooth_order hw sc (n+1)) k
    funext x
    cases b <;> simp only [HighScalar.NoLoss.scalarCommutedPrincipal, radialFrozenPhysicalRow,
      radialPhysicalField, radial_word_partialD hV, radial_word_partialD (hQ _), add_comm]
  obtain ⟨hM,hP⟩ := hRem b l hl
  refine ⟨hM.toLp _, (Lp.norm_toLp _ hM).trans_le hP, hM.coeFn_toLp.trans ?_⟩
  filter_upwards [hA] with x hx
  simp only [Pi.sub_apply, hx, hEq]

/-- Tensor momentum remainders in the completed smooth affine rate. -/
theorem radial_affine_tensor_momentum_physical_remainder_orderThree (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z}, SmoothEnergy w → SmoothEnergy z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      ∀ i j (l : List Axis), l.length ≤ m → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m w ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField z (tt i j) none) l -
          radialFrozenPhysicalRow A t w (tt i j) none l := by
  obtain ⟨B,hB,hMain⟩ := radial_affine_tensor_momentum_orderThree_projected_price A hK hm
  refine ⟨B,hB,fun t ht w z hw hz hRate i j l hl => ?_⟩
  obtain ⟨V,hV,hVD,hRem⟩ := hMain t ht w hw
  let U (l : List Axis) (hl : l.length ≤ m) := spatialTT.starProjection
    (spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (V (i,j)) l x)
      (fun i j => (hV (i,j)).mem l hl)) (i,j)
  have hW : RadialWeakWords U := projected_spatial_word_weak (fun i j => hV (i,j)) i j
  obtain ⟨_,_,hSix⟩ := radial_affine_tensor_momentum_projected_price A hK (m := 6) le_rfl
  obtain ⟨V₆,hV₆,hVD₆,_⟩ := hSix t ht w hw
  have hEq₆ (i j : Axis) : V₆ (i,j) = V (i,j) :=
    funext fun x => (hVD₆ i j x).unique (hVD i j x)
  have h0 : radialLinearWord (coordinates 6 z) (tt i j) none [] (by simp) = U [] (by simp) :=
    congrArg (fun M : TensorL2 => M (i,j)) (hRate.momentum (fun i j => V (i,j))
      (fun i j => hEq₆ i j ▸ hV₆ (i,j)) hVD)
  have hId := radial_physical_word_identified hz (tt i j) none U hW h0 l hl
  obtain ⟨R,hR,hRead⟩ := hRem l hl
  refine ⟨R (i,j),hR (i,j),?_⟩
  filter_upwards [hRead i j,hId] with x h₁ h₂
  have hFree : ∀ b, radialFreeTensorWord w l b (i,j) =
      spatialDerivative (radialPhysicalField w (tt i j) b) l := by
    intro b
    cases b <;> rfl
  have hEq (k : Axis) :
      radialPrincipalWeight A t x (tt k k) (some k) = radialPrincipalWeight A t x (tt i j) (some k) := rfl
  have hP : ∑ k, (radialTensorMomentumPrincipal A t w l true k x i j +
      radialTensorMomentumPrincipal A t w l false k x i j) =
        radialFrozenPhysicalRow A t w (tt i j) none l x := by
    simp only [radialTensorMomentumPrincipal, radialFrozenPhysicalRow, Matrix.of_apply,
      hFree, hEq, ite_true, Bool.false_eq_true, ite_false]
  exact (eq_sub_iff_add_eq.mpr ((congrArg (R (i,j) x + ·) hP).symm.trans (h₁.symm.trans h₂)))

/-- Tensor configuration-gradient remainders in the completed smooth affine rate. -/
theorem radial_affine_tensor_gradient_physical_remainder_orderThree (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a : Axis) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z}, SmoothEnergy w → SmoothEnergy z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      ∀ i j (l : List Axis), l.length ≤ m → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m w ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField z (tt i j) (some a)) l -
          radialFrozenPhysicalRow A t w (tt i j) (some a) l := by
  obtain ⟨B,hB,hMain⟩ := HighScalar.OrderThree.radial_affine_tensor_metric_gradient_projected_price A hK hm a
  refine ⟨B,hB,fun t ht w z hw hz hRate i j l hl => ?_⟩
  obtain ⟨N,hN,U,hD,hZero,hWeak,hRem⟩ := hMain t ht w hw
  let V (l : List Axis) (hl : l.length ≤ m) := U l hl (i,j)
  have hW : RadialWeakWords V := hWeak i j
  have h0 : radialLinearWord (coordinates 6 z) (tt i j) (some a) [] (by simp) =
      V [] (by simp) := (hRate.gradient a N hN hD i j).trans
        (congrArg (fun M : TensorL2 => M (i,j)) hZero).symm
  have hId := radial_physical_word_identified hz (tt i j) (some a) V hW h0 l hl
  obtain ⟨R,hR,hRead⟩ := hRem l hl
  refine ⟨R (i,j),hR (i,j),?_⟩
  filter_upwards [hRead i j,hId] with x h₁ h₂
  have hFree : ∀ b, radialFreeTensorWord w l b (i,j) =
      spatialDerivative (radialPhysicalField w (tt i j) b) l := by
    intro b
    cases b <;> rfl
  have hP : ∑ k : Option Axis, radialTensorMetricPrincipal A t w l a k x i j =
        radialFrozenPhysicalRow A t w (tt i j) (some a) l x := by
    simp only [Fintype.sum_option, radialTensorMetricPrincipal, radialFrozenPhysicalRow,
      Matrix.of_apply, hFree]
  exact (eq_sub_iff_add_eq.mpr ((congrArg (R (i,j) x + ·) hP).symm.trans (h₁.symm.trans h₂)))

/-- One relative (X_m) bound for every physical component of the
actual screened affine rate, uniformly on a compact family of dates. -/
private theorem radial_affine_physical_remainder_at_lower_order (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z}, SmoothEnergy w → SmoothEnergy z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      ∀ c b (l : List Axis), l.length ≤ m → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m w ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField z c b) l -
          radialFrozenPhysicalRow A t w c b l := by
  obtain ⟨Bs,hBs,hS⟩ := radial_affine_scalar_physical_remainder_orderThree A hK hm
  obtain ⟨Bm,hBm,hM⟩ := radial_affine_tensor_momentum_physical_remainder_orderThree A hK hm
  choose Bg hBg hG using fun a => radial_affine_tensor_gradient_physical_remainder_orderThree A hK hm a
  let B := Bs + Bm + ∑ a, Bg a
  have hg : 0 ≤ ∑ a, Bg a := Finset.sum_nonneg fun a _ => hBg a
  have hBs' : Bs ≤ B := by dsimp only [B]; linarith
  have hBm' : Bm ≤ B := by dsimp only [B]; linarith
  have hBg' (a : Axis) : Bg a ≤ B := (Finset.single_le_sum (fun a _ => hBg a)
    (Finset.mem_univ a)).trans (by dsimp only [B]; linarith)
  refine ⟨B,hBs.trans hBs',fun t ht w z hw hz hRate c b l hl => ?_⟩
  rcases c with ⟨i,j⟩ | ⟨⟩
  · cases b with
    | none =>
      obtain ⟨R,hR,hEq⟩ := hM t ht hw hz hRate i j l hl
      exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right hBm' (xNorm_nonneg _ _)),hEq⟩
    | some a =>
      obtain ⟨R,hR,hEq⟩ := hG a t ht hw hz hRate i j l hl
      exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right (hBg' a) (xNorm_nonneg _ _)),hEq⟩
  · obtain ⟨R,hR,hEq⟩ := hS t ht hw hz hRate b l hl
    exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right hBs' (xNorm_nonneg _ _)),hEq⟩

/-- A common compact-date order-three estimate for the selected scalar and spatially
TT-projected tensor affine physical rows with the original frozen principal row. -/
theorem radial_affine_physical_remainder_orderThree (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z}, SmoothEnergy w → SmoothEnergy z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      ∀ c b (l : List Axis), l.length ≤ 3 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 3 w ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField z c b) l -
          radialFrozenPhysicalRow A t w c b l :=
  radial_affine_physical_remainder_at_lower_order A hK (by decide)

/-- The same physical scalar and TT-projected affine rate has a uniformly
bounded remainder in the order-two free energy norm. -/
theorem radial_affine_physical_remainder_orderTwo (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w z}, SmoothEnergy w → SmoothEnergy z →
      RadialAffinePhaseRate A t w (coordinates 6 z) →
      ∀ c b (l : List Axis), l.length ≤ 2 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 2 w ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField z c b) l -
          radialFrozenPhysicalRow A t w c b l :=
  radial_affine_physical_remainder_at_lower_order A hK (by decide)

end QG.Scalar.Geometry.Dirichlet
