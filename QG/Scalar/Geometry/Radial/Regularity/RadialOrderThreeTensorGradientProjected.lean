import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorGradientCommuted
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeProjectedShiftStrain
import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedRemainder

/-! The full native tensor configuration-gradient variation in physical
TT rows at arbitrary fixed order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields
open private physical_tensor_add_smul projected_spatial_word_weak
  from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull
open private radial_projected_remainder from QG.Scalar.Geometry.Radial.Evolution.RadialProjectedRemainder

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The full selected native metric gradient has physical TT weak words.
Subtracting the four frozen principal products in each word leaves a
uniform physical Lebesgue L² error of order xNorm m in the input. -/
theorem tensor_metric_gradient_projected_price (hK : IsCompact K)
    (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a : Axis) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ (N : Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume)
        (U : (l : List Axis) → l.length ≤ m → TensorL2),
        (∀ i j x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
          (N x i j) 0) ∧
        U [] (Nat.zero_le m) = spatialTT.starProjection (spatialTensorL2 N hN) ∧
        (∀ p q i l (hl : (i :: l).length ≤ m) (g : Test),
          ⟪scalarL2 g, U (i :: l) hl (p,q)⟫_ℝ =
            -⟪scalarL2 (testD i g), U l (Nat.le_of_succ_le hl) (p,q)⟫_ℝ) ∧
        ∀ l hl, ∃ R : TensorL2, (∀ i : RadialTensorIndex, ‖R i‖ ≤ B * weight m r) ∧
          ∀ i j, ⇑(U l hl (i,j)) =ᵐ[volume] fun x =>
            R (i,j) x + ∑ b : Option Axis, radialTensorMetricPrincipal A r.t r.w l a b x i j := by
  choose B hB X hX using fun i : RadialTensorIndex =>
    tensor_metric_gradient_commuted_price (A := A) hK hC hm a i.1 i.2
  obtain ⟨D, hD, hPrincipal⟩ := radial_tensor_metric_principal_commutators_at_order A hK m
  obtain ⟨S, hS, hStrain⟩ := tangent_screened_strain_physical_order (A := A) hK hC hm
  let c := units.kappa⁻¹
  let B₀ := ∑ i, B i
  let D₀ : ℝ := (Fintype.card RadialTensorIndex : ℝ) * (D * 2)
  let C₀ : ℝ := Real.sqrt (Fintype.card RadialTensorIndex) * B₀ +
    (Fintype.card (Option Axis) : ℝ) * D₀
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg (fun i _ => hB i)
  refine ⟨C₀ + ‖c‖ * S, by dsimp only [C₀,D₀]; positivity, fun r => ?_⟩
  obtain ⟨hStr, V, hVzero, hVbound, hVweak⟩ := hStrain r a
  let F (l : List Axis) (b : Option Axis) := radialTensorMetricPrincipal A r.t r.w l a b
  have hP (l : List Axis) (hl : l.length ≤ m) (b : Option Axis) :=
    hPrincipal r.t r.ht r.hw l hl a b
  choose hFm hComm using hP
  let M (l : List Axis) : Metric3 :=
    fun x => Matrix.of fun i j => spatialDerivative (X (i,j) r) l x
  have hRem (l : List Axis) (hl : l.length ≤ m) (i j : Axis) :
      MemLp (fun x => M l x i j - ∑ b, F l b x i j) 2 volume ∧
        lpNorm (fun x => M l x i j - ∑ b, F l b x i j) 2 volume ≤ B₀ * weight m r := by
    have h := (hX (i,j) r).2.2 l hl
    have hle : B (i,j) ≤ B₀ := Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ (i,j))
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hle (weight_nonneg m r))⟩
  have hJet (i j : Axis) : SpatialLpJets 2 m (X (i,j) r) := by
    refine ⟨(hX (i,j) r).2.1, fun l hl => ?_⟩
    exact ((hRem l hl i j).1.add
      (memLp_finsetSum Finset.univ (fun b _ => hFm l hl b i j))).ae_eq
      (.of_forall fun x => sub_add_cancel _ _)
  let W (l : List Axis) (hl : l.length ≤ m) : TensorL2 := WithLp.toLp 2 fun ij => V ij.1 ij.2 l hl
  let U₀ (l : List Axis) (hl : l.length ≤ m) : TensorL2 :=
    spatialTT.starProjection (spatialTensorL2 (M l) (fun i j => (hJet i j).mem l hl))
  let U (l : List Axis) (hl : l.length ≤ m) := U₀ l hl + c • W l hl
  let N : Metric3 := fun x => Matrix.of fun i j =>
    X (i,j) r x + c * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x
  have hN (i j : Axis) : MemLp (fun x => N x i j) 2 volume :=
    (hJet i j).value.add ((hStr i j).const_smul c)
  refine ⟨N, hN, U, fun i j => (hX (i,j) r).1, ?_, ?_, ?_⟩
  · have he := physical_tensor_add_smul (fun i j => (hJet i j).value) hStr hN c
      (fun _ _ _ => rfl)
    rw [he, map_add, map_smul]
    change U₀ [] (Nat.zero_le m) + c • W [] (Nat.zero_le m) = _
    congr 2
    ext ⟨i,j⟩ : 1
    exact hVzero i j
  · intro p q i l hl g
    change ⟪scalarL2 g, U₀ (i :: l) hl (p,q) + c • V p q (i :: l) hl⟫_ℝ =
      -⟪scalarL2 (testD i g), U₀ l (Nat.le_of_succ_le hl) (p,q) +
        c • V p q l (Nat.le_of_succ_le hl)⟫_ℝ
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      projected_spatial_word_weak hJet p q i l hl g, hVweak p q i l hl g]
    ring
  · intro l hl
    have hComm' (b : Option Axis) (ij : RadialTensorIndex) :
        ‖(spatialTT.starProjection (spatialTensorL2 (F l b) (hFm l hl b)) -
          spatialTensorL2 (F l b) (hFm l hl b)) ij‖ ≤ D₀ * weight m r :=
      (hComm l hl b ij).trans_eq (by dsimp only [D₀,weight]; ring)
    obtain ⟨R, hR, hRead⟩ := radial_projected_remainder (M l) (F l)
      (fun i j => (hJet i j).mem l hl) (hFm l hl)
      (mul_nonneg hB₀ (weight_nonneg m r)) (fun i j => (hRem l hl i j).2) hComm'
    refine ⟨R + c • W l hl, fun i => ?_, fun i j => ?_⟩
    · change ‖R i + c • V i.1 i.2 l hl‖ ≤ _
      exact ((norm_add_le _ _).trans (add_le_add (hR i)
        ((norm_smul c (V i.1 i.2 l hl)).trans_le
          (mul_le_mul_of_nonneg_left (hVbound _ _ l hl) (norm_nonneg c))))).trans_eq
        (by dsimp only [C₀]; ring)
    · change ⇑(U₀ l hl (i,j) + c • W l hl (i,j)) =ᵐ[volume] _
      filter_upwards [hRead i j, Lp.coeFn_add (U₀ l hl (i,j)) (c • W l hl (i,j)),
        Lp.coeFn_add (R (i,j)) (c • W l hl (i,j))] with x hr hu hv
      rw [hu, Pi.add_apply, hr]
      change _ = (R (i,j) + c • W l hl (i,j)) x + _
      rw [hv, Pi.add_apply]
      ring

/-- The physical weak TT words of the literal affine tensor metric
gradient, with uniform same-order remainder bounds on each compact
date family. -/
theorem radial_affine_tensor_metric_gradient_projected_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a : Axis) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w →
      ∃ (N : Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume)
        (U : (l : List Axis) → l.length ≤ m → TensorL2),
        (∀ i j x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ *
          (radialAffineGenerator A t w s y).metric i j) a x) (N x i j) 0) ∧
        U [] (Nat.zero_le m) = spatialTT.starProjection (spatialTensorL2 N hN) ∧
        (∀ p q i l (hl : (i :: l).length ≤ m) (g : Test),
          ⟪scalarL2 g, U (i :: l) hl (p,q)⟫_ℝ =
            -⟪scalarL2 (testD i g), U l (Nat.le_of_succ_le hl) (p,q)⟫_ℝ) ∧
        ∀ l hl, ∃ R : TensorL2, (∀ i : RadialTensorIndex, ‖R i‖ ≤ B * xNorm m w) ∧
          ∀ i j, ⇑(U l hl (i,j)) =ᵐ[volume] fun x =>
            R (i,j) x + ∑ b : Option Axis, radialTensorMetricPrincipal A t w l a b x i j := by
  obtain ⟨C,hC,hSelected⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B,hB,hRows⟩ := tensor_metric_gradient_projected_price (A := A) hK hC hm a
  refine ⟨B,hB,fun t ht w hw => ?_⟩
  obtain ⟨r,hr,hw'⟩ := hSelected t ht w hw
  subst t
  subst w
  obtain ⟨N,hN,U,hD,hZero,hWeak,hRem⟩ := hRows r
  refine ⟨N,hN,U,fun i j x => ?_,hZero,hWeak,hRem⟩
  exact hD i j x

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
