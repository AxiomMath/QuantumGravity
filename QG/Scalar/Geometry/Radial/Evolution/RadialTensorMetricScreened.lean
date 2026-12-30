import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricCommuted

/-! The physical TT projection of the commuted tensor configuration
gradient with the stationary shift strain left as a separate addend. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- After removing the stationary shift strain, the projected tensor
configuration gradient differs from the four actual principal products
by a common relative order-six remainder in physical Lebesgue L². -/
theorem radial_tensor_metric_gradient_screened_price (hK : IsCompact K) (hC : 0 ≤ C) (a : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ (X : SelectedScalarDirection A K C → RadialTensorIndex → Function3)
      (hX : ∀ r i, SpatialLpJets 2 6 (X r i)),
      (∀ r i j x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (X r (i,j) x + units.kappa⁻¹ * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x) 0) ∧
      ∀ (r : SelectedScalarDirection A K C) (l : List Axis) (hl : l.length ≤ 6),
        ∃ R : TensorL2, (∀ i : RadialTensorIndex, ‖R i‖ ≤ B * r.weight) ∧
          ∀ i j, ⇑(spatialTT.starProjection
            (spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (X r (i,j)) l x)
              (fun i j => (hX r (i,j)).mem l hl)) (i,j)) =ᵐ[volume] fun x =>
            R (i,j) x + ∑ b : Option Axis, radialTensorMetricPrincipal A r.t r.w l a b x i j := by
  choose B hB X hX using fun i : RadialTensorIndex =>
    SelectedScalarDirection.tensor_metric_gradient_commuted_price (A := A) hK hC a i.1 i.2
  obtain ⟨D, hD, hPrincipal⟩ := radial_tensor_metric_principal_commutators_on_compact A hK
  let X₀ (r : SelectedScalarDirection A K C) (i : RadialTensorIndex) := X i r
  let F (r : SelectedScalarDirection A K C) (l : List Axis) (b : Option Axis) :=
    radialTensorMetricPrincipal A r.t r.w l a b
  let N (r : SelectedScalarDirection A K C) (l : List Axis) : Metric3 :=
    fun x => Matrix.of fun i j => spatialDerivative (X₀ r (i,j)) l x
  let E (r : SelectedScalarDirection A K C) (l : List Axis) : Metric3 :=
    fun x => Matrix.of fun i j => N r l x i j - ∑ b, F r l b x i j
  have hE (r : SelectedScalarDirection A K C) (l : List Axis) (hl : l.length ≤ 6) (i j : Axis) :
      MemLp (fun x => E r l x i j) 2 volume ∧ lpNorm (fun x => E r l x i j) 2 volume ≤ B (i,j) * r.weight :=
    (hX (i,j) r).2.2 l hl
  have hF (r : SelectedScalarDirection A K C) (l : List Axis) (hl : l.length ≤ 6) (b : Option Axis) :=
    hPrincipal r.t r.ht r.hw l hl a b
  choose hFm hFP using hF
  have hJet (r : SelectedScalarDirection A K C) (i : RadialTensorIndex) : SpatialLpJets 2 6 (X₀ r i) := by
    rcases i with ⟨i,j⟩
    refine ⟨(hX (i,j) r).2.1, fun l hl => ?_⟩
    have hm := (hE r l hl i j).1.add
      (memLp_finsetSum Finset.univ (fun b _ => hFm r l hl b i j))
    exact hm.ae_eq (.of_forall fun x => by
      change N r l x i j - (∑ b, F r l b x i j) + (∑ b, F r l b x i j) = N r l x i j
      rw [sub_add_cancel])
  let B₀ : ℝ := Real.sqrt (∑ i, B i ^ 2)
  let B₁ : ℝ := (Fintype.card RadialTensorIndex : ℝ) * (D * 2)
  refine ⟨B₀ + (Fintype.card (Option Axis) : ℝ) * B₁, by positivity, X₀, hJet,
    fun r i j => (hX (i,j) r).1, fun r l hl => ?_⟩
  let U := spatialTensorL2 (N r l) (fun i j => (hJet r (i,j)).mem l hl)
  let V := spatialTensorL2 (E r l) (fun i j => (hE r l hl i j).1)
  let P (b : Option Axis) := spatialTensorL2 (F r l b) (hFm r l hl b)
  let Q (b : Option Axis) := spatialTT.starProjection (P b) - P b
  let R := spatialTT.starProjection V + ∑ b, Q b
  have hSum (G : Option Axis → TensorL2) (i : RadialTensorIndex) :
      (∑ b, G b : TensorL2) i = ∑ b, G b i :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RadialTensorIndex => QG.Approximation.RealL2) i) G Finset.univ
  have hP (i j : Axis) : ⇑((∑ b, P b : TensorL2) (i,j)) =ᵐ[volume]
      fun x => ∑ b, F r l b x i j := by
    rw [hSum]
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (f := fun b => P b (i,j)),
      eventually_all.mpr (fun b => spatialTensorL2_ae (hFm r l hl b) i j)] with x hx he
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun b _ => he b)
  have hUV : U = V + ∑ b, P b := by
    ext ⟨i,j⟩ : 1
    change U (i,j) = V (i,j) + (∑ b, P b : TensorL2) (i,j)
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae (fun i j => (hJet r (i,j)).mem l hl) i j,
      spatialTensorL2_ae (fun i j => (hE r l hl i j).1) i j, hP i j,
      Lp.coeFn_add (V (i,j)) ((∑ b, P b : TensorL2) (i,j))] with x hu hv hp ha
    rw [show U (i,j) x = _ from hu, ha, Pi.add_apply, show V (i,j) x = _ from hv, hp]
    change _ = _ - (∑ b, F r l b x i j) + (∑ b, F r l b x i j)
    rw [sub_add_cancel]
    rfl
  have hProj : spatialTT.starProjection U = R + ∑ b, P b := by
    rw [hUV, map_add, map_sum]
    simp only [R, Q, Finset.sum_sub_distrib]
    abel
  have hV : ‖V‖ ≤ B₀ * r.weight := by
    rw [PiLp.norm_eq_of_L2]
    calc
      _ ≤ Real.sqrt (∑ i, (B i * r.weight) ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        rintro ⟨i,j⟩ -
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (Lp.norm_toLp _ (hE r l hl i j).1).trans_le (hE r l hl i j).2
      _ = _ := by
        dsimp only [B₀]
        simp only [mul_pow, ← Finset.sum_mul]
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _, Real.sqrt_sq r.weight_nonneg]
  refine ⟨R, fun i => ?_, fun i j => ?_⟩
  · change ‖spatialTT.starProjection V i + (∑ b, Q b : TensorL2) i‖ ≤ _
    rw [hSum]
    have hQ (b : Option Axis) : ‖Q b i‖ ≤ B₁ * r.weight :=
      (hFP r l hl b i).trans_eq (by dsimp only [B₁, SelectedScalarDirection.weight]; ring)
    calc
      _ ≤ ‖spatialTT.starProjection V i‖ + ∑ b, ‖Q b i‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ B₀ * r.weight + ∑ _ : Option Axis, B₁ * r.weight :=
        add_le_add ((PiLp.norm_apply_le _ _).trans ((spatialTT.norm_starProjection_apply_le V).trans hV))
          (Finset.sum_le_sum fun b _ => hQ b)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · change ⇑(spatialTT.starProjection U (i,j)) =ᵐ[volume] _
    rw [hProj]
    change ⇑(R (i,j) + (∑ b, P b : TensorL2) (i,j)) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (R (i,j)) ((∑ b, P b : TensorL2) (i,j)), hP i j] with x ha hp
    rw [ha, Pi.add_apply, hp]

end QG.Scalar.Geometry.Dirichlet
