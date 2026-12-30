import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalFree
import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossTensorCommuted

/-! The commuted physical momentum row after the spatial TT projection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Projecting a tensor with a priced error and finitely many principal
products adds just the projection commutators of those products. -/
private theorem radial_projected_remainder {ι : Type*} [Fintype ι]
    (N : Metric3) (F : ι → Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume)
    (hF : ∀ b i j, MemLp (fun x => F b x i j) 2 volume)
    {B D : ℝ} (hB : 0 ≤ B)
    (hE : ∀ i j, lpNorm (fun x => N x i j - ∑ b, F b x i j) 2 volume ≤ B)
    (hComm : ∀ b a, ‖(spatialTT.starProjection (spatialTensorL2 (F b) (hF b)) -
      spatialTensorL2 (F b) (hF b)) a‖ ≤ D) :
    ∃ R : TensorL2, (∀ a, ‖R a‖ ≤ Real.sqrt (Fintype.card RadialTensorIndex) * B +
      Fintype.card ι * D) ∧ ∀ i j,
      ⇑(spatialTT.starProjection (spatialTensorL2 N hN) (i,j)) =ᵐ[volume]
        fun x => R (i,j) x + ∑ b, F b x i j := by
  let E : Metric3 := fun x => Matrix.of fun i j => N x i j - ∑ b, F b x i j
  let hE₂ (i j : Axis) : MemLp (fun x => E x i j) 2 volume :=
    (hN i j).sub (memLp_finsetSum Finset.univ fun b _ => hF b i j)
  let L := spatialTensorL2 E hE₂
  let A := spatialTensorL2 N hN
  let P (b : ι) := spatialTensorL2 (F b) (hF b)
  let C (b : ι) := spatialTT.starProjection (P b) - P b
  let R := spatialTT.starProjection L + ∑ b, C b
  have hSum (U : ι → TensorL2) (a : RadialTensorIndex) :
      (∑ b, U b : TensorL2) a = ∑ b, U b a :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : RadialTensorIndex => QG.Approximation.RealL2) a) U Finset.univ
  have hP (i j : Axis) :
      ⇑((∑ b, P b : TensorL2) (i,j)) =ᵐ[volume] fun x => ∑ b, F b x i j := by
    rw [hSum]
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (f := fun b => P b (i,j)),
      eventually_all.mpr (fun b => spatialTensorL2_ae (hF b) i j)] with x hx he
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun b _ => he b)
  have hAL : A = L + ∑ b, P b := by
    ext ⟨i,j⟩ : 1
    change A (i,j) = L (i,j) + (∑ b, P b : TensorL2) (i,j)
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae hN i j, spatialTensorL2_ae hE₂ i j, hP i j,
      Lp.coeFn_add (L (i,j)) ((∑ b, P b : TensorL2) (i,j))] with x hn hl hp ha
    rw [show A (i,j) x = _ from hn, ha, Pi.add_apply, show L (i,j) x = _ from hl, hp]
    exact (sub_add_cancel _ _).symm
  have hProj : spatialTT.starProjection A = R + ∑ b, P b := by
    rw [hAL, map_add, map_sum]
    simp only [R, C, Finset.sum_sub_distrib]
    abel
  have hL : ‖L‖ ≤ Real.sqrt (Fintype.card RadialTensorIndex) * B := by
    rw [PiLp.norm_eq_of_L2]
    calc
      _ ≤ Real.sqrt (∑ _ : RadialTensorIndex, B ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        rintro ⟨i,j⟩ -
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (Lp.norm_toLp _ (hE₂ i j)).trans_le (hE i j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]
  refine ⟨R, fun a => ?_, fun i j => ?_⟩
  · change ‖spatialTT.starProjection L a + (∑ b, C b : TensorL2) a‖ ≤ _
    rw [hSum]
    calc
      _ ≤ ‖spatialTT.starProjection L a‖ + ∑ b, ‖C b a‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ Real.sqrt (Fintype.card RadialTensorIndex) * B + ∑ _ : ι, D :=
        add_le_add ((PiLp.norm_apply_le _ _).trans ((spatialTT.norm_starProjection_apply_le L).trans hL))
          (Finset.sum_le_sum fun b _ => hComm b a)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · change ⇑(spatialTT.starProjection A (i,j)) =ᵐ[volume] _
    rw [hProj]
    change ⇑(R (i,j) + (∑ b, P b : TensorL2) (i,j)) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (R (i,j)) ((∑ b, P b : TensorL2) (i,j)), hP i j] with x ha hp
    rw [ha, Pi.add_apply, hp]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The physical TT projection of each higher native momentum word
preserves its no-loss split into the same six frozen principal terms
and a remainder at the input phase order. -/
theorem radial_affine_tensor_momentum_projected_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w →
      ∃ (U : RadialTensorIndex → Function3) (hU : ∀ a, SpatialLpJets 2 m (U a)),
        (∀ i j x, HasDerivAt (fun s => units.kappa * (radialAffineGenerator A t w s x).momentum i j)
          (U (i,j) x) 0) ∧ ∀ l : List Axis, ∀ hl : l.length ≤ m,
          ∃ R : TensorL2, (∀ a, ‖R a‖ ≤ B * xNorm m w) ∧
            ∀ i j, ⇑(spatialTT.starProjection
              (spatialTensorL2 (fun x => Matrix.of fun i j => spatialDerivative (U (i,j)) l x)
                (fun i j => (hU (i,j)).mem l hl)) (i,j)) =ᵐ[volume]
              fun x => R (i,j) x + ∑ k, (radialTensorMomentumPrincipal A t w l true k x i j +
                radialTensorMomentumPrincipal A t w l false k x i j) := by
  obtain ⟨D,hD,hNative⟩ := HighScalar.NoLoss.radial_affine_tensor_momentum_commuted_price A hK m hm
  obtain ⟨C,hC,hPrincipal⟩ := radial_tensor_momentum_principal_commutators_at_order A hK m
  let d := (Fintype.card RadialTensorIndex : ℝ)
  let n := (Fintype.card (Bool × Axis) : ℝ)
  let B := Real.sqrt d * D + n * (d * (C * 2))
  have hB : 0 ≤ B := by dsimp only [B,d,n]; positivity
  refine ⟨B,hB,fun t ht w hw => ?_⟩
  obtain ⟨U,hUs,hUD,hRem⟩ := hNative t ht w hw
  let F (l : List Axis) (b : Bool × Axis) := radialTensorMomentumPrincipal A t w l b.1 b.2
  have hCC (l : List Axis) (hl : l.length ≤ m) (b : Bool × Axis) :
      ∃ hF : ∀ i j, MemLp (fun x => F l b x i j) 2 volume, ∀ a,
        ‖(spatialTT.starProjection (spatialTensorL2 (F l b) hF) - spatialTensorL2 (F l b) hF) a‖ ≤
          d * (C * (2 * xNorm m w)) := by
    rcases b with ⟨b,k⟩
    cases b with
    | false => exact hPrincipal t ht hw l hl k false
    | true => exact hPrincipal t ht hw l hl k true
  choose hF hCom using hCC
  let N (l : List Axis) : Metric3 := fun x => Matrix.of fun i j => spatialDerivative (U (i,j)) l x
  have hE (l : List Axis) (hl : l.length ≤ m) (i j : Axis) :
      MemLp (fun x => N l x i j - ∑ b, F l b x i j) 2 volume ∧
        lpNorm (fun x => N l x i j - ∑ b, F l b x i j) 2 volume ≤ D * xNorm m w := by
    have hq (k : Axis) (r : ℕ) :
        ContDiff ℝ r (partialD (position w (tt i j)) k) :=
      partialD_smooth (position_smooth_order hw _ (r+1)) k
    simpa only [N, F, radialTensorMomentumPrincipal, radialFreeTensorWord,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, add_comm,
      tensorEntry, Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false,
      radial_word_partialD (velocity_smooth_order hw _), radial_word_partialD (hq _),
      show ∀ k x, radialPrincipalWeight A t x (tt k k) (some k) =
        radialPrincipalWeight A t x (tt i j) (some k) from fun _ _ => rfl] using hRem i j l hl
  let hU (a : RadialTensorIndex) : SpatialLpJets 2 m (U a) :=
    ⟨hUs a, fun l hl => by
      rcases a with ⟨i,j⟩
      exact ((hE l hl i j).1.add (memLp_finsetSum Finset.univ (fun b _ => hF l hl b i j))).ae_eq
        (.of_forall fun x => sub_add_cancel _ _)⟩
  refine ⟨U,hU,hUD,fun l hl => ?_⟩
  obtain ⟨R,hR,hRead⟩ := radial_projected_remainder (N l) (F l)
    (fun i j => (hU (i,j)).mem l hl) (hF l hl)
    (mul_nonneg hD (xNorm_nonneg _ _)) (fun i j => (hE l hl i j).2) (hCom l hl)
  refine ⟨R,fun a => (hR a).trans_eq (by dsimp only [B,d,n]; ring), fun i j => ?_⟩
  simpa only [N,F,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,add_comm]
    using hRead i j

end QG.Scalar.Geometry.Dirichlet
