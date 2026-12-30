import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedRemainder
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalFree
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorCommuted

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

open private radial_projected_remainder from QG.Scalar.Geometry.Radial.Evolution.RadialProjectedRemainder

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The physical TT projection of each higher native momentum word
preserves its no-loss split into the same six frozen principal terms
and a remainder at the input phase order. -/
theorem radial_affine_tensor_momentum_orderThree_projected_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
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
  obtain ⟨D,hD,hNative⟩ := HighScalar.OrderThree.radial_affine_tensor_momentum_commuted_price A hK m hm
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
