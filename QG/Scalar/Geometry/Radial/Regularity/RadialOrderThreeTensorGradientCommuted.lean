import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricPrincipal
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorCommuted
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorGradientSplit
import QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

/-! Ordered words of the native tensor configuration gradient after
isolating the stationary shift strain. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientJets RateJets)

open private radial_word_add from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_word_sum radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice
open private finite_slot_price from QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private def metricInput (r : SelectedScalarDirection A K C) (a i j : Axis) : Option Axis → Function3
  | none => velocity r.w (tt i j)
  | some _ => partialD (position r.w (tt i j)) a

private def metricCoefficient (r : SelectedScalarDirection A K C) (i j : Axis) :
    Option Axis → Function3
  | none => fun x => radialPrincipalWeight A r.t x (tt i j) none
  | some k => (A.a r.t).2.2 k

private theorem metric_input_price (m : ℕ) (r : SelectedScalarDirection A K C)
    (a i j : Axis) (b : Option Axis) : RateJets m (2 * weight m r) (metricInput r a i j b) := by
  cases b
  · exact ⟨velocity_smooth_order r.hw _, fun l hl =>
      radial_velocity_word_l2 (m := m) l hl r.hw (tt i j)⟩
  · refine ⟨fun n => partialD_smooth (position_smooth_order r.hw (tt i j) (n+1)) a,
      fun l hl => ?_⟩
    have h := radial_position_word_l2 (m := m) (l ++ [a]) (by simp)
      (by simp only [List.length_append, List.length_singleton]; omega) r.hw (tt i j)
    simpa only [metricInput, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil, weight] using h

private theorem tensor_metric_coefficient_jets (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    ∃ B ≥ 0, ∀ (r : SelectedScalarDirection A K C) b,
      CoefficientJets m B (metricCoefficient r i j b) := by
  obtain ⟨D,hD,hShift⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK m
  obtain ⟨E,hE,_,hFlux⟩ := flux_coeff_ray (A := A) hK hC hm 0 0
  refine ⟨max D E,hD.trans (le_max_left _ _),fun r b => ?_⟩
  cases b with
  | some k =>
    refine ⟨((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (true,some k))).1,
      fun l hl x => ?_⟩
    exact ((hShift r.t r.ht (true,some k) l hl).1 x).trans (le_max_left _ _)
  | none =>
    have he : r.scalarFluxCoeff 0 0 0 = metricCoefficient r i j none :=
      funext fun x => by
        rw [r.flux_coeff_zero hK]
        simp [kr, metricCoefficient, radialPrincipalWeight, sc, tt]
    exact he ▸ (hFlux r).2.1.mono (le_max_right _ _)

/-- The actual selected-ray configuration-gradient variation is a
smooth native rate plus its stationary shift strain. After ordered
differentiation through m, the smooth part differs from its four
frozen principal products by a uniform physical L² remainder. -/
theorem tensor_metric_gradient_commuted_price (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (a i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ X : SelectedScalarDirection A K C → Function3, ∀ r,
      (∀ x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (X r x + units.kappa⁻¹ * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x) 0) ∧
      (∀ n : ℕ, ContDiff ℝ n (X r)) ∧
      ∀ l : List Axis, l.length ≤ m →
        let R : Function3 := fun x => spatialDerivative (X r) l x -
          ∑ b : Option Axis, radialTensorMetricPrincipal A r.t r.w l a b x i j
        MemLp R 2 volume ∧ lpNorm R 2 volume ≤ B * weight m r := by
  obtain ⟨D, hD, d, hd⟩ := gen_tensor_metric_gradient_screen_input (A := A) hK hC hm a i j
  obtain ⟨M, hM, hCoeff⟩ := tensor_metric_coefficient_jets (A := A) hK hC hm i j
  let L : ℝ := 2 ^ m * (M * 2)
  let f (r : SelectedScalarDirection A K C) (b : Option Axis) :=
    metricCoefficient r i j b * partialD (metricInput r a i j b) (b.getD a)
  have hf (r : SelectedScalarDirection A K C) (b : Option Axis) (n : ℕ) :
      ContDiff ℝ n (f r b) :=
    ((hCoeff r b).smooth n).mul (partialD_smooth ((metric_input_price m r a i j b).smooth (n+1)) _)
  have hSum (r : SelectedScalarDirection A K C) (n : ℕ) :
      ContDiff ℝ n (∑ b, f r b) := by
    rw [show (∑ b, f r b) = (fun x => ∑ b, f r b x) from funext fun x => Finset.sum_apply x _ _]
    exact ContDiff.sum fun b _ => hf r b n
  let X (r : SelectedScalarDirection A K C) := d r + ∑ b, f r b
  refine ⟨D + (Fintype.card (Option Axis) : ℝ) * L, by positivity, X,
    fun r => ⟨?_, fun n => ((hd r).1.smooth n).add (hSum r n), ?_⟩⟩
  · intro x
    apply ((hd r).2 x).congr_deriv
    simp only [X, Pi.add_apply, Finset.sum_apply, Fintype.sum_option, f, metricCoefficient,
      metricInput, Option.getD_none, Option.getD_some, Pi.mul_apply]
    ring
  · intro l hl R
    let E (b : Option Axis) : Function3 := fun x =>
      spatialDerivative (f r b) l x - radialTensorMetricPrincipal A r.t r.w l a b x i j
    have hPrincipal (b : Option Axis) (x : Space3) :
        radialTensorMetricPrincipal A r.t r.w l a b x i j =
          metricCoefficient r i j b x *
            spatialDerivative (partialD (metricInput r a i j b) (b.getD a)) l x := by
      have he := radial_word_partialD ((metric_input_price m r a i j b).smooth) l (b.getD a)
      cases b <;> simp_all only [radialTensorMetricPrincipal, radialFreeTensorWord, Matrix.of_apply,
        tensorEntry, metricCoefficient, metricInput, Option.getD_none, Option.getD_some]
    have hE (b : Option Axis) : MemLp (E b) 2 volume ∧ lpNorm (E b) 2 volume ≤ L * weight m r := by
      have h := HighScalar.NoLoss.radial_principal_leibniz_remainder (hCoeff r b)
        (metric_input_price m r a i j b) hM (by positivity [weight_nonneg m r]) (b.getD a) l hl
      have hEq : E b = spatialDerivative (f r b) l - metricCoefficient r i j b *
          spatialDerivative (partialD (metricInput r a i j b) (b.getD a)) l := by
        funext x
        simp only [E, hPrincipal, Pi.sub_apply, Pi.mul_apply]
      rw [hEq]
      exact ⟨h.1, h.2.trans_eq (by dsimp only [L]; ring)⟩
    have hSplit : R = spatialDerivative (d r) l + fun x => ∑ b, E b x := by
      dsimp only [R, X]
      rw [radial_word_add (hd r).1.smooth (hSum r) l, radial_word_sum _ (fun b _ => hf r b)]
      funext x
      simp only [Pi.add_apply, Finset.sum_apply, E, Finset.sum_sub_distrib]
      ring
    obtain ⟨hdMem, hdNorm⟩ := (hd r).1.bound l hl
    obtain ⟨heMem, heNorm⟩ := finite_slot_price hE
    rw [hSplit]
    refine ⟨hdMem.add heMem, ?_⟩
    exact ((lpNorm_add_le hdMem (g := fun x => ∑ b, E b x) (by norm_num)).trans
      (add_le_add hdNorm heNorm)).trans_eq (by ring)

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
