import QG.Scalar.Geometry.MassVariation.MassRayUniformPrimalHessians
import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

/-! Uniform primal values on the selected covariance rays determine the
Hessian of the same registered calibration branch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite QG.Approximation Boson Witness
open Canonical Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The four primal potentials of the selected normalized ray converge
uniformly in physical space as the signed parameter tends to zero. -/
def SelectedCovariancePrimalUniform (y : Amp) (a : Aux) (solve : Amp → Aux) (v : Amp) : Prop :=
  let b (s : ℝ) := solve (packet y (normalizedCovariance v) s)
  ∀ k : Option Axis, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
    ‖auxiliarySlot (b s) (false,k) x - auxiliarySlot a (false,k) x‖ < ε

/-- Contract the physical density Hessian using the original signed
Gaussian weights and the original, unnormalized directions. -/
def selectedCovarianceDensityHessian {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) (y : Amp) (solve : Amp → Aux) : ℝ :=
  D.contract fun v => ∫ x, deriv (deriv (massRayDensity y solve v · x)) 0

/-- The square of each direction's parameter scale restores the original
Hessian when evaluated in normalized coordinates. -/
theorem selectedCovarianceDensityHessian_eq_normalized {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) (y : Amp) (solve : Amp → Aux) :
    selectedCovarianceDensityHessian D y solve =
      ∑ j, D.weight j * (covarianceScale (D.dir j) ^ 2 *
        ∫ x, deriv (deriv (massRayDensity y solve (normalizedCovariance (D.dir j)) · x)) 0) := by
  unfold selectedCovarianceDensityHessian Difference.contract
  refine Finset.sum_congr rfl fun j _ => congrArg (D.weight j * ·) ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  let f (s : ℝ) := massRayDensity y solve (normalizedCovariance (D.dir j)) s x
  let c := covarianceScale (D.dir j)
  have he : (massRayDensity y solve (D.dir j) · x) = fun s => f (c * s) := by
    funext s
    simp only [f, c, massRayDensity, packet_normalizedCovariance]
  change deriv (deriv (massRayDensity y solve (D.dir j) · x)) 0 = c ^ 2 * deriv (deriv f) 0
  rw [he, show deriv (fun s => f (c * s)) = fun s => c * deriv f (c * s)
    from funext (deriv_comp_mul_left c f)]
  rw [deriv_const_mul_field, deriv_comp_mul_left, mul_zero, pow_two, mul_assoc]
  simp only [smul_eq_mul, c, f]

private theorem covariance_toEnergy_zero : toEnergy units (0 : Amp) = 0 := by
  funext x
  exact smul_zero _

private theorem selectedCovariancePrimalUniform_zero {y : Amp} {a : Aux} {solve : Amp → Aux}
    (h : solve y = a) : SelectedCovariancePrimalUniform y a solve 0 := by
  intro k ε hε
  refine .of_forall fun s x => ?_
  simpa only [normalizedCovariance, smul_zero, packet, covariance_toEnergy_zero,
    add_zero, h, sub_self, norm_zero] using hε

section Continuation

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected solve and the calibration branch have the same Hessian
on every weighted direction. The four uniform primal limits suffice
on the original nonzero-weight entries. -/
theorem continuation_calibration_covarianceHessian_of_primalUniform
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (M : ∀ (a : ℝ) (_ : ℕ), Branch (A.y a) (A.a a))
    (hPrimal : ∀ a ∈ K, ∀ n, ∀ j : Fin (D a n).size, (D a n).weight j ≠ 0 →
      SelectedCovariancePrimalUniform (A.y a) (A.a a) (A.solve a) ((D a n).dir j))
    (hAgree : ∀ a ∈ K, ∀ n, ∀ j : Fin (D a n).size, (D a n).weight j ≠ 0 →
      (M a n).lift ∘ packet (A.y a) ((D a n).dir j) =ᶠ[𝓝 0]
        A.solve a ∘ packet (A.y a) ((D a n).dir j)) :
    ∃ d > (0 : ℝ), ∃ C : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d C (A.solve a) ∧
      ∀ n,
        (∀ j : Fin (D a n).size, (D a n).weight j ≠ 0 →
          let v := (D a n).dir j
          ContDiffAt ℝ 2 (fun t => Energy.action units (packet (A.y a) v t) 0
            (A.solve a (packet (A.y a) v t))) 0 ∧
          (M a n).hessian v = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0) ∧
        (D a n).contract (M a n).hessian = selectedCovarianceDensityHessian (D a n) (A.y a) (A.solve a) := by
  obtain ⟨I, _, _, hKI, _, _, _, _, _, _, _, _, ⟨C, hChart⟩, _⟩ := A.moves K hK
  let D₀ (a : ℝ) (n : ℕ) : Difference p n (A.tangent a p.date) :=
    { D a n with
      dir := fun j => if (D a n).weight j = 0 then 0 else (D a n).dir j
      regular := fun j => by
        split_ifs
        · exact ⟨zero_amplitude, fun k => by simpa only [covariance_toEnergy_zero] using (x_zero k)⟩
        · exact (D a n).regular j
      square := fun f hf => by
        rw [(D a n).square f hf]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (D a n).weight j = 0
        · simp only [hj, ite_true, zero_mul]
        · simp only [hj, ite_false] }
  have hPrimal₀ (a : ℝ) (ha : a ∈ K) (n : ℕ) (j : Fin (D₀ a n).size) :
      SelectedCovariancePrimalUniform (A.y a) (A.a a) (A.solve a) ((D₀ a n).dir j) := by
    change SelectedCovariancePrimalUniform (A.y a) (A.a a) (A.solve a)
      (if (D a n).weight j = 0 then 0 else (D a n).dir j)
    split_ifs with hj
    · exact selectedCovariancePrimalUniform_zero (hChart a (hKI ha)).1
    · exact hPrimal a ha n j hj
  obtain ⟨d, hd, C, hD⟩ := continuation_finite_covariance_hessians_of_primal_uniform A hK D₀ hPrimal₀
  refine ⟨d, hd, C, fun a ha => ⟨(hD a ha).1, fun n => ?_⟩⟩
  have hEach (j : Fin (D a n).size) (hj : (D a n).weight j ≠ 0) :
      let v := (D a n).dir j
      ContDiffAt ℝ 2 (fun t => Energy.action units (packet (A.y a) v t) 0
        (A.solve a (packet (A.y a) v t))) 0 ∧
      (M a n).hessian v = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
    let v := (D a n).dir j
    let F (t : ℝ) := Energy.action units (packet (A.y a) v t) 0 (A.solve a (packet (A.y a) v t))
    have hv : (D₀ a n).dir j = v := ite_eq_right hj
    have hH := (hD a ha).2 n j
    dsimp only at hH
    rw [hv] at hH
    have hSame : (M a n).energy ∘ packet (A.y a) v =ᶠ[𝓝 (0 : ℝ)] F := by
      filter_upwards [hAgree a ha n j hj] with t ht
      exact congrArg (Energy.action units (packet (A.y a) v t) 0) ht
    exact ⟨hH.1, (hSame.iteratedDeriv_eq 2).trans hH.2⟩
  refine ⟨hEach, ?_⟩
  unfold selectedCovarianceDensityHessian Difference.contract
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (D a n).weight j = 0
  · simp only [hj, zero_mul]
  · exact congrArg ((D a n).weight j * ·) (hEach j hj).2

end Continuation

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior} {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

/-- At both selected references the original signed Hessian gives the
covariance subtraction on the prepared receiver. The normalized rays
have a common signed interval of stationarity on the compact dates. -/
theorem RegisteredPair.pairedGaussian_covarianceCoefficient_of_primalUniform
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i))
    (hPrimal : ∀ i a, a ∈ K i → ∀ n, ∀ j : Fin (D i a n).size, (D i a n).weight j ≠ 0 →
      let A := (B.pair.ref i).evolution
      SelectedCovariancePrimalUniform (A.y a) (A.a a) (A.solve a) ((D i a n).dir j))
    (hAgree : ∀ i a, a ∈ K i → ∀ n, ∀ j : Fin (D i a n).size, (D i a n).weight j ≠ 0 →
      let A := (B.pair.ref i).evolution
      (M i a n).lift ∘ packet (A.y a) ((D i a n).dir j) =ᶠ[𝓝 0]
        A.solve a ∘ packet (A.y a) ((D i a n).dir j)) :
    let U := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
    let shift := RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth
    ∃ d > (0 : ℝ), ∃ C : Bool → ℕ → ℝ, ∃ I : Set ℝ,
      IsOpen I ∧ I.OrdConnected ∧ (∀ i, K i ⊆ I) ∧ ∀ i,
      let A := (B.pair.ref i).evolution
      (∀ a ∈ I, Canonical.BH.onBranch (A.y a) (A.a a) 6 d (C i) (A.solve a)) ∧
      ∀ a ∈ K i, ∀ n,
        let T := U i a n
        let H := selectedCovarianceDensityHessian (D i a n) (A.y a) (A.solve a)
        let coefficient := -H / (2 * Energy.action units (A.y a) 0 (A.a a))
        (∀ j : Fin (D i a n).size, ∀ t ∈ Metric.ball (0 : ℝ) d,
          let w := normalizedCovariance ((D i a n).dir j)
          let y := packet (A.y a) w t
          let b := A.solve a y
          Energy.Stationary units y 0 b ∧ Integrable (massRayDensity (A.y a) (A.solve a) w t) ∧
            Energy.action units y 0 b = ∫ x, massRayDensity (A.y a) (A.solve a) w t x) ∧
        T.diff.contract T.mass.hessian = H ∧ multiplier T.diff T.mass = coefficient ∧
        ∀ R > (0 : ℝ),
          let s₀ := shift i a n R
          let f := R • dilate (length c R) (toAmp units (A.y a))
          calibrationCovarianceRemainder T (lateShear c) completedSectors whiteBasis R s₀ =
            R * (staticCalibrationMean (lateShear c) completedSectors whiteBasis
                  (calibrationUnloaded T R s₀) f (dilate (length c R) s₀) -
                staticCalibrationGround (x := finalCut F p o) (lateShear c)
                  completedSectors whiteBasis f) - c.mass * (H / 2) := by
  intro U shift
  let A (i : Bool) := (B.pair.ref i).evolution
  let K₀ := K false ∪ K true
  have hK₀ : IsCompact K₀ := (hK false).union (hK true)
  have hKK (i : Bool) : K i ⊆ K₀ := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have hChart (i : Bool) : ∃ I : Set ℝ, IsOpen I ∧ I.OrdConnected ∧ K₀ ⊆ I ∧
      ∃ d > (0 : ℝ), ∃ C : ℕ → ℝ, ∀ a ∈ I,
        Canonical.BH.onBranch ((A i).y a) ((A i).a a) 6 d C ((A i).solve a) := by
    obtain ⟨I, hOpen, hOrd, hKI, _, _, _, d, hd, _, _, _, ⟨C, hC⟩, _⟩ := (A i).moves K₀ hK₀
    exact ⟨I, hOpen, hOrd, hKI, d, hd, C, hC⟩
  choose I hOpen hOrd hKI d hd C hC using hChart
  let I₀ := I false ∩ I true
  have hII (i : Bool) : I₀ ⊆ I i := by
    cases i
    · exact inter_subset_left
    · exact inter_subset_right
  have hKI₀ (i : Bool) : K i ⊆ I₀ := fun a ha =>
    ⟨hKI false (hKK i ha), hKI true (hKK i ha)⟩
  let r := min (d false) (d true)
  have hr (i : Bool) : r ≤ d i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨r, lt_min (hd false) (hd true), C, I₀, (hOpen false).inter (hOpen true),
    (hOrd false).inter (hOrd true), hKI₀, fun i => ?_⟩
  have hStationary (a : ℝ) (ha : a ∈ I₀) :
      Canonical.BH.onBranch ((A i).y a) ((A i).a a) 6 r (C i) ((A i).solve a) := by
    have hB := hC i a (hII i ha)
    exact ⟨hB.1, fun u hu hnear => hB.2 u hu (hnear.trans_le (hr i))⟩
  refine ⟨hStationary, ?_⟩
  obtain ⟨_, _, _, hD⟩ := continuation_calibration_covarianceHessian_of_primalUniform
    (A i) (hK i) (D i) (M i) (hPrimal i) (hAgree i)
  intro a ha n T H coefficient
  have hSpec := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M v hScale hSmooth i a n
  have hContract : T.diff.contract T.mass.hessian = H := by
    rw [hSpec.1, hSpec.2.1]
    exact ((hD a ha).2 n).2
  have hMultiplier : multiplier T.diff T.mass = coefficient := by
    simp only [Canonical.BH.Calibration.multiplier, hContract, Branch.energy, T.mass.base, coefficient]
  refine ⟨?_, hContract, hMultiplier, fun R _ => ?_⟩
  · intro j t ht w y b
    have hw := normalizedCovariance_smooth ((D i a n).regular j).2
    have hn := normalizedCovariance_xNorm ((D i a n).regular j).2
    have hy : SmoothEnergy y := fun l => x_add (((A i).lift a).2.1 l) (x_smul t (hw l))
    have hnear : xNorm 6 (y - (A i).y a) < r := by
      rw [show y - (A i).y a = t • toEnergy units w by dsimp only [y, packet]; abel, xNorm_smul _ (hw 6)]
      exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans_lt (by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, mul_one] using ht)
    have hb := ((hStationary a (hKI₀ i ha)).2 y hy hnear).1
    exact ⟨hb, massDensity_integral hb⟩
  · intro s₀ f
    have hf : calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a) = f := rfl
    simp only [calibrationCovarianceRemainder, hContract, hf]

end Registered

end QG.Scalar.Integration
