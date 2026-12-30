import QG.Scalar.Measurements.Stations.Pulses.StationFieldAxes
import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixDerivative

/-! The returned exchange updates the installed field chart by the selected columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Boson MeasureTheory
open scoped Classical InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {K Y Z : Hilbert}
  {ι κ τ : Type} [Fintype ι] [Fintype κ]
  {Q : Split x.H K Y} {f : AxisIndex κ → Amp} {E : Submodule ℂ Z.E}
  {R : AxisIndex ι → Module.End ℂ Z.E} {V : Unitary Z Y}
  {P : Matrix (AxisIndex ι) (AxisIndex κ) ℝ}

private theorem stationFieldExchange_span {α β : Type} [Fintype α] [Fintype β]
    (f : α → Amp) (A : Matrix α β ℝ) (d : β → ℝ) :
    (∑ j, d j • (∑ i, A i j • f i)) = ∑ i, (A *ᵥ d) i • f i := by
  simp only [Matrix.mulVec_apply_eq_sum, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

private theorem stationFieldExchange_moment {α : Type} [Fintype α]
    (R : AxisIndex ι → Module.End ℂ Z.E) (e : AxisIndex ι → ℝ)
    (B : Matrix (AxisIndex ι) α ℝ) (d : α → ℝ) (v : Z.E) :
    stationMomentAxis R (e + B *ᵥ d) v =
      stationMomentAxis R e v + ∑ j, (d j : ℂ) • stationMomentAxis R (B.col j) v := by
  simp only [stationMomentAxis, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Pi.add_apply, Matrix.mulVec_apply_eq_sum, Matrix.col_apply, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- The orthogonal residual keeps its incoming derivative. The selected
derivatives give the correction in the ambient symplectic coordinates. -/
theorem StationFieldAxes.exchange (h : StationFieldAxes (x := x) Q f E R V P)
    (w : Field x) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    {I : Finset τ} (g : AxisIndex ↥I → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (A : Matrix (AxisIndex κ) (AxisIndex ↥I) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i)
    (U : Unitary Y Y) (B : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ)
    (hComm : ∀ r, Amplitude r → (∀ j, (pairAmp (g j) r).im = 0) → ∀ t : ℝ,
      Commute (Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • r)))) (unitaryOp U))
    (hB : StationFieldAxes (x := x) Q g E R (V.trans U) B) :
    StationFieldAxes (x := x) Q f E R (V.trans U) (P + (B - P*A)*symplecticAdjoint A) := by
  intro v hv i
  let X := symplecticAdjoint A
  let d := X.col i
  let e := (1 : Matrix (AxisIndex κ) (AxisIndex κ) ℝ).col i - A *ᵥ d
  let r := stationReturnedResidual g (f i)
  let lab := stationPrefixOrbitApparatus (x := x) Q
  let UV := V.trans U
  have hf' := stationAxis_valid hf
  obtain ⟨hr, hOrth⟩ := stationReturnedResidual_orthogonal g hg (hf' i)
  have hCoeff (j : AxisIndex ↥I) : stationReturnedCoeff g (f i) j = d j :=
    stationReturnedCoeff_matrix hf hg A hA i j
  have hRes : r = f i - ∑ j, d j • g j := by
    simp only [r, stationReturnedResidual, ← hCoeff, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hPortSum : (∑ j, d j • g j) =ᵐ[volume] ∑ j, d j • (∑ k, A k j • f k) := by
    filter_upwards [ae_all_iff.mpr hA] with k hk
    simp only [Finset.sum_apply, Pi.smul_apply, hk]
  have hUnit : (∑ k, (1 : Matrix (AxisIndex κ) (AxisIndex κ) ℝ).col i k • f k) = f i := by
    simp [Matrix.col_apply, Matrix.one_apply, ite_smul]
  have hrSynth : r =ᵐ[volume] ∑ k, e k • f k := by
    rw [hRes]
    calc
      _ =ᵐ[volume] f i - ∑ j, d j • (∑ k, A k j • f k) := by
        filter_upwards [hPortSum] with k hk
        exact congrArg (fun z => f i k - z) hk
      _ =ᵐ[volume] ∑ k, e k • f k := by
        rw [stationFieldExchange_span f A d]
        simp only [e, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hUnit]
        exact Filter.EventuallyEq.rfl
  have orbit (b : Amp) (t : ℝ) : stationPrefixOrbit lab b t =
      Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • b))) := stationPrefixOrbit_op lab b t
  have hrIn : HasDerivAt (fun t => stationPrefixOrbit lab r t (V v))
      (Complex.I • V (stationMomentAxis R (P *ᵥ e) v)) 0 :=
    (h.synthesis w S hS hf' hr e hrSynth v hv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => DFunLike.congr_fun (orbit r t) (V v))
  have hrComm (t : ℝ) : Commute (stationPrefixOrbit lab r t) (unitaryOp U) := by
    rw [orbit]
    exact hComm r hr hOrth t
  have hrOut : HasDerivAt (fun t => stationPrefixOrbit lab r t (UV v))
      (Complex.I • UV (stationMomentAxis R (P *ᵥ e) v)) 0 :=
    stationPrefix_derivative_commute (lab := lab) U hrComm hrIn
  let q (j : AxisIndex ↥I) := UV (stationMomentAxis R (B.col j) v)
  have hAxis (j : AxisIndex ↥I) :
      HasDerivAt (fun t => stationPrefixOrbit lab (g j) t (UV v)) (Complex.I • q j) 0 :=
    (hB v hv j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => DFunLike.congr_fun (orbit (g j) t) (UV v))
  have hDeriv := stationPrefix_derivative_combine (lab := lab) (v := UV v)
    w S hS g hg (hf' i) q hrOut hAxis
  have hCol : (P + (B - P*A)*X).col i = P *ᵥ e + B *ᵥ d := by
    simp only [e, d, Matrix.mulVec_sub, ← Matrix.col_mul_eq_mulVec_col,
      Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    show (P.col i + ((B * X).col i - (P * (A * X)).col i)) =
      (P.col i - (P * (A * X)).col i + (B * X).col i)
    abel
  have hVector :
      UV (stationMomentAxis R (P *ᵥ e) v) + ∑ j, stationReturnedCoeff g (f i) j • q j =
        UV (stationMomentAxis R ((P + (B - P*A)*X).col i) v) := by
    rw [hCol, stationFieldExchange_moment, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hCoeff]
    simpa only [q, Complex.coe_smul] using
      (map_smul UV (d j : ℂ) (stationMomentAxis R (B.col j) v)).symm
  change HasDerivAt (fun t => Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • f i))) (UV v))
    (Complex.I • UV (stationMomentAxis R ((P + (B - P*A)*X).col i) v)) 0
  have hOut : HasDerivAt
      (fun t => Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • f i))) (UV v))
      (Complex.I • (UV (stationMomentAxis R (P *ᵥ e) v) +
        ∑ j, stationReturnedCoeff g (f i) j • q j)) 0 :=
    hDeriv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => DFunLike.congr_fun (orbit (f i) t).symm (UV v))
  rwa [hVector] at hOut

end QG.Scalar.Measurements.Stations
