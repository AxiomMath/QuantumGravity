import QG.Scalar.Measurements.Stations.Pulses.StationMomentAxis
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Pulses.StationPulseLift

/-! First-order pullbacks of ordinary field axes on a common moment chart. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Boson QG.Scalar.Fields MeasureTheory
open scoped Classical InnerProductSpace Matrix
open private stationScaledOrbit stationLift_scaled_derivative stationLift_finset_derivative
  from QG.Scalar.Measurements.Stations.Readout.StationQuadrature

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {K Y Z : Hilbert}
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The ordinary orbit derivatives on the installed split, written in moment coordinates. -/
def StationFieldAxes (Q : Split x.H K Y) (f : AxisIndex κ → Amp)
    (E : Submodule ℂ Z.E) (R : AxisIndex ι → Module.End ℂ Z.E)
    (V : Unitary Z Y) (P : Matrix (AxisIndex ι) (AxisIndex κ) ℝ) : Prop :=
  ∀ v ∈ E, ∀ j, HasDerivAt (fun t =>
    Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • f j))) (V v))
    (Complex.I • V (stationMomentAxis R (P.col j) v)) 0

variable {Q : Split x.H K Y} {f : AxisIndex κ → Amp} {E : Submodule ℂ Z.E}
  {R : AxisIndex ι → Module.End ℂ Z.E} {V : Unitary Z Y}
  {P : Matrix (AxisIndex ι) (AxisIndex κ) ℝ}

/-- Real synthesis composes the coefficient vector with the chart matrix. -/
theorem StationFieldAxes.synthesis (h : StationFieldAxes (x := x) Q f E R V P)
    (w : Field x) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (hf : ∀ i, Amplitude (f i)) {g : Amp} (hg : Amplitude g)
    (a : AxisIndex κ → ℝ) (ha : g =ᵐ[volume] ∑ i, a i • f i) (v : Z.E) (hv : v ∈ E) :
    HasDerivAt (fun t => Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • g))) (V v))
      (Complex.I • V (stationMomentAxis R (P *ᵥ a) v)) 0 := by
  let lab := stationPrefixOrbitApparatus (x := x) Q
  let q (i : AxisIndex κ) := V (stationMomentAxis R (P.col i) v)
  have hOrbit (b : Amp) (t : ℝ) : stationScaledOrbit lab b t (V v) =
      Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • b))) (V v) :=
    DFunLike.congr_fun (stationPrefixOrbit_op lab b t) (V v)
  have hAxis (i : AxisIndex κ) :
      HasDerivAt (fun t => stationScaledOrbit lab (f i) t (V v)) (Complex.I • q i) 0 :=
    (h v hv i).congr_of_eventuallyEq (Filter.Eventually.of_forall (hOrbit (f i)))
  obtain ⟨hAmp, hDeriv⟩ := stationLift_finset_derivative w S hS lab Finset.univ
    (fun i => a i • f i) (fun i => a i • q i) (V v)
    (fun i _ => line_valid (hf i) (a i))
    (fun i _ => stationLift_scaled_derivative lab (hAxis i) (a i))
  have hCoord :
      (∑ i, a i • q i) = V (stationMomentAxis R (P *ᵥ a) v) := by
    calc
      _ = V (∑ i, (a i : ℂ) • stationMomentAxis R (P.col i) v) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simpa only [q, Complex.coe_smul] using
          (map_smul V (a i : ℂ) (stationMomentAxis R (P.col i) v)).symm
      _ = _ := by
        congr 1
        simp only [stationMomentAxis, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_apply_eq_sum,
          Matrix.col_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.smul_sum, Finset.sum_smul,
          smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hSynth : HasDerivAt (fun t =>
      Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • ∑ i, a i • f i))) (V v))
      (Complex.I • ∑ i, a i • q i) 0 :=
    hDeriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hOrbit _ t).symm)
  rw [hCoord] at hSynth
  refine hSynth.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have hW : x.F.D ((Real.sqrt 2*t) • g) = x.F.D ((Real.sqrt 2*t) • ∑ i, a i • f i) := by
    rw [hS]
    apply S.displacement_congr (line_valid hg _) (line_valid hAmp _)
    filter_upwards [ha] with k hk
    exact congrArg (fun z => (Real.sqrt 2*t) • z) hk
  exact congrArg (fun U => Q.left.pull (unitaryOp U) (V v)) hW

omit [Fintype κ] in
/-- Test the pulled derivative against any product vector on the ordinary graph. -/
theorem StationFieldAxes.weak (h : StationFieldAxes (x := x) Q f E R V P)
    (w : Field x) (hf : ∀ i, Amplitude (f i)) (D : Submodule ℂ x.H.E)
    (S : AxisIndex κ → Module.End ℂ x.H.E)
    (hs : ∀ i z, z ∈ D → Graph (w.freeΦ (Real.sqrt 2 • f i)).operator z (S i z)) :
    ∀ i v, v ∈ E → ∀ z ∈ D, ∀ u, ⟪Q.pair (S i z) u,V v⟫_ℂ =
      ⟪Q.pair z u,V (stationMomentAxis R (P.col i) v)⟫_ℂ := by
  intro i v hv z hz u
  let G := w.freeΦ (Real.sqrt 2 • f i)
  obtain ⟨A, hWave, hPair⟩ := stationSpectrumOnLeft Q G
  have hWeyl (t : ℝ) :
      unitaryOp (x.F.D ((Real.sqrt 2*t) • f i)) = G.bounded (wave t) := by
    rw [mul_comm (Real.sqrt 2) t, mul_smul]
    exact ContinuousLinearMap.ext ((w.ordinary _ (line_valid (hf i) (Real.sqrt 2))).1 t)
  have hGraph : Graph A.operator (V v) (V (stationMomentAxis R (P.col i) v)) := by
    apply ((stationWave_stone A).2 _ _).mp
    refine (h v hv i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change A.bounded (wave t) (V v) =
      Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • f i))) (V v)
    rw [hWave, hWeyl]
  exact symmetricPair (realSymmetric A (f := id) measurable_id) (hPair z u _ (hs i z hz)) hGraph

end QG.Scalar.Measurements.Stations
