import QG.Scalar.Measurements.Stations.Pulses.StationFieldAxes
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCore
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The initial ordinary field axes on product number stock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Boson QG.Scalar.Fields
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The coefficient matrix includes the indicated modes and keeps their quadrature sign. -/
def stationStockAxes {ι κ : Type} (e : κ → ι) :
    Matrix (AxisIndex ι) (AxisIndex κ) ℝ :=
  Matrix.of fun i j => if i = (e j.1,j.2) then 1 else 0

theorem stationStockAxes_norm {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) : ‖stationStockAxes e‖ ≤ 1 := by
  let M := stationStockAxes e
  let E (j : AxisIndex κ) : AxisIndex ι := (e j.1,j.2)
  have hE : Function.Injective E := by
    intro j k hjk
    exact Prod.ext (he (congrArg (fun p : AxisIndex ι => p.1) hjk))
      (congrArg (fun p : AxisIndex ι => p.2) hjk)
  have hGram : Mᵀ * M = 1 := by
    ext j k
    rw [Matrix.mul_apply]
    change (∑ i : AxisIndex ι, (if i = E j then (1:ℝ) else 0) *
      (if i = E k then 1 else 0)) = _
    simp [Matrix.one_apply, hE.eq_iff, (eq_comm : k = j ↔ j = k)]
  have hSquare : ‖M‖ ^ 2 = ‖(1 : Matrix (AxisIndex κ) (AxisIndex κ) ℝ)‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, hGram]
  change ‖M‖ ≤ 1
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [hSquare, one_pow, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem stationFieldStock_axis {ι κ : Type} [Fintype ι] {Y : Hilbert}
    (R : AxisIndex ι → Module.End ℂ Y.E) (e : κ → ι) (j : AxisIndex κ) (v : Y.E) :
    stationMomentAxis R ((stationStockAxes e).col j) v = R (e j.1,j.2) v := by
  simp [stationMomentAxis, stationStockAxes,
    Matrix.col_apply, apply_ite, ite_smul]

/-- The field ladder lifts to the product stock since changing its occupation
leaves the spectator vector fixed. The graph then extends to the algebraic core. -/
theorem stationFieldStock {c : Constants} {x : Realized c} (w : Field x)
    {ι κ : Type} [Fintype ι] [Fintype κ] {K I Y : Hilbert}
    (Q : Split x.H K Y) (J : Columns x.H (κ → ℕ)) (z : J.rem.E)
    (f : AxisIndex κ → Amp) (hf : ∀ i, Amplitude (f i))
    (S : AxisIndex κ → Module.End ℂ x.H.E) (hS : StationMomentLadder (fun n => J.V n) S)
    (hG : ∀ i v, v ∈ stationMomentCore (fun n => J.V n) →
      Graph (w.freeΦ (Real.sqrt 2 • f i)).operator v (S i v))
    (T : (ι → ℕ) → I.E → Y.E) (R : AxisIndex ι → Module.End ℂ Y.E)
    (hR : StationMomentLadder T R) (e : κ → ι) (he : Function.Injective e)
    (b : (ι → ℕ) → I.E → K.E) (hb : ∀ n j k, b (changeNumber n (e j) k) = b n)
    (hT : ∀ n a, T n a = Q.pair (J.V (n ∘ e) z) (b n a)) :
    StationFieldAxes (x := x) Q f (stationMomentCore T) R
      (LinearIsometryEquiv.refl ℂ _) (stationStockAxes e) := by
  intro v hv
  rintro ⟨j,s⟩
  let G := w.freeΦ (Real.sqrt 2 • f (j,s))
  obtain ⟨A, hWave, hPair⟩ := stationSpectrumOnLeft Q G
  have hUpdate (n : ι → ℕ) (k : ℕ) :
      changeNumber n (e j) k ∘ e = changeNumber (n ∘ e) j k := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [changeNumber]
    · have heij : e i ≠ e j := fun h => hi (he h)
      simp [changeNumber, hi, heij]
  have hStep (n : ι → ℕ) (a : I.E) :
      Q.pair (S (j,s) (J.V (n ∘ e) z)) (b n a) = R (e j,s) (T n a) := by
    change pairWith Q (b n a) (S (j,s) (J.V (n ∘ e) z)) = _
    rw [hS j s (n ∘ e) z, hR (e j) s n a]
    simp only [map_add, map_smul, hT, hb, hUpdate, Function.comp_apply]
    rfl
  have hCol (n : ι → ℕ) (a : I.E) : Graph A.operator (T n a) (R (e j,s) (T n a)) := by
    have hn : J.V (n ∘ e) z ∈ stationMomentCore (fun m => J.V m) :=
      Submodule.subset_span ⟨(n ∘ e,z), rfl⟩
    rw [← hStep n a, hT n a]
    exact hPair _ _ _ (hG (j,s) _ hn)
  let L := (LinearMap.id : Y.E →ₗ[ℂ] Y.E).prod (R (e j,s))
  have hGraph : Graph A.operator v (R (e j,s) v) := by
    apply graphMem.mpr
    change v ∈ A.operator.graph.comap L
    refine (Submodule.span_le.mpr ?_) hv
    rintro _ ⟨⟨n,a⟩,rfl⟩
    exact graphMem.mp (hCol n a)
  have hWeyl (t : ℝ) :
      unitaryOp (x.F.D ((Real.sqrt 2*t) • f (j,s))) = G.bounded (wave t) := by
    rw [mul_comm (Real.sqrt 2) t, mul_smul]
    exact ContinuousLinearMap.ext ((w.ordinary _ (line_valid (hf (j,s)) (Real.sqrt 2))).1 t)
  change HasDerivAt (fun t => Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • f (j,s)))) v)
    (Complex.I • stationMomentAxis R ((stationStockAxes e).col (j,s)) v) 0
  rw [stationFieldStock_axis]
  refine (((stationWave_stone A).2 _ _).mpr hGraph).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  change Q.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • f (j,s)))) v = A.bounded (wave t) v
  rw [hWave, hWeyl]

end QG.Scalar.Measurements.Stations
