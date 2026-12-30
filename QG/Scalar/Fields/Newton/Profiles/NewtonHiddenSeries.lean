import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenProjected
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenEnergy
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenAction
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalMiddle

/-! Pass the spectator identity through the norm sum with the actual
input-only count projection. The left test can have any count. -/

open Filter Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (outerHiddenBand_measurable)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (ActsOnHidden)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

private theorem matrix_sum {H : Hilbert} {P Q T : Op H} {U : ℕ → Op H}
    {keep : ℕ → Prop} [DecidablePred keep]
    (h : HasSum (fun i => if keep i then U i * P else 0) (Q * T * Q))
    (hQ : Q.adjoint = Q) (x y : H.E) (hx : Q x = x) (hy : Q y = y) (hp : P y = y) :
    HasSum (fun i => if keep i then ⟪x,U i y⟫_ℂ else 0) ⟪x,T y⟫_ℂ := by
  have hs := (innerSL ℂ x).hasSum ((ContinuousLinearMap.apply ℂ H.E y).hasSum h)
  change HasSum (fun i => ⟪x,(if keep i then U i * P else 0) y⟫_ℂ)
    ⟪x,Q (T (Q y))⟫_ℂ at hs
  rw [hy, ← ContinuousLinearMap.adjoint_inner_left Q, hQ, hx] at hs
  refine hs.congr_fun fun i => ?_
  by_cases hi : keep i
  · rw [ite_eq_left hi, ite_eq_left hi, mul_apply_eq_comp, hp]
  · rw [ite_eq_right hi, ite_eq_right hi, zero_apply, inner_zero_right]

private theorem row_core {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {K : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {V : Set Space3} {hV : MeasurableSet V}
    (hK : NewtonColourAt w U (fun _ => 1) keep K)
    (hShell : ∀ i, keep i → ∀ D ≥ (0 : ℝ), NewtonHiddenPair c hV D
      (w.datedShell completedSectors (U D) i)) (n : ℕ) :
    NewtonHiddenCore c hV n (K n) := by
  intro D hD
  dsimp only
  intro u v y z hu hv hy hz k l hk hl hpz hpyz hvD hzD huvD hyzD
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let S := w.datedShell completedSectors (U D)
  have hSum : HasSum (fun i => if keep i then S i * P else 0) (Q * K n * Q) :=
    hK.identity_sum hD n
  have hQ : Q.adjoint = Q := (base c).F.energy.symm _ measurableSet_Iic
  have h₁ := matrix_sum hSum hQ (join hV hu hv) (join hV hy hz) huvD hyzD hpyz
  have h₂ := matrix_sum hSum hQ v z hvD hzD hpz
  apply h₁.unique
  refine (h₂.mul_left ⟪u,y⟫_ℂ).congr_fun fun i => ?_
  by_cases hi : keep i
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact hShell i hi D hD hu hv hy hz hk hl hvD hzD huvD hyzD
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]

/-- The physical common row acts as the identity on the visible spectator,
including for joined inputs with a partly occupied active band. -/
theorem newton_hidden_series (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N : ℕ} {C : WickVertexCubeFamily N}
      {R : WickShellRamp} {ρ : ℝ → ℝ} {w : SplittingWindows N c} {U},
    NewtonColourWindows C R ρ w U → ∀ (b : Bool) {K : ℕ → ℕ → Op completedHilbert},
    (∀ j, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b j) (fun n => K n j)) →
    ∀ j ≥ visible, ∀ n, ActsOnHidden c (outerHiddenBand_measurable c j) n (K n j) := by
  obtain ⟨floor,hFloor⟩ := eventually_atTop.mp (newton_hidden_projected c)
  filter_upwards [eventually_ge_atTop floor] with visible hv
  intro N C R ρ w U hU b K hK j hj n
  have h := row_core (hK j) (hFloor j (hv.trans hj) hU b) n
  exact NewtonHiddenExact.acts (NewtonHiddenCore.exact_count h)

end QG.Scalar.Fields
