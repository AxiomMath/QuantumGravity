import QG.Scalar.Integration.LocalTests.RegisteredColourMatrix
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRows

/-! Exact finite colour readback and symmetry on the tested interval. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open private projected_energy from QG.Scalar.Integration.LocalTests.RegisteredColourMatrix

set_option autoImplicit false

/-- On a bounded-energy input both literal series give the corresponding
finite sums at that energy ceiling. -/
theorem newton_colour_series_eq (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert)
    {D : ℝ} (n : ℕ) {v : completedHilbert.E} (hv : boundedEnergy (base c) D v) :
    QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n v =
      visibleSum c visible stage K (commonIndices c visible D) n v +
        ∑ j ∈ subtractedIndices c first D, polarized c s j (interior c visible stage near T j) v := by
  have hUnitOp : ((base c).F.energy.P univ : Op completedHilbert) = 1 := (base c).F.energy.unit
  have hUnit : (base c).F.energy.P univ v = v :=
    (congrArg (fun A : Op completedHilbert => A v) hUnitOp).trans rfl
  have hCommon := (common_hasSum visible stage K n MeasurableSet.univ hv).tsum_eq
  have hSub := (subtracted_hasSum s visible first stage near (middle c visible stage) T
    MeasurableSet.univ hv).tsum_eq
  rw [hUnit] at hCommon hSub
  rw [QG.Scalar.Laboratory.newtonColourSeries, hCommon, hSub]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [visibleSum, sum_apply, mul_apply_eq_comp, commonTerm]
  · apply Finset.sum_congr rfl
    intro j _
    rw [polarized_apply]
    rfl

/-- The symmetry on the actual energy band is needed also for distinct
vectors, since the inverse weight places a second weight on one input. -/
theorem newton_colour_symmetric {c : Constants} (s : Schedule) {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C : ℝ} (hK : Hidden c visible K C) (hNear : Position c first near)
    (hT : Difference c visible first stage T C) (d : ℝ) (n : ℕ) :
    let A := Icc (d / 4) (4 * d)
    let P : Op completedHilbert := (base c).F.energy.P A
    let Y := QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n
    ∀ u v : completedHilbert.E, finiteCount (base c) n u → finiteCount (base c) n v →
      P u = u → P v = v → ⟪Y u, v⟫_ℂ = ⟪u, Y v⟫_ℂ := by
  intro A P Y u v hu hv hPu hPv
  let M := matrix c s visible first stage K near T A (4 * d) n
  have hA : MeasurableSet A := measurableSet_Icc
  have hMat (w : completedHilbert.E) (hw : P w = w) : M w = P (Y w) := by
    have hBE : boundedEnergy (base c) (4 * d) w := by
      have h : boundedEnergy (base c) (4 * d) (P w) :=
        projected_energy c hA (fun _ hx => hx.2) w
      rwa [hw] at h
    change P (visibleSum c visible stage K (commonIndices c visible (4 * d)) n (P w) +
      (∑ j ∈ subtractedIndices c first (4 * d), polarized c s j (interior c visible stage near T j))
        (P w)) = P (Y w)
    rw [hw, sum_apply]
    exact congrArg P (newton_colour_series_eq c s visible first stage K near T n hBE).symm
  have hSym : ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ :=
    matrix_symmetric s hA hK hNear hT (4 * d) n n hu hv
  have hSelf : IsSelfAdjoint P := (base c).F.energy.symm A hA
  have h (x y : completedHilbert.E) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSelf x y
  rw [hMat u hPu, hMat v hPv, h (Y u) v, ← h u (Y v), hPu, hPv] at hSym
  exact hSym

end QG.Scalar.Fields
