import QG.Scalar.BlackHoles.Records.Histories.Mesh
import QG.Scalar.BlackHoles.Records.Histories.Drift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The discrete thermal clock, its inverse and the actual slot schedule. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable (d : Driven.Mesh) (F : Barrier) (m : ℝ)

/-- The extension below the stopping mass allows ordinary derivatives at both
ends of the schedule. On the physical interval the integrand is 1/drift. -/
def massClock (x : ℝ) :=
  (∫ y in x..m, (drift d F (max d.θ y))⁻¹) + 120

theorem massClock_start : massClock d F m m = 120 := by simp [massClock]

private theorem theta_pos : 0 < d.θ := d.positive.2.2.2.1.1

theorem massClock_deriv (x : ℝ) :
    HasStrictDerivAt (massClock d F m) (-(drift d F (max d.θ x))⁻¹) x := by
  have hp (y : ℝ) : 0 < max d.θ y := (theta_pos d).trans_le (le_max_left _ _)
  have hc : Continuous (fun y => (drift d F (max d.θ y))⁻¹) :=
    ((drift_continuousOn d F).comp_continuous (by fun_prop) hp).inv₀
      (fun y => (drift_pos d F (hp y)).ne')
  exact (intervalIntegral.integral_hasStrictDerivAt_left (hc.intervalIntegrable x m)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const 120

theorem massClock_decreasing : StrictAnti (massClock d F m) := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(massClock_deriv d F m x).hasDerivAt.deriv]
  exact neg_neg_of_pos (inv_pos.mpr (drift_pos d F ((theta_pos d).trans_le (le_max_left _ _))))

def thermalFlow : ℝ → ℝ := Function.invFun (massClock d F m)

theorem flow_clock (x : ℝ) : thermalFlow d F m (massClock d F m x) = x :=
  Function.leftInverse_invFun (massClock_decreasing d F m).injective x

theorem thermalFlow_deriv {x : ℝ} (hx : d.θ ≤ x) :
    HasDerivAt (thermalFlow d F m) (-drift d F x) (massClock d F m x) := by
  have hd := massClock_deriv d F m x
  rw [max_eq_right hx] at hd
  have hne : -(drift d F x)⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (drift_pos d F ((theta_pos d).trans_le hx)).ne')
  have hi := hd.to_local_left_inverse hne
    (g := thermalFlow d F m) (Eventually.of_forall (flow_clock d F m))
  simpa only [inv_neg, inv_inv] using hi.hasDerivAt

theorem flow_preimage (hm : d.θ ≤ m) {t : ℝ} (ht : t ∈ Set.Icc 120 (massClock d F m d.θ)) :
    ∃ x ∈ Set.Icc d.θ m, massClock d F m x = t := by
  have hc : Continuous (massClock d F m) :=
    continuous_iff_continuousAt.mpr fun x => (massClock_deriv d F m x).hasDerivAt.continuousAt
  exact intermediate_value_Icc' hm hc.continuousOn
    (by rwa [massClock_start] : t ∈ Set.Icc (massClock d F m m) (massClock d F m d.θ))

theorem flow_solution (hm : d.θ < m) :
    let T := massClock d F m d.θ
    let f := thermalFlow d F m
    120 < T ∧ f 120 = m ∧ f T = d.θ ∧
      ∀ t ∈ Set.Icc 120 T, d.θ ≤ f t ∧ HasDerivWithinAt f (-drift d F (f t))
        (Set.Icc 120 T) t := by
  have h := massClock_decreasing d F m hm
  rw [massClock_start] at h
  refine ⟨h,?_,flow_clock d F m d.θ,?_⟩
  · simpa only [massClock_start] using flow_clock d F m m
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := flow_preimage d F m hm.le ht
    rw [flow_clock]
    exact ⟨hx.1,(thermalFlow_deriv d F m hx.1).hasDerivWithinAt⟩

def thermalRounds (R : ℝ) (s₀ : ℕ) :=
  ⌈(massClock d F (massLevel d R s₀ / R) d.θ - 120) * R ^ 2 / τ₀ d⌉₊

/-- Extra rounds can be fixed before sampling to implement the soft finish. -/
def schedule (R : ℝ) (s₀ extra : ℕ) (hR : 1 ≤ jMax d R)
    (hm : d.θ < massLevel d R s₀ / R) : Driven.Schedule F d R s₀ where
  rounds := thermalRounds d F R s₀ + extra
  slots := slotCount d R
  nonempty := slotCount_pos d hR
  line := slotLine d R
  j := slotFrequency d R
  whole := slotWhole d R
  ordered := slotOrdered d R
  flow := thermalFlow d F (massLevel d R s₀ / R)
  endDate := massClock d F (massLevel d R s₀ / R) d.θ
  solution := flow_solution d F _ hm
  floorRounds := Nat.le_add_right _ _
  modulus := layerModulus d R s₀
  layers := layerModulus_layers d R s₀

end QG.Scalar.Records
