import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadQuantum

/-! Compact quantum menus for signed flows at bounded mass and time. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The rounded scale bounds the admissible flow times and the number of radial indices. -/
theorem broad_quantum_flow (c : Constants)
    (U : Bool → ℕ → ℝ → Unitary completedHilbert completedHilbert)
    (hU : ∀ b j v, Continuous (fun t => U b j t v)) :
    ∃ F : ℕ → Set completedHilbert.E → Set completedHilbert.E,
      (∀ n H, TotallyBounded H → TotallyBounded (F n H)) ∧
      ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ᶠ n in atTop,
        ∀ j : ℕ, c.mass*r j ≤ 8*L n → ∀ (b : Bool) (t : ℝ), |t| ≤ L n^2 →
          ∀ H : Set completedHilbert.E, ∀ v ∈ H, U b j t v ∈ F ⌈L n⌉₊ H := by
  let J (m : ℕ) : Set ℕ := {j | c.mass*r j ≤ 8*(m:ℝ)}
  let T (m : ℕ) := Icc (-((m:ℝ)^2)) ((m:ℝ)^2)
  let F (m : ℕ) (H : Set completedHilbert.E) : Set completedHilbert.E :=
    ⋃ j ∈ J m, ⋃ b : Bool, {z | ∃ t ∈ T m, ∃ v ∈ H, U b j t v = z}
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hGrowth : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hJ (m : ℕ) : (J m).Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hGrowth.const_mul_atTop hMass).eventually_gt_atTop (8*(m:ℝ)))
    refine (finite_Iio N).subset ?_
    intro j hj
    exact lt_of_not_ge fun hNj => (not_lt_of_ge hj) (hN j hNj)
  refine ⟨F, ?_, ?_⟩
  · intro m H hH
    apply (totallyBounded_biUnion (hJ m)).mpr
    intro j _
    apply totallyBounded_iUnion.mpr
    intro b
    exact broad_compact_apply (show IsCompact (T m) from isCompact_Icc)
      (U b j) (fun v => (hU b j v).continuousOn) hH
  · intro L hL
    filter_upwards [hL.eventually_ge_atTop 0] with n hn
    intro j hj b t ht H v hv
    have hCeil : L n ≤ (⌈L n⌉₊ : ℝ) := Nat.le_ceil _
    have hj' : j ∈ J ⌈L n⌉₊ := hj.trans (mul_le_mul_of_nonneg_left hCeil (by norm_num))
    have ht' : t ∈ T ⌈L n⌉₊ := abs_le.mp (ht.trans (pow_le_pow_left₀ hn hCeil 2))
    exact mem_iUnion₂.mpr ⟨j, hj', mem_iUnion.mpr ⟨b, t, ht', v, hv, rfl⟩⟩

end QG.Scalar.Dynamics.Radiation
