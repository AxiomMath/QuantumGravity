import QG.Scalar.Fields.Newton.Spin.NewtonCartesianPair
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBlock
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint

/-! The left count window identifies the Cartesian series with the spin coefficient sum. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private newton_cartesian_slice_pair from QG.Scalar.Fields.Newton.Spin.NewtonCartesianPair
open private collisionCompLpL_adjoint from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private trialAnnularSlice_adjoint from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem spin_window_of_hasSum {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a : ℝ) {r B : ℝ}
    (hr : 1 ≤ r) (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)
    {l k : ℕ} (U : NewtonSpin k →L[ℂ] NewtonSpin l) (β : ℂ)
    {A : ℕ × ℕ → Op H}
    (hA : ∀ z, A z = if (z.1 : ℝ) ≤ B * r ^ 2 then β • newtonSpinBlock F hV U z.1 z.2 else 0)
    {v w y : H.E} (hCartesian : HasSum (fun z => A z v) w)
    (hSpin : HasSum (fun z : ℕ × ℕ => newtonSpinBlock F hV U z.1 z.2 v) y) :
    newtonCountWindow F hV j a r 0 w = newtonCountWindow F hV j a r 0 (β • y) := by
  let W := newtonCountWindow F hV j a r 0
  refine (hCartesian.mapL W).unique (((hSpin.const_smul β).mapL W).congr_fun ?_)
  intro z
  change W (A z v) = W (β • newtonSpinBlock F hV U z.1 z.2 v)
  rw [hA]
  by_cases hz : (z.1 : ℝ) ≤ B * r ^ 2
  · rw [ite_eq_left hz, smul_apply]
  · rw [ite_eq_right hz, zero_apply, map_zero, map_smul]
    have hs : B < ((z.1 + l : ℕ) : ℝ) / r ^ 2 := by
      have hr₂ : 0 < r ^ 2 := pow_pos (zero_lt_one.trans_le hr) _
      refine (lt_div_iff₀ hr₂).2 ((lt_of_not_ge hz).trans_le ?_)
      exact_mod_cast Nat.le_add_right z.1 l
    have hZero : W (newtonSpinBlock F hV U z.1 z.2 v) = 0 := by
      calc
        _ = W (trialAnnularProjection F hV (z.1 + l) z.2 (newtonSpinBlock F hV U z.1 z.2 v)) :=
          congrArg W (newtonSpinBlock_output F hV U z.1 z.2 v).symm
        _ = 0 := by
          dsimp only [W]
          rw [newtonCountWindow_projection, Nat.add_zero, hSupport _ hs, Complex.ofReal_zero, zero_smul]
    rw [hZero, smul_zero]

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "U" => newtonSpinRow c hR hmK hC hK
local notation "A" => trialCartesianAnnularRow hV c hR hmK hC hK 0

private theorem newton_cartesian_spin_slice (r : ℝ) (s d : ℕ) :
    trialAnnularFockSlice x.F hV (m+2) (n+2) s d r (A s d) =
      (((r : ℂ)⁻¹) ^ ((m+2)+(n+2))) • newtonSpinBlock x.F hV U s d := by
  have hTotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply onTotal hTotal
  rintro ⟨g, hg⟩
  apply eqByTotal hTotal
  rintro ⟨f, hf⟩
  change ⟪x.F.expVec f, trialAnnularFockSlice x.F hV (m+2) (n+2) s d r (A s d) (x.F.expVec g)⟫_ℂ =
    ⟪x.F.expVec f, ((((r : ℂ)⁻¹) ^ ((m+2)+(n+2))) • newtonSpinBlock x.F hV U s d) (x.F.expVec g)⟫_ℂ
  have hScale : ((r : ℂ)⁻¹) ^ ((m+2)+(n+2)) =
      ((r : ℂ) ^ (m+2))⁻¹ * ((r : ℂ) ^ (n+2))⁻¹ := by
    rw [pow_add ((r : ℂ)⁻¹) (m+2) (n+2), inv_pow, inv_pow]
  rw [smul_apply, inner_smul_right, newton_cartesian_slice_pair x hV hR hmK hC hK r s d hf hg,
    newtonSpinBlock_coherent x.F hV U s d hf hg, hScale]
  ring

private theorem newton_spin_block_adjoint {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) {l k : ℕ}
    (S : NewtonSpin k →L[ℂ] NewtonSpin l) (s d : ℕ) :
    (newtonSpinBlock F hV S s d).adjoint = newtonSpinBlock F hV S.adjoint s d := by
  simp only [newtonSpinBlock, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    collisionCompLpL_adjoint, ContinuousLinearMap.comp_assoc]

variable (j : ℕ) (a : ℝ) {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

local notation "β" => ((r : ℂ)⁻¹) ^ ((m+2)+(n+2))
local notation "T" => trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB 0
local notation "W" => newtonCountWindow x.F hV j a r 0

/-- At zero time the count window absorbs the unchanged-count cutoff in
the Cartesian series, leaving the scaled spin sum under that window. -/
theorem newton_spin_window (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)
    (v y : x.H.E)
    (hSpin : HasSum (fun z : ℕ × ℕ => newtonSpinBlock x.F hV U z.1 z.2 v) y) :
    W (T v) = W (β • y) := by
  refine spin_window_of_hasSum x.F hV j a hr hSupport U β ?_
    (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hB (trialCartesianSpinPrice_nonneg m n R C)
      A (trialCartesianAnnularRow_bound hV c hR hmK hC hK 0) v) hSpin
  intro z
  simp only [trialAnnularCutSlice, newton_cartesian_spin_slice x hV hR hmK hC hK]

/-- The same projected identity holds for the two adjoint rows, with
output and input spin degrees exchanged and the same real scale. -/
theorem newton_spin_window_adjoint (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)
    (v y : x.H.E)
    (hSpin : HasSum (fun z : ℕ × ℕ => newtonSpinBlock x.F hV (U).adjoint z.1 z.2 v) y) :
    W ((T).adjoint v) = W (β • y) := by
  let A' : TrialAnnularRowFamily V (n+2) (m+2) := fun s d => (A s d).adjoint
  have hBound' (s d : ℕ) : ‖A' s d‖ ≤ trialCartesianSpinPrice m n R C := by
    simpa only [A', ContinuousLinearMap.adjoint.norm_map] using
      trialCartesianAnnularRow_bound hV c hR hmK hC hK 0 s d
  have hAdj : (T).adjoint = trialAnnularSeries x.F hV (n+2) (m+2) hr hB
      (trialCartesianSpinPrice_nonneg m n R C) A' hBound' :=
    trialAnnularSeries_adjoint x.F hV (m+2) (n+2) hr hB (trialCartesianSpinPrice_nonneg m n R C)
      A (trialCartesianAnnularRow_bound hV c hR hmK hC hK 0) A'
      (trialCartesianSpinPrice_nonneg m n R C) hBound' (fun _ _ => rfl)
  rw [hAdj]
  refine spin_window_of_hasSum x.F hV j a hr hSupport (U).adjoint β ?_
    (trialAnnularSeries_hasSum x.F hV (n+2) (m+2) hr hB
      (trialCartesianSpinPrice_nonneg m n R C) A' hBound' v) hSpin
  intro z
  rw [← trialAnnularSlice_adjoint x.F hV (m+2) (n+2) A z A' (fun _ _ => rfl)]
  by_cases hz : (z.1 : ℝ) ≤ B * r ^ 2
  · simp only [trialAnnularCutSlice, ite_eq_left hz, newton_cartesian_spin_slice x hV hR hmK hC hK,
      map_smulₛₗ, map_pow, map_inv₀, Complex.conj_ofReal, newton_spin_block_adjoint]
  · simp only [trialAnnularCutSlice, ite_eq_right hz, map_zero]

end QG.Scalar.Fields
