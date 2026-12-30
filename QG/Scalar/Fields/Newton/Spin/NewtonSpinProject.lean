import QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries
import QG.Scalar.Fields.Newton.Spin.NewtonSpinCore
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

/-! Projection of a Cartesian row and its adjoint on the physical energy cut. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound
  trialReverseSpinKernel_support from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The raw dilated row and its adjoint recover the physical paired row
between the cuts, and their left-projected action is the scaled spin sum. -/
theorem newton_spin_project {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar)
    {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (j : ℕ) (a : ℝ) {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0) :
    let hV := trialPhysicalAnnulus_measurable c j 1
    let T := trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB 0
    let U := newtonSpinRow c hR hmK hC hK
    let paired := trialPairedWindowedFockRow x hV hR hmK hC hK hr hB (trialAnnularEnergyWindow j a)
    let Z := carry (x.F.scaling r) (T+T.adjoint)
    let β := ((r : ℂ)⁻¹)^((m+2)+(n+2))
    let P := x.F.energy.P (Iic (c.mass*(4*a*r)))
    ‖Z‖ ≤ 2 * trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C) ∧
      P * carry (x.F.scaling r) paired * P = P * Z * P ∧
      ∀ {t : ℝ} (ht : 0 < t) (v : movingEnergyCore (S.jointEnergy t 1)),
        P (Z (S.scaling r v.val)) =
          P (S.scaling r (β • (newtonSpinSeries S c.hbar ht hV U v +
            newtonSpinSeries S c.hbar ht hV U.adjoint v))) := by
  intro hV T U paired Z β P
  let W := newtonCountWindow x.F hV j a r 0
  have hCut := newton_spin_remove_windows x j a (zero_lt_one.trans_le hr) (T + T.adjoint)
  have hW : W = trialAnnularCountWindow x.F hV (trialAnnularEnergyWindow j a) r := by
    simp only [W, newtonCountWindow, Nat.cast_zero, zero_div, add_zero]
  have hWadj : W.adjoint = W := (newtonCountWindow_selfAdjoint x.F hV j a r 0).adjoint_eq
  have hPaired : paired = W * (T + T.adjoint) * W := by
    dsimp only [paired]
    rw [trialPairedWindowedFockRow, ← trialWindowedCartesianFockSeries_adjoint x hV hR hmK hC hK
      hr hB (trialAnnularEnergyWindow j a) (trialAnnularEnergyWindow_bound j a)
      (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
      (trialReverseSpinKernel_support hK)]
    simp only [trialWindowedCartesianFockSeries, ← hW]
    change W*T*W + (W*T*W).adjoint = _
    have hAdj : (W*T*W).adjoint = W*T.adjoint*W := by
      change ((W.comp T).comp W).adjoint = (W.comp T.adjoint).comp W
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, hWadj]
    rw [hAdj, mul_add, add_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hT := trialCartesianFockSeries_norm_le x.F hV c hR hmK hC hK hr hB 0
    calc
      ‖Z‖ ≤ ‖T + T.adjoint‖ := carryBound _ _
      _ ≤ ‖T‖ + ‖T.adjoint‖ := norm_add_le _ _
      _ ≤ _ := by rw [ContinuousLinearMap.adjoint.norm_map, two_mul]; exact add_le_add hT hT
  · rw [hPaired]
    exact hCut.1
  · intro t ht v
    let u := newtonSpinSeries S c.hbar ht hV U v
    let u' := newtonSpinSeries S c.hbar ht hV U.adjoint v
    have hSum : HasSum (fun z : ℕ × ℕ => newtonSpinBlock x.F hV U z.1 z.2 v.val) u := by
      rw [hF]
      exact newtonSpinSeries_hasSum S c.hbar ht hV U v
    have hSum' : HasSum (fun z : ℕ × ℕ => newtonSpinBlock x.F hV U.adjoint z.1 z.2 v.val) u' := by
      rw [hF]
      exact newtonSpinSeries_hasSum S c.hbar ht hV U.adjoint v
    have hWin : W (T v.val) = W (β • u) :=
      newton_spin_window x hV hR hmK hC hK j a hr hB hSupport _ _ hSum
    have hWin' : W (T.adjoint v.val) = W (β • u') :=
      newton_spin_window_adjoint x hV hR hmK hC hK j a hr hB hSupport _ _ hSum'
    have hWinAdd : W ((T+T.adjoint) v.val) = W (β • (u + u')) := by
      rw [add_apply, map_add, smul_add, map_add, hWin, hWin']
    have hScaling : x.F.scaling r = S.scaling r := by
      rw [hF]
      rfl
    change P (carry (x.F.scaling r) (T+T.adjoint) (S.scaling r v.val)) =
      P (S.scaling r (β • (u + u')))
    rw [← hScaling, carryAt, ← hCut.2 ((T+T.adjoint) v.val), hWinAdd, hCut.2]

end QG.Scalar.Fields
