import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion
import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedRow

/-! Rapid comparison after a common shell motion on the retained rows. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false

/-- A uniform prefix puts each sufficiently large retained row close to a
shell column. The shell comparison then sums over all its retained rows. -/
private theorem enclosed_near_of_clear_comparison {c : Constants} {R : ShiftRows c}
    (hr : R.Enclosed) {X : ProbeFamily} {U V : ℝ → Unitary completedHilbert completedHilbert}
    (hx : ShellFamily c X)
    (h : ∀ {C C₀ θ p N : ℝ}, 1 ≤ C → 1 ≤ C₀ → 0 < θ → θ < 1/10000 → 0 ≤ p → 0 ≤ N →
      ∀ᶠ d : ℝ in atTop, ∀ L ≥ (1 : ℝ), L ≤ d^p →
        ∀ z : completedHilbert.E, Supported (base c) z (fun n k σ => ¬ R.low n k σ) →
          ShiftShellColumn c C C₀ d 0 θ z → ‖U L z - V L z‖ ≤ d^(-N)*‖z‖) :
    R.Near (fun a => (X a).trans (U a.L)) (fun a => (X a).trans (V a.L)) := by
  intro p hp N hN
  have hN₄ : 0 ≤ N + 4 := by positivity
  obtain ⟨_, _, D, hD, θ, hθ, d₀, _, hRow⟩ := hr.fixed_row hx (N := N+4) hN₄
  obtain ⟨d₁, hCompare⟩ := eventually_atTop.mp (h hD R.hC hθ.1 hθ.2 hp hN₄)
  obtain ⟨C, _, hSum⟩ := sharp_shift_rows_sum c R.hC R.hR
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually_ge_atTop d₀, ht.eventually_ge_atTop d₁,
    ht.eventually_ge_atTop C, ht.eventually_ge_atTop (4 : ℝ)] with j hj₀ hj₁ hjC hj₄
  intro a hLength K v hv hDyad
  let L := a.L
  obtain ⟨I, hI, hv⟩ := hv
  let A := (X a).trans (U L)
  let B := (X a).trans (V L)
  let d (i : ResponseRetainedRow) : ℝ := 2^i.2.2
  have hj : 1 ≤ r j := (by norm_num : (1 : ℝ) ≤ 4).trans hj₄
  have hTerm (i : ResponseRetainedRow) (hi : i ∈ I) :
      ‖A (R.col v i) - B (R.col v i)‖ ≤ (d i)^(-(N+3))*‖R.col v i‖ := by
    let w := R.col v i
    have hw : w ≠ 0 := (hI i hi).1
    have hd : r j ≤ d i := hDyad i hw
    obtain ⟨z, hClear, _, hErr, hShell, hNorm⟩ := hRow a v i (hj₀.trans hd) hw
    have hLength' : L ≤ (d i)^p :=
      hLength.trans (Real.rpow_le_rpow (zero_le_one.trans hj) hd hp)
    have hMid : ‖U L z - V L z‖ ≤ (d i)^(-(N+4))*‖z‖ :=
      hCompare (d i) (hj₁.trans hd) L a.hL hLength' z hClear.1 hShell
    have hFirst : ‖A w - U L z‖ = ‖X a w - z‖ := by
      change ‖U L (X a w) - U L z‖ = _
      rw [← map_sub, (U L).norm_map]
    have hLast : ‖V L z - B w‖ = ‖X a w - z‖ := by
      change ‖V L z - V L (X a w)‖ = _
      rw [norm_sub_rev, ← map_sub, (V L).norm_map]
    calc
      _ ≤ ‖A w - U L z‖ + (‖U L z - V L z‖ + ‖V L z - B w‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (U L z) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (V L z) _))
      _ ≤ (d i)^(-(N+4))*‖w‖ + ((d i)^(-(N+4))*(2*‖w‖) + (d i)^(-(N+4))*‖w‖) := by
        rw [hFirst, hLast]
        exact add_le_add hErr (add_le_add (hMid.trans (mul_le_mul_of_nonneg_left hNorm
          (Real.rpow_nonneg (zero_le_one.trans (hj.trans hd)) _))) hErr)
      _ = (4*(d i)^(-(N+4)))*‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        simpa only [show N+3+1 = N+4 by ring] using
          (shift_absorb_dyad (N := N+3) (hj.trans hd) (hj₄.trans hd))) (norm_nonneg _)
  have hMapA : A v = ∑ i ∈ I, A (R.col v i) :=
    (congrArg A hv.symm).trans (map_sum A _ _)
  have hMapB : B v = ∑ i ∈ I, B (R.col v i) :=
    (congrArg B hv.symm).trans (map_sum B _ _)
  change ‖A v - B v‖ ≤ _
  calc
    _ = ‖∑ i ∈ I, (A (R.col v i) - B (R.col v i))‖ := by
      rw [hMapA, hMapB, Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ I, ‖A (R.col v i) - B (R.col v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, (d i)^(-(N+3))*‖R.col v i‖ := Finset.sum_le_sum fun i hi => hTerm i hi
    _ ≤ C*(r j)^(-(N+1))*‖v‖ := by
      simpa only [d, col, show N+1+2 = N+3 by ring] using!
        hSum R.patch R.top R.order v I (N := N+1) hj (by positivity) (fun i _ => hDyad i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_absorb_dyad hj hjC) (norm_nonneg _)

/-- A uniform prefix transfers the shell comparison to every retained column
whose ordinary dyad lies above the common starting radius. -/
theorem Enclosed.near {c : Constants} {R : ShiftRows c} (hr : R.Enclosed)
    {X : ProbeFamily} {U V : ℝ → Unitary completedHilbert completedHilbert}
    (hx : ShellFamily c X) (h : ShellComparison c U V) :
    R.Near (fun a => (X a).trans (U a.L)) (fun a => (X a).trans (V a.L)) := by
  refine enclosed_near_of_clear_comparison hr hx ?_
  intro C C₀ θ p N hC hC₀ hθ hθ' hp hN
  filter_upwards [h hC hC₀ hθ hθ' hp hN] with d hd
  exact fun L hL hLength z _ hShell => hd L hL hLength z hShell

/-- A placement fixing the complement of the low faces can be removed
after the uniform prefix on every sufficiently large retained sum. -/
theorem Enclosed.near_placement {c : Constants} {R : ShiftRows c} (hr : R.Enclosed)
    {X : ProbeFamily}
    {P : Unitary completedHilbert completedHilbert}
    (hx : ShellFamily c X)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → P v = v) :
    R.Near (fun a => (X a).trans P) X := by
  let Id : Unitary completedHilbert completedHilbert := LinearIsometryEquiv.refl ℂ _
  have hNear := enclosed_near_of_clear_comparison (U := fun _ => P) (V := fun _ => Id) hr hx (by
    intro C C₀ θ p N _ _ _ _ _ _
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    intro L _ _ z hClear _
    change ‖P z - z‖ ≤ _
    rw [hFix z hClear, sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hd _) (norm_nonneg _))
  simpa only [Id, LinearIsometryEquiv.trans_refl] using hNear

end QG.Scalar.Dynamics.Radiation.ShiftRows
