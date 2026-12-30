import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionActiveWindow
import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCentralProjection
import QG.Scalar.Geometry.CalibrationNative.CalibrationFittedCentralRows
import QG.Scalar.Integration.Propagation.RegisteredQuietBand

/-! On the fitted rows, the active taper is already the identity below
an explicit ordinary-energy threshold. This pays the taper omissions
from ordinary centered powers of the original and translated columns. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral
open ScalarModel.BH hiding Windows
open Canonical.BH (Windows)
open QG.Scalar.Fields
open private mass_pos from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private fittedCentralRow_cap from QG.Scalar.Geometry.CalibrationNative.CalibrationFittedCentralRows
open private calibrationProjection_le_of_margin from
  QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCentralProjection
open private regularPairing_diagonal_window from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows
open private energy_wave from QG.Scalar.Integration.Propagation.RegisteredQuietBand
open private projection_add_compl from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

private theorem activeObservable_le_ordinary {n : ℕ} (j : ℕ) (k : Shell n) :
    (activeObservable c (s.band j) (r j)).value n k ≤ Body.energy c k / r j := by
  change ∑ i, scaledEdge (s.band j) (r j) (frequency c (k i)) ≤
    (∑ i, frequency c (k i)) / r j
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by
    unfold scaledEdge
    split_ifs
    · rfl
    · exact div_nonneg (frequency_nonneg c (k i)) (by unfold r; positivity)

private theorem fittedActivePlateau_fixed_below (h : Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : ℕ) (v : x.H.E) :
    let T := h.energy.window (h.activeEnergy j) j 1
    let A := x.F.energy.P (Iic (c.mass * r j * h.energy.edge j))
    T (A v) = A v := by
  intro T A
  rw [show T = h.energy.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 from
    regularPairing_diagonal_window h S hF j]
  apply S.ext
  intro n
  filter_upwards [(activeObservable c (s.band j) (r j)).spectral_bounded S
    (plateauWindow_borel h.energy j 1) n (A v),
    energy_wave S hF (measurableSet_Iic (a := c.mass * r j * h.energy.edge j)) n v] with k ht hv
  by_cases hk : c.mass * Body.energy c k ≤ c.mass * r j * h.energy.edge j
  · have hr : 0 < r j := by unfold r; positivity
    have hE : Body.energy c k / r j ≤ h.energy.edge j := by
      apply (div_le_iff₀ hr).2
      apply (mul_le_mul_iff_right₀ (mass_pos c)).mp
      simpa only [mul_assoc, mul_comm (h.energy.edge j) (r j)] using hk
    have hT := (h.energy.smooth j).2.2.2.2.1 _ ((activeObservable_le_ordinary (s := s) j k).trans hE)
    simpa only [Plateau.window, div_one, hT, sub_zero, Complex.ofReal_one, one_smul] using ht
  · have hZero : S.wave n (A v) k = 0 := by simpa only [mem_Iic, ite_eq_right hk] using hv
    rw [hZero, smul_zero] at ht
    simpa only [Plateau.window] using ht.trans hZero.symm

/-- The active plateau omission on a physical column costs only an
ordinary centered free-energy moment, with the distance to the true
active threshold measured in ordinary physical energy. -/
theorem fittedActivePlateau_sub_le_of_ordinary (h : Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : ℕ) {a η : ℝ} (hη : 0 < η)
    (hEdge : a+η ≤ c.mass * r j * h.energy.edge j) (m : ℕ) {v z : x.H.E}
    (hz : Graph (x.F.energy.mult fun e => ((e-a : ℝ) : ℂ)^m) v z) :
    ‖h.energy.window (h.activeEnergy j) j 1 v-v‖ ≤ 2 * η⁻¹^m * ‖z‖ := by
  let T := h.energy.window (h.activeEnergy j) j 1
  let E := x.F.energy
  let b₀ := c.mass * r j * h.energy.edge j
  let p := E.P (Iic b₀) v
  let w := E.P (Ioi b₀) v
  have hFixed : T p = p := fittedActivePlateau_fixed_below h S hF j v
  have hv : p+w = v := by
    simpa only [p, w, compl_Iic] using projection_add_compl E (measurableSet_Iic (a := b₀)) v
  have hw : ‖w‖ ≤ η⁻¹^m * ‖z‖ :=
    calibrationProjection_le_of_margin E measurableSet_Ioi hη m
      (fun e he => (show η ≤ e-a by linarith [show b₀ < e from he, hEdge]).trans (le_abs_self _)) hz
  have hContract : ‖T‖ ≤ 1 := (plateauWindow_spec h.energy (h.activeEnergy j) j 1).2.2.1
  calc
    _ = ‖T w-w‖ := by change ‖T v-v‖ = _; rw [← hv, map_add, hFixed]; congr 1; abel
    _ ≤ ‖T w‖ + ‖w‖ := norm_sub_le ..
    _ ≤ 2 * η⁻¹^m * ‖z‖ := by
      have hn := (T.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hContract)
      linarith only [hn, hw]

/-- One growing active plateau gives an ordinary gap of size `R` on
every central row, uniformly over the chosen compact interval of centers. -/
theorem fittedCentralRows_activePlateau_gap (h : Windows b) {u v : ℝ} (hu : 0 < u)
    (hEdge : Tendsto h.energy.edge atTop atTop) :
    ∀ᶠ R : ℝ in atTop, ∀ j ∈ fittedCentralRows c s u v R, ∀ a ∈ Icc (u*R) (v*R),
      a + R ≤ c.mass * r j * h.energy.edge j := by
  let d := min 1 (u/(8*c.mass))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hu (by positivity [mass_pos c]))
  have hMass : 0 < c.mass := mass_pos c
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hEdge.eventually (eventually_ge_atTop ((v+1)/(c.mass*d))))
  filter_upwards [eventually_gt_atTop (r N/d), eventually_gt_atTop (0 : ℝ)] with R hR hPos j hj a ha
  have hjR : d*R ≤ r j := (fittedCentralRow_cap c hPos ((mem_fittedCentralRows hPos).mp hj).2).1
  have hjN : N ≤ j := by
    by_contra! h
    have hSmall := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le
    have hBig := (div_lt_iff₀ hd).mp hR
    exact hBig.not_ge (by simpa only [r, mul_comm R d] using hjR.trans hSmall)
  have hBound : v+1 ≤ c.mass*d*h.energy.edge j := by
    simpa only [mul_comm (c.mass*d)] using (div_le_iff₀ (mul_pos hMass hd)).mp (hN j hjN)
  calc
    a + R ≤ (v+1)*R := by rw [add_mul, one_mul]; exact add_le_add ha.2 le_rfl
    _ ≤ (c.mass*d*h.energy.edge j)*R := mul_le_mul_of_nonneg_right hBound hPos.le
    _ = c.mass*(d*R)*h.energy.edge j := by ring
    _ ≤ c.mass*r j*h.energy.edge j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjR hMass.le) (h.energy.smooth j).1.le

/-- The actual active taper can be removed on every central fitted row
using one power price on the original density. The scalar gap grows
linearly in the physical radius. -/
theorem fittedCentralRows_activePlateau_columns_le (h : Windows b) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {u v : ℝ} (hu : 0 < u)
    (hEdge : Tendsto h.energy.edge atTop atTop) :
    ∀ᶠ R : ℝ in atTop, ∀ j ∈ fittedCentralRows c s u v R, ∀ a ∈ Icc (u*R) (v*R),
      ∀ (m : ℕ) {y z : Idle x.H ℕ},
        (∀ k, Graph (x.F.energy.mult fun e => ((e-a : ℝ) : ℂ)^m) (y k) (z k)) →
        ‖amplify ℕ (h.energy.window (h.activeEnergy j) j 1) y - y‖ ≤ 2 * R⁻¹^m * ‖z‖ := by
  filter_upwards [fittedCentralRows_activePlateau_gap h hu hEdge, eventually_gt_atTop (0 : ℝ)]
    with R hGap hR j hj a ha m y z hz
  let T := h.energy.window (h.activeEnergy j) j 1
  let B := (2 * R⁻¹^m) • lp.toNorm z
  have hB (k : ℕ) : ‖(amplify ℕ T y-y) k‖ ≤ B k := by
    change ‖T (y k)-y k‖ ≤ 2 * R⁻¹^m * ‖z k‖
    exact fittedActivePlateau_sub_le_of_ordinary h S hF j hR (hGap j hj a ha) m (hz k)
  refine (lp.norm_mono (by norm_num) fun k => (hB k).trans (Real.le_norm_self _)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * R⁻¹^m), lp.norm_toNorm]

end QG.Scalar.Geometry
