import QG.Scalar.Integration.ClockLines.RegisteredLineEdges
import QG.Scalar.Integration.ClockLines.RegisteredLineRemoval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two energy operators use the same wide pairs and narrow window.
All choices precede the fitted path and the final guard. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Canonical.BH (FittedPath native)
open NativeFractionFit (launchCentres)
open NativeCoherentPlane (dirPrice)
open private plane from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

/-- Common occupation budget, compact fit, signed white coefficient
and weighted removal on the original physical meshes. -/
structure LineEnergy (L : LineLaunch D N) (c : Constants) where
  E : LineEdges L c
  F : LineFit L
  W : LineWide L c E.wide
  K : LineCorrection L c
  B : LineRemoval K W
  labels : ∀ j w, ‖w‖ ≤ E.K j + 2 →
    F.symbol j =ᶠ[𝓝 w] L.collar.extension j ∘ lineMeshEnergy (L.V.stage j)

theorem eventually_lineEnergy (c : Constants) :
    ∀ᶠ N : ℕ in atTop, ∀ L : LineLaunch D N, Nonempty (LineEnergy L c) := by
  have h : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  filter_upwards [radialDyad_tendsto.eventually_ge_atTop (1 / c.length)] with N hn L
  obtain ⟨E⟩ := L.windows c
  obtain ⟨F, labels⟩ := L.fit (fun j => E.K j + 2)
  obtain ⟨W⟩ := L.wideRows c E.wide
  obtain ⟨K⟩ := L.correction c ((div_le_iff₀ h).mp hn)
  obtain ⟨B⟩ := K.removal W
  exact ⟨⟨E, F, W, K, B, labels⟩⟩

variable {c : Constants} {L : LineLaunch D N} (U : LineEnergy L c)

def LineEnergy.fit (j : ℕ) : Op (elementaryInputs c).witness.H :=
  lineAverage completedSectors (U.F.seed U.W j)

def LineEnergy.counter (j : ℕ) : Op (elementaryInputs c).witness.H :=
  lineAverage completedSectors (U.K.seed U.W U.B.B j)

theorem LineEnergy.prices :
    subpower atTop r (fun j => ‖U.fit j‖) 0 ∧
    subpower atTop r (fun j => ‖U.counter j‖) 0 :=
  ⟨(U.F.seed_price U.W).2, lineAverage_subpower completedSectors _ U.B.price⟩

private theorem line_leakage_rapid (p : ℝ) :
    ∀ᶠ R in atTop, ∀ j, active R j →
      2 * ‖U.fit j‖ * Real.exp (-(r j) / 2) +
        2 * ‖U.counter j‖ * Real.exp (-(r j) / 2) ≤ R ^ (-p) := by
  have hLate := eventually_active_stage_of_eventually
    (((U.prices.1 1 one_pos).and (U.prices.2 1 one_pos)).mono fun _ h _ _ => h)
  have hLimit : Tendsto (fun R : ℝ => 16 * (R ^ (1 + p) * Real.exp (-(1 / 8 : ℝ) * R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + p) (1 / 8) (by norm_num)).const_mul 16
  filter_upwards [hLate, eventually_gt_atTop (0 : ℝ), hLimit.eventually_le_const one_pos]
    with R late hR hBound j hj
  obtain ⟨hf, hk⟩ := late j hj
  simp only [zero_add, Real.rpow_one, abs_of_nonneg (norm_nonneg _)] at hf hk
  have he : Real.exp (-(r j) / 2) ≤ Real.exp (-(1 / 8 : ℝ) * R) :=
    Real.exp_le_exp.mpr (by linarith only [hj.1])
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hR p)).mp
  calc
    _ ≤ (2 * (4 * R) * Real.exp (-(1 / 8 : ℝ) * R) +
        2 * (4 * R) * Real.exp (-(1 / 8 : ℝ) * R)) * R ^ p := by
      gcongr
      · exact hf.trans hj.2
      · exact hk.trans hj.2
    _ = 16 * (R ^ (1 + p) * Real.exp (-(1 / 8 : ℝ) * R)) := by
      rw [Real.rpow_add hR, Real.rpow_one]
      ring
    _ ≤ 1 := hBound
    _ = R ^ (-p) * R ^ p := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]

/-- Simultaneous rapid errors after both physical averages. The tail is
uniform in arity, directions and all allowed complex displacements. -/
theorem LineEnergy.sandwich (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F)
    {g : Guard.Cut (elementaryInputs c).witness (D.schedule N) J}
    (W : Canonical.BH.Windows g) (hW : W.energy = U.E.narrow) (p : ℝ) :
    let x := (elementaryInputs c).witness
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
      ∀ {n : ℕ} {d : Fin n → Amp}, (∀ i, Amplitude (d i)) →
      ∀ z : Fin n → ℂ, dirPrice d * ‖z‖ ≤ 1/4 →
      let f := r j • dilate (length c (r j)) (native R j y)
      let u := x.F.D (plane f d z) x.F.o
      let T := W.energy.window (W.activeEnergy j) j 1
      ‖ev u (T * U.fit j * T) - ev u (U.fit j)‖ +
        ‖ev u (T * U.counter j * T) - ev u (U.counter j)‖ ≤ R ^ (-p) := by
  intro x
  filter_upwards [(U.E.room P hP).2 W hW, line_leakage_rapid U p]
    with R room price y hy j hj n d hd z hz
  have h := (room y hy j hj hd z hz).2.2
  exact (add_le_add (h (U.fit j)) (h (U.counter j))).trans (price j hj)

end QG.Scalar.Integration.RegisteredClockBlocks
