import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalSum
import QG.Scalar.Fields.Newton.Profiles.NewtonColourTower
import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCountPrice
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! The physical splitting rows with arbitrary energy ceiling and fixed input count. -/

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert}

/-- Upward windows of the fixed splitting selection, using the same input
and output test even when the energy ceiling is not a stage value. -/
def NewtonColourWindows (C : WickVertexCubeFamily N) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (w : SplittingWindows N c) (U : ℝ → ℕ → Op completedHilbert) : Prop :=
  ∀ D ≥ (0 : ℝ), ∀ i x y, ⟪x, U D i y⟫_ℂ = wickVertexDyadic_windowForm C c R ρ
    ((2 : ℝ)^(w.d+i)) (wickVertexDyadicStageLength (w.J i)) (w.I i)
    completedSectors (w.cap i) (w.F i) D x y

theorem newton_colour_windows (C : WickVertexCubeFamily N) (R : WickShellRamp)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) : ∃ U, NewtonColourWindows C R ρ w U := by
  obtain ⟨U,hU,_⟩ := wickVertexDyadic_projectedColourWindows C c R hρ hρ₀ hρ₁
    completedSectors w.d (fun i => wickVertexDyadicStageLength (w.J i))
    (fun i => (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num))
      (w.stage i).1 (w.stage i).2).1)
    w.I w.cap w.F w.bounded w.cutoff w.energy w.square w.meets w.covers
  exact ⟨U, fun D hD i => hU D i hD⟩

/-- On the free energy window, each fixed-count row is a norm sum with
the input number projection on the right. -/
def NewtonColourWindowSum (w : SplittingWindows N c) (U : ℝ → ℕ → Op completedHilbert)
    (B : ℕ → Op completedHilbert) (keep : ℕ → Prop) [DecidablePred keep]
    (D : ℝ) (n : ℕ) (T : Op completedHilbert) : Prop :=
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  HasSum (fun i => if keep i then B i * w.datedShell completedSectors (U D) i * B i * P else 0) T

variable {B : ℕ → Op completedHilbert} {keep : ℕ → Prop} [DecidablePred keep]

/-- The number projection commutes with both energy cuts. Hence the entire
norm sum compresses exactly across arbitrary nonnegative windows. -/
theorem NewtonColourWindows.compress (hU : NewtonColourWindows C R ρ w U)
    (hB : ∀ i, NewtonColourMask c (B i))
    {d D : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) {n : ℕ} {T : Op completedHilbert}
    (hT : NewtonColourWindowSum w U B keep D n T) :
    let P : Op completedHilbert := (base c).F.energy.P (Iic d)
    NewtonColourWindowSum w U B keep d n (P * T * P) := by
  intro P
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let S (L : ℝ) := w.datedShell completedSectors (U L)
  let A (L : ℝ) (i : ℕ) := B i * S L i * B i
  have hPQ : Commute Q P := number_energy_commute (base c) n d
  have hShell (i : ℕ) : P * S D i * P = S d i := by
    let s := (2 : ℝ) ^ (w.d + i)
    rw [mul_assoc]
    exact wickVertexDyadic_projectedWindowCompatibility C c R ρ s
      (wickVertexDyadicStageLength (w.J i)) (w.I i) completedSectors
      (w.cap i) (w.F i) (w.C₁ / s) (w.C₂ / s ^ 2) hdD (U d i) (U D i)
      (hU d hd i) (hU D (hd.trans hdD) i)
  have hCut (i : ℕ) : P * A D i * P = A d i := by
    have hBP : Commute (B i) P := (hB i).energy measurableSet_Iic
    dsimp only [A]
    rw [← hShell]
    simp only [mul_assoc]
    rw [hBP.eq, ← mul_assoc P (B i), ← hBP.eq, mul_assoc]
  change HasSum (fun i => if keep i then A D i * Q else 0) T at hT
  refine ((hT.mul_left P).mul_right P).congr_fun fun i => ?_
  change (if keep i then A d i * Q else 0) =
    P * (if keep i then A D i * Q else 0) * P
  by_cases hi : keep i
  · rw [ite_eq_left hi, ite_eq_left hi, ← mul_assoc P, mul_assoc _ Q, hPQ.eq,
      ← mul_assoc _ P, hCut]
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]

/-- Finite retained sums with a uniform count price give the same bound
on the literal operator sum, including on inputs above the cutoff. -/
theorem NewtonColourWindowSum.norm_le {D : ℝ} {n : ℕ} {T : Op completedHilbert}
    (hT : NewtonColourWindowSum w U B keep D n T)
    (hFin : ∀ s : Finset ℕ, (∀ i ∈ s, keep i) →
      ∀ v : completedHilbert.E, finiteCount (base c) n v →
        ‖(∑ i ∈ s, B i * w.datedShell completedSectors (U D) i * B i) v‖ ≤ ((n : ℝ)+1) * ‖v‖) :
    ‖T‖ ≤ (n : ℝ)+1 := by
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let A (i : ℕ) := B i * w.datedShell completedSectors (U D) i * B i
  have hP (v : completedHilbert.E) : finiteCount (base c) n (P v) := by
    let E : Spectrum completedHilbert := (base c).F.number
    change (E.P (Iic (n : ℝ)) * E.P (Iic (n : ℝ))) v = E.P (Iic (n : ℝ)) v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  change HasSum (fun i => if keep i then A i * P else 0) T at hT
  refine le_of_tendsto' hT.tendsto_sum_nat.norm fun k => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact (hFin _ (fun _ h => (Finset.mem_filter.mp h).2) _ (hP v)).trans
    (mul_le_mul_of_nonneg_left ((fromSpectral (base c).F.number).contract measurableSet_Iic v)
      (by positivity))

end QG.Scalar.Fields
