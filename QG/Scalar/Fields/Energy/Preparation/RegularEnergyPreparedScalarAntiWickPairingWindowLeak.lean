import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows
import QG.Scalar.Geometry.CalibrationNative.NativeCountCutoff

/-! Diagonal leakage from the two outer active-energy windows. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.NativeAntiWickCoherent QG.Scalar.Geometry.NativeCountCutoff

variable {H : Hilbert} {ι : Type*} [Fintype ι]

/-- The narrow window on each side of the transported seed costs the
square root of the strict active-energy tail of the same coherent
state, at the lower edge of the narrow plateau. -/
theorem regularTransportedEnergyFitSeed_window_leak (S : Sectors H) (P : DS.Modes)
    (c : Constants) (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h) (small wide : Plateau)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (B : MeshSpace P → ℝ)
    (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B) (A : RegularCutPairAnalysis H ι)
    (f : Amp) :
    let F := S.fock h
    let u := F.D f F.o
    let D := (activeObservable c (s.band j) (r j)).spectral S
    let T := small.window D j 1
    let K := regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A
    ‖(⟪u, (T * K * T) u⟫_ℂ).re - (⟪u, K u⟫_ℂ).re‖ ≤
      2 * ‖K‖ * Real.sqrt ((D.law u).real (Ioi (small.edge j))) := by
  intro F u D T K
  have hTail := plateau_leak_sq D small j (scale := 1) one_pos u
  rw [one_mul] at hTail
  have hWindow := plateauWindow_spec small D j 1
  have hSandwich := sandwich_diag_le (M := K) hWindow.1 hWindow.2.2.1 u
  have hu : ‖u‖ = 1 := by
    change ‖F.D f F.o‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact S.vac_norm
  rw [hu, mul_one] at hSandwich
  have hReal : ‖(⟪u, (T * K * T) u⟫_ℂ).re - (⟪u, K u⟫_ℂ).re‖ ≤
      ‖ev u (T * K * T) - ev u K‖ := by
    rw [← Complex.sub_re, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  exact hReal.trans (hSandwich.trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hTail) (by positivity)))

end QG.Scalar.Fields
