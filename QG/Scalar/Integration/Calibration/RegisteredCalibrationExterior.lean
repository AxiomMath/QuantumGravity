import QG.Scalar.Integration.Calibration.RegisteredCalibrationLayers
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice

/-! Reduction of the laboratory dyads by exterior layer caps.
The argument treats both orientations of the paired Wick kernel and
both gates, including every global multiplier. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredCalibration

open ScalarModel Canonical.RadialDelay Scattering Scattering.ParticleCalibration
open Recognition
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private exteriorCut_fixed from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixReach

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ)
    {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ)

private theorem entry_exterior (d : ℕ) (P : BandKernel c (W.stage (2^d)))
    (hzero : ∀ z ∈ ParticleCalibration.band d (W.stage (2^d)), f z = 0) :
    Commute (P.entry x W start D d) (exteriorCut x hf b) := by
  let j := W.stage (2^d)
  have hr : 0 < (2:ℝ)^d := by positivity
  have hide {u : Space3} (hu : u ∈ unitBand j) : f (((2:ℝ)^d)⁻¹ • u) = 0 := by
    apply hzero
    change (2:ℝ)^d • (((2:ℝ)^d)⁻¹ • u) ∈ unitBand j
    rwa [smul_inv_smul₀ hr.ne']
  have lab : Commute (P.lab x d) (exteriorCut x hf b) := by
    apply carry_commutes_exteriorCut x hf b hr
    apply trialPairedWindowedFockRow_exterior x (exteriorWeight_rescaled_measurable hf _) b
      (unitBand_measurable j) (width_pos j).le P.measurable P.bound P.radius (scale_ge_one d)
      (allowance_nonneg c j) (countSwitch c j) (countSwitch_le c j)
    intro a t z hz
    exact ⟨fun i => hide ((P.support a t hz).1 i), fun i => hide ((P.support a t hz).2 i)⟩
  have g := gate_exterior x W start D d hf b
  exact ((g.mul_left lab).mul_left g).smul_left (((2:ℝ)^d)^2)

private theorem table_exterior (d : ℕ) (ps : List (BandKernel c (W.stage (2^d))))
    (hzero : ∀ z ∈ ParticleCalibration.band d (W.stage (2^d)), f z = 0) :
    Commute (atScale x W start D d ps) (exteriorCut x hf b) := by
  induction ps with
  | nil => exact Commute.zero_left _
  | cons P ps ih =>
    rw [atScale, List.map_cons, List.sum_cons]
    exact (entry_exterior x W start D hf b d P hzero).add_left ih

variable {x W start D} {first : ℕ} {F : Table c}

/-- A cap that fixes the output of one row also fixes the input
against that row by self-adjointness. -/
private theorem of_window {d : ℕ} {T : Op x.H} (h : Row x d T)
    (hw : ∀ n, window c d n ⊆ exterior f b n) :
    Commute T (exteriorCut x hf b) := by
  let E := exteriorCut x hf b
  have he : IsSelfAdjoint E := (Canonical.CellRegion.shellSetProjection_projection x _
    (exterior_measurable hf b) (exterior_perm f b)).1
  have fix : E * T = T := by
    apply ContinuousLinearMap.ext
    intro v
    apply exteriorCut_fixed
    intro n
    filter_upwards [windowCut_wave x d n (T v)] with k hk hout
    have hnot : k ∉ window c d n := fun hmem => hout (hw n hmem)
    rw [ite_eq_right hnot, show windowCut x d (T v) = T v from DFunLike.congr_fun h.active v] at hk
    exact hk
  have rev : T * E = T := by
    simpa only [star_mul, he.star_eq, h.self.star_eq] using congrArg star fix
  exact rev.trans fix.symm

variable (P : Calibration c W start D first F)

local notation "X" => RadialRegistration.base c
local notation "K" => dyad X W start D first F

include P

theorem tail_exterior {m d : ℕ} (hd : d < m*m)
    (hb : (2:ℝ)^((m+1)^2) ≤ b) :
    Commute (K d) (exteriorCut X (soft_measurable c (m*m)) b) := by
  apply of_window _ _ (P.row d)
  exact fun _ _ hk => (soft_window hd (by omega) hk).trans hb

theorem layer_exterior {m d : ℕ} (hd : d < m*m)
    (hb : (2:ℝ)^((m+1)^2) ≤ b) (l : ℕ) :
    Commute (K d) (exteriorCut X (layer_measurable c l) b) := by
  by_cases h : l + 1 + d.sqrt ≤ d
  · unfold dyad
    split
    · apply table_exterior
      exact fun _ hz => layer_zero (P.late _ ‹_›) h hz
    · exact Commute.zero_left _
  · apply of_window _ _ (P.row d)
    intro n k hk
    exact (Finset.sum_le_sum fun i _ => layer_le c l (k i)).trans
      ((soft_window hd (by omega) hk).trans hb)

end QG.Scalar.Integration.RegisteredCalibration
