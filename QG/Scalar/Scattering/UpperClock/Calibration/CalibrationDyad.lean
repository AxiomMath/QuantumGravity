import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandKernelRow

/-! Summation over the signed terms at one stage, followed by the cut
at the first trial radius. The gate uses the full free occupations. -/

noncomputable section
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.RadialDelay

abbrev Table (c : Constants) := ∀ j, List (BandKernel c j)

variable {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ)

def atScale (d : ℕ) (ps : List (BandKernel c (W.stage (2^d)))) : Op x.H :=
  (ps.map (BandKernel.entry x W start D d)).sum

theorem atScale_row (d : ℕ) (ps : List (BandKernel c (W.stage (2^d)))) (hl : Late c W d) :
    Row x d (atScale x W start D d ps) := by
  induction ps with
  | nil => exact Row.zero x d
  | cons P ps ih =>
    rw [atScale, List.map_cons, List.sum_cons]
    exact (P.row x W start D d hl).add ih

theorem atScale_protected (d : ℕ) (ps : List (BandKernel c (W.stage (2^d)))) (hl : Late c W d)
    {v : x.H.E} (hv : Protected x W start v) : atScale x W start D d ps v = 0 := by
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    rw [atScale, List.map_cons, List.sum_cons, add_apply, P.protected x W start D d hl hv,
      zero_add]
    exact ih

variable (first : ℕ) (F : Table c)

def dyad (d : ℕ) : Op x.H :=
  if first ≤ d then atScale x W start D d (F (W.stage (2^d))) else 0

theorem dyad_row (hl : ∀ d ≥ first, Late c W d) (d : ℕ) :
    Row x d (dyad x W start D first F d) := by
  unfold dyad
  split
  · exact atScale_row x W start D d _ (hl d ‹_›)
  · exact Row.zero x d

theorem dyad_protected (hl : ∀ d ≥ first, Late c W d)
    {v : x.H.E} (hv : Protected x W start v) (d : ℕ) :
    dyad x W start D first F d v = 0 := by
  unfold dyad
  split
  · exact atScale_protected x W start D d _ (hl d ‹_›) hv
  · rfl

end QG.Scalar.Scattering.ParticleCalibration
