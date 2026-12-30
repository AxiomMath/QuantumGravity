import QG.Scalar.BlackHoles.Barriers.RadialWaves.Scaled
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential
import QG.ScalarModel.BlackHoles.StaticWave

/-! Unscaled Volterra variables for spatially tapered and full potentials.
Freeze the real frequency inside the kernel. Limits in the taper and
frequency parameters then use real domination on the whole line. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Barriers

def frozenKernel (V : ℝ → ℝ) (k : ℝ) (_z : ℂ) (x : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let w := V x / (2 * Complex.I * k)
  (w * (q.1 + cis (-2*k*x) * q.2), -w * (cis (2*k*x) * q.1 + q.2))

def frozenExit (V : ℝ → ℝ) (k : ℝ) := exitWave (frozenKernel V k) incidentPair 0

def untaperedV (i : Multiplet) (x : ℝ) := radialV i.1 i.2 (radius x)

def taperedV (ζ : ℝ → ℝ) (i : Multiplet) (x : ℝ) :=
  ζ (1 - 2 / radius x) * untaperedV i x

end QG.Scalar.Barriers
