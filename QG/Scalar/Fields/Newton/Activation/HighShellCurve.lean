import QG.Scalar.Fields.Newton.Activation.HighSelectedRaw
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! The common centre and weight bounds used for the two physical
edges and both exterior readings. The extension beyond the segment
may be constant at each endpoint. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Conditions on a path at a single incident dyad, with the same
constants at both edges. -/
structure HighShellDate (c : Constants) (a L r : ℝ) (y : ℝ → Amp) : Prop where
  smooth : ∀ s, SmoothEnergy (y s) ∧ Amplitude (toAmp c (y s))
  weighted : ∀ s p, Amplitude (weightAmp (labelWeight p) (toAmp c (y s)))
  continuous : Continuous (fun s => ampLp (toAmp c (y s)))
  labels : ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y s))))
  small : ∀ s, xNorm 2 (y s) ≤ Real.sqrt (c.mass*a) / 4
  near : ∀ s, c.mass*a*r/4 ≤ L*xNorm 0 (y s)^2 ∧ L*xNorm 0 (y s)^2 ≤ 2*(c.mass*a)*r

/-- Bounds for the path before taking any derivative or column order. -/
structure HighShellCurve (c : Constants) (W : Canonical.RadialDelay.Windows) (a : ℝ) (I : Set ℝ) (L r : ℕ → ℝ)
    (y : ℕ → ℝ → Amp) : Prop where
  date : ∀ᶠ n in atTop, HighShellDate c a (L n) (r n) (y n)
  radius : ∀ p, ∀ᶠ n in atTop, ∀ s ∈ I,
    normAmp (weightAmp (labelWeight p) (toAmp c (y n s))) ≤ (W.stage (r n):ℝ)+1

theorem HighShellDate.energy {c : Constants} {a L r : ℝ} {y : ℝ → Amp}
    (h : HighShellDate c a L r y) (s : ℝ) :
    let f := toAmp c (y s)
    X 2 (toEnergy c f) ∧ xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a) / 4 ∧
      c.mass*a*r/4 ≤ L*normAmp (toEnergy c f)^2 ∧ L*normAmp (toEnergy c f)^2 ≤ 2*(c.mass*a)*r := by
  intro f
  have he := toEnergy_toAmp c (y s)
  refine ⟨X_ae ((h.smooth s).1 2) he.symm,?_,?_⟩
  · exact (Geometry.xNorm_eq_of_ae 2 he).trans_le (h.small s)
  · rw [← xNorm_zero_eq_normAmp,Geometry.xNorm_eq_of_ae 0 he]
    exact h.near s

end QG.Scalar.Fields
