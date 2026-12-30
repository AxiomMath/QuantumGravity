import QG.Scalar.Integration.ClockLines.RegisteredLineDilation
import QG.Scalar.Integration.ClockLines.RegisteredLineFubini
import QG.Scalar.Integration.ClockLines.RegisteredLineKernel
import QG.Scalar.Integration.ClockLines.RegisteredLineReflection
import QG.Scalar.Integration.ClockLines.RegisteredLineRepresentative

/-! The two isometries on the same release line, before installation.
First transform the age and centre, then insert the normalized window
and the shear phase at the original label. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (JointIndex ReleaseIndex releaseFourier)

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)

local notation "ν" => μ.prod (volume : Measure (ℝ × Space3))
local notation "ρ" => μ.prod (volume : Measure (ℝ × ℝ × Space3))

/-- The positive sign keeps both Fourier variables. Its mate reverses
only the independent centre momentum. -/
def signedLineFourier (side : Bool) : Lp x.H.E 2 ν →ₗᵢ[ℂ] Lp x.H.E 2 ρ :=
  let T := (lineDilation x.H μ g hg b).comp (lineFourier x.H μ)
  if side then T else reflectedLine x μ T

/-- The positive sign agrees with the canonical three iterated integrals
on all compact age and centre sections, for the full product measure. -/
theorem signedLineFourier_compact (f : ReleaseIndex → x.H.E) (hf : MemLp f 2 ν)
    (N : ℕ) (hN : ∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → f (q, u, X) = 0) :
    signedLineFourier x μ g hg b true (hf.toLp f) =ᵐ[ρ] releaseFourier g b f := by
  let V := lineFourier x.H μ (hf.toLp f)
  let U := lineDilation x.H μ g hg b V
  let : MeasurableSpace x.H.E := borel _
  let : BorelSpace x.H.E := ⟨rfl⟩
  have hr := lineRepresentative x.H μ g b f hf
  refine EventuallyEq.trans (f := ⇑U) ?_ hr.ae_eq_mk.symm
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable U).measurable hr.stronglyMeasurable_mk.measurable)).mpr
  filter_upwards [lineKernel_ae x.H μ g b f hf N hN, lineFourier_ae x.H μ f hf,
    Measure.ae_ae_of_ae_prod (lineDilation_ae x.H μ g hg b V),
    Measure.ae_ae_of_ae_prod hr.ae_eq_mk] with q hK hF hD hR
  obtain ⟨h, eq⟩ := hK
  filter_upwards [hD, hR, Measure.quasiMeasurePreserving_snd.ae eq,
    Measure.quasiMeasurePreserving_snd.ae (hF h)] with p hd he hk hv
  exact hd.trans ((congrArg (lineWindow g b q p.1 p.2.1 • ·) hv).trans
    ((hk p.1).symm.trans he))

theorem signedLineFourier_mate (v w : Lp x.H.E 2 ν)
    (h : v =ᵐ[ν] fun p => x.θ.boundary.symmetry.mate (w p)) :
    signedLineFourier x μ g hg b false v =ᵐ[ρ] fun p : JointIndex =>
      x.θ.boundary.symmetry.mate (signedLineFourier x μ g hg b true w
        (p.1,p.2.1,p.2.2.1,-p.2.2.2)) :=
  reflectedLine_ae x μ ((lineDilation x.H μ g hg b).comp (lineFourier x.H μ)) v w h

end QG.Scalar.Integration.RegisteredClockBlocks
