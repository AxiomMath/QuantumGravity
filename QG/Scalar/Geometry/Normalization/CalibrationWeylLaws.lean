import QG.Canonical.BlackHoles.Recenter
import QG.Scalar.Fields.Operators.Extension
import QG.Witness.SpectralStock
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Exact transport of the physical spectral law by a Weyl displacement. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition Witness Canonical.BH.Calibration

variable {H : Hilbert}

/-- Apply the same unitary to every column of a normal state. -/
def calibrationTransport (U : Unitary H H) (ρ : State H) : State H where
  vec j := U (ρ.vec j)
  trace_one := by simpa only [U.norm_map] using ρ.trace_one

private theorem line_commute (W : Amp → Unitary H H)
    (hmul : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ u : H.E,
      W a (W b u) = ordinaryPhase a b • W (a + b) u)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (t : ℝ) (v : H.E) :
    W (t • f) (W g v) = Complex.exp (Complex.I * (t * signal g f : ℝ)) • W g (W (t • f) v) := by
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  have he : ordinaryPhase (t • f) g =
      Complex.exp (Complex.I * (t * signal g f : ℝ)) * ordinaryPhase g (t • f) := by
    rw [ordinaryPhase_eq, ordinaryPhase_eq, ← Complex.exp_add]
    congr 1
    change (pairAmp g ((t : ℂ) • f) - pairAmp ((t : ℂ) • f) g) / 2 =
      Complex.I * (t * signal g f : ℝ) +
        (pairAmp ((t : ℂ) • f) g - pairAmp g ((t : ℂ) • f)) / 2
    simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal, signal]
    push_cast
    linear_combination -(t : ℂ) * pair_skew g f
  rw [hmul ht hg, hmul hg ht, add_comm g (t • f), smul_smul, he]

/-- The complete spectral law of a displaced state is a translate of the
original law. No moment-domain hypothesis is needed for the law itself. -/
theorem calibrationWeylLaw (W : Amp → Unitary H H)
    (hmul : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ u : H.E,
      W a (W b u) = ordinaryPhase a b • W (a + b) u)
    (A : Spectrum H) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hstone : Stone A (fun t => W (t • f))) (ρ : State H) :
    stateLaw (calibrationTransport (W g) ρ) A =
      (stateLaw ρ A).map (fun e => e + signal g f) := by
  apply Measure.ext_of_charFun
  funext t
  have hmap : Measurable (fun e : ℝ => e + signal g f) := measurable_id.add_const _
  rw [← waveChar, ← waveChar, ← readSpectral _ _ (waveBB t),
    integral_map hmap.aemeasurable (waveBB t).1.aestronglyMeasurable]
  have hRead : (calibrationTransport (W g) ρ).read (A.bounded (wave t)) =
      Complex.exp (Complex.I * (t * signal g f : ℝ)) * ρ.read (A.bounded (wave t)) := by
    rw [Density.read, Density.read, ← tsum_mul_left]
    apply tsum_congr
    intro j
    change ⟪W g (ρ.vec j), A.bounded (wave t) (W g (ρ.vec j))⟫_ℂ =
      _ * ⟪ρ.vec j, A.bounded (wave t) (ρ.vec j)⟫_ℂ
    have he (v : H.E) : A.bounded (wave t) v = W (t • f) v := (hstone.1 t v).symm
    rw [he, he, line_commute W hmul hf hg, inner_smul_right,
      LinearIsometryEquiv.inner_map_map]
  rw [hRead, readSpectral _ _ (waveBB t), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with e
  rw [wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)

/-- The exact translation law holds for the actual physical field over the
specified boundary, on the original realized state space. -/
theorem physical_calibrationWeylLaw (hx : x.θ.boundary = A.boundary S B) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (ρ : State x.H) :
    stateLaw (calibrationTransport (w.W g) ρ) (w.Φ f) =
      (stateLaw ρ (w.Φ f)).map (fun e => e + signal g f) := by
  refine calibrationWeylLaw w.W ?_ _ hf hg (w.physical _ hf) ρ
  intro u v hu hv z
  obtain ⟨z,rfl⟩ := x.J.surjective z
  rw [Fields.field_action x A S B hx w hv, Fields.field_action x A S B hx w hu,
    A.W_mul S B hu hv, Fields.field_action x A S B hx w (amplitude_add hu hv), map_smul]

end QG.Scalar.Geometry
