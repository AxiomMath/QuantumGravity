import QG.Cutoffs.Flight
import QG.Spectral.Comparison
import QG.Spectral.Continuous

/-! The shifted spectral calculus on a suffix at any complex date.
The real-time factor at the boundary need not vanish at infinity. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ} {ι : Type} {l : Filter ι}
    {A : ι → ScalarModel.Oscillator H hbar g s} {B : ScalarModel.Oscillator H hbar g s}

/-- Every intervening flight contracts the energy graph of any order. -/
theorem flightPower {D : Dynamics H hbar} {p : ℝ} {x y : H.E}
    (h : Graph (D.energy.power p) x y) (z : Date) (t : ℝ) :
    Graph (D.energy.power p) (flight D z t x) (flight D z t y) ∧ ‖flight D z t y‖ ≤ ‖y‖ :=
  ⟨Spectral.boundedPreserves (by unfold Spectrum.power at h; fun_prop) (flightBorel z hbar t) h,
    ((flight D z t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg y) (flightNorm D z t))⟩

variable (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    (hb : Tendsto (fun i => (A i).bottom) l (𝓝 B.bottom))

include hr hb in
theorem flightLimit {x : ι → H.E} {u : H.E}
    (hx : Tendsto x l (𝓝 u)) (z : Date) (t : ℝ) :
    Tendsto (fun i => flight (A i).dyn z t (x i)) l (𝓝 (flight B.dyn z t u)) :=
  Recognition.movingInput (fun i => flightNorm (A i).dyn z t)
    (Spectral.boundedContinuousLimits (Spectral.subtractedStrong B hr hb)
      (flightContinuous _ _ _) (flightBorel _ _ _)) hx

include hr hb in
theorem flightUniform {K : Set (Date × ℝ)} {V : Set H.E} (hK : IsCompact K) (hV : IsCompact V) :
    TendstoUniformlyOn (fun i (p : (Date × ℝ) × H.E) =>
      flight (A i).dyn p.1.1 p.1.2 p.2)
      (fun p => flight B.dyn p.1.1 p.1.2 p.2) l (K ×ˢ V) :=
  Spectral.boundedContinuousUniformOn (Spectral.subtractedStrong B hr hb) hK
    (f := fun p => flightFactor p.1 hbar p.2)
    (by unfold Function.uncurry flightFactor; fun_prop) zero_le_one
    (fun p _ => flightBound p.1 hbar p.2) hV

end QG.Cutoffs
