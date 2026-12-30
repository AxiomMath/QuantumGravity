import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp
import QG.Boson.RealFrame.Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! Completeness of the screened coefficient spaces. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson

theorem isClosed_screenedTripleWave {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X → Shell 3) : IsClosed (screenedTripleWave μ q : Set (Lp (FixedTotalSpin 1) 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hs (m : ℕ) : ∀ᵐ z ∂μ, SpinScreened (q z) ((f (u m)) z).ofLp := hf (u m)
  change ∀ᵐ z ∂μ, SpinScreened (q z) (g z).ofLp
  filter_upwards [hu, ae_all_iff.mpr hs] with z hz hs
  intro l i
  change (fun a => (g z).ofLp (Function.update i l a)) ∈ {v : Fibre | Screen (q z l) v}
  refine (frame_screen_closed (q z l)).mem_of_tendsto (b := atTop)
    (f := fun m a => ((f (u m)) z).ofLp (Function.update i l a)) ?_
    (Eventually.of_forall fun m => hs m l i)
  exact tendsto_pi_nhds.mpr fun a =>
    (PiLp.continuous_apply 2 (fun _ : Spins 3 => ℂ) (Function.update i l a)).continuousAt.tendsto.comp hz

instance screenedTripleWaveComplete {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X → Shell 3) : CompleteSpace (screenedTripleWave μ q) :=
  (isClosed_screenedTripleWave μ q).completeSpace_coe

end QG.Scalar.Scattering.AnnularFrame
