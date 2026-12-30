import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeExpansion
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSmall

/-! Weighted jets of the actual shrinking centre through the two rotating and radial ranges. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private annular_zero from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private cancelFlight_annular from QG.Scalar.Fields.Returns.Laws.ClosingPulse
open private freeFlight_real_smul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The correction can depend on the scale. Its growth is charged only
on the support of the rotational share. -/
structure BroadShareExpansion (c : Constants) (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ)
    (x : ℕ → Amp) (u : Amp) (v : ℕ → Amp) : Prop where
  entry : BroadEntry c L b x
  linear : Annular u
  quadratic : MiddleInput (broadShareCost W δ a L b) v
  error : BroadSmall b (fun n => x n - (b n • u + (b n)^2 • v n))

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {f : ℕ → ℝ → Amp} {u : Amp} {v : ℕ → Amp}

theorem BroadShareExpansion.first (h : BroadShareExpansion c W δ a L b x u v) :
    MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2) (fun n => x n - b n • u) := by
  let G := broadShareCost W δ a L b
  have hError : MiddleInput (fun n => G n * (b n)^2)
      (fun n => x n - (b n • u + (b n)^2 • v n)) :=
    broad_input_mono h.error.input (.of_forall fun n => le_mul_of_one_le_left (sq_nonneg _)
      (broad_share_cost W δ a L b n))
  have hQuadratic : MiddleInput (fun n => G n * (b n)^2) (fun n => (b n)^2 • v n) := by
    apply broad_input_mono (broad_input_smul h.quadratic (fun n => (b n)^2))
    exact .of_forall fun n => by rw [abs_of_nonneg (sq_nonneg _),mul_comm]
  simpa only [sub_add_eq_sub_sub,sub_add_cancel] using broad_input_add hError hQuadratic

theorem BroadShareExpansion.zero (c : Constants) (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ) :
    BroadShareExpansion c W δ a L b 0 0 0 := by
  refine ⟨BroadEntry.zero c L b,annular_zero,broad_input_zero _,?_⟩
  simp only [Pi.zero_apply,smul_zero,zero_add,sub_zero]
  exact BroadSmall.zero b

theorem BroadShareExpansion.flight (h : BroadShareExpansion c W δ a L b x u v) (T : ℝ) :
    BroadShareExpansion c W δ a L b (fun n => freeFlight T (x n)) (freeFlight T u)
      (fun n => freeFlight T (v n)) := by
  refine ⟨h.entry.flight T,?_,broad_input_flight h.quadratic T,?_⟩
  · simpa only [neg_neg] using annularNeg (cancelFlight_annular T h.linear)
  · simpa only [closingJet_flight_sub,freeFlight_add_amp,freeFlight_real_smul] using h.error.flight T

/-- Add a quadratic increment to a reference propagation. -/
theorem BroadShareExpansion.increment (h : BroadShareExpansion c W δ a L b x u v)
    (hy : BroadEntry c L b y) {q : ℕ → Amp} (hq : MiddleInput (broadShareCost W δ a L b) q)
    (hStep : BroadSmall b (fun n => y n - x n - (b n)^2 • q n)) :
    BroadShareExpansion c W δ a L b y u (fun n => v n + q n) := by
  refine ⟨hy,h.linear,broad_input_add h.quadratic hq,?_⟩
  convert h.error.add hStep using 1
  funext n
  rw [smul_add]
  abel

end QG.Scalar.Dynamics.Radiation
