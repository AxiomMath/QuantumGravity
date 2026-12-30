import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubicPrice
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUniform
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! Uniform cost of the original cubic after a count cut. The cut
commutes with dilation and contracts every incident energy graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

theorem BroadInputs.incidentCount {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ k : ℕ, ∀ {E : ℝ}, 0 ≤ E → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, r (Z.window.d+i) ≤ (L n)^(102/100:ℝ)) →
      ‖broadNewtonSum Y E j masked I ((base c).F.number.P (Iic (k:ℝ))
        ((base c).F.scaling (L n) (v n)))‖ ≤ (L n)^(-96/100:ℝ) * (R n)^(3/2:ℝ) * D n := by
  let F := (base c).F
  let M (k : ℕ) : Op completedHilbert := F.number.P (Iic (k:ℝ))
  let T (n k : ℕ) : Prop :=
    ∀ {E : ℝ}, 0 ≤ E → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, r (Z.window.d+i) ≤ (L n)^(102/100:ℝ)) →
      ‖broadNewtonSum Y E j masked I (M k (F.scaling (L n) (v n)))‖ ≤
        (L n)^(-96/100:ℝ) * (R n)^(3/2:ℝ) * D n
  suffices ∀ᶠ n in atTop, ∀ k, True → T n k from this.mono fun _ ht k => ht k trivial
  apply broad_uniform (fun _ _ => True) T
  intro φ hφ k _
  have hP (n : ℕ) (u : completedHilbert.E) : ‖M (k n) u‖ ≤ ‖u‖ :=
    (fromSpectral F.number).contract measurableSet_Iic _
  have hM : BroadInputs (base c) (L ∘ φ) (R ∘ φ) (D ∘ φ) (fun n => M (k n) (v (φ n))) := by
    refine ⟨(hφ.eventually h.1).mono (fun n hn =>
      ⟨hn.1,hn.2.1,(hP n _).trans hn.2.2⟩), ?_⟩
    intro m
    filter_upwards [hφ.eventually (h.2 m)] with n hn
    obtain ⟨z,hz,hd⟩ := hn
    exact ⟨M (k n) z, QG.Scalar.Integration.fockNumber_project_energyPowerGraph F measurableSet_Iic hz,
      (hP n z).trans hd⟩
  filter_upwards [(hL.comp hφ).eventually_gt_atTop 0, BroadInputs.incident Y (hL.comp hφ) hM]
    with n hl cost
  intro E hE j masked I hI
  have hEq : M (k n) (F.scaling (L (φ n)) (v (φ n))) =
      F.scaling (L (φ n)) (M (k n) (v (φ n))) :=
    QG.Scalar.Integration.fock_number_scaling F hl measurableSet_Iic _
  rw [hEq]
  exact cost hE j masked I hI

end QG.Scalar.Dynamics.Radiation
