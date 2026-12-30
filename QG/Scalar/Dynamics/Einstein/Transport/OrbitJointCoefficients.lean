import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellJoint
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

/-- At selected shells and dates, the two charges and the line and kernel
coefficients have simultaneous realizations on the joint core. -/
theorem orbit_joint_coefficients (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (j i : ℕ → ℕ) :
    ∃ A R B S V Q : ℕ → EndJ,
      (∀ᶠ n in atTop, BroadCharge c (L n) (r (j n)) (1 / idealColourCutRadius w (i n))
        (toAmp c (y n)) (A n) (R n)) ∧
      (∀ᶠ n in atTop, BroadCharge c (L n) (r (j n))
        ((w.J (i n)) ^ 32 / idealColourCutRadius w (i n)) (toAmp c (y n)) (B n) (S n)) ∧
      ∀ᶠ n in atTop, SmoothEnergy (y n) ∧
        ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadLine c (newtonCubicVelocity C w (i n) hl hf) (V n) ∧
            BroadKernel C w (i n) hl hf (Q n) := by
  have hReady : ∀ᶠ n in atTop, 1 ≤ L n ∧ SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n)) :=
    (hL.eventually_ge_atTop (1 : ℝ)).and hy.smooth
  have hAt (n : ℕ) (hn : 1 ≤ L n ∧ SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n))) :
      ∃ A R B S V Q : EndJ,
        BroadCharge c (L n) (r (j n)) (1 / idealColourCutRadius w (i n)) (toAmp c (y n)) A R ∧
        BroadCharge c (L n) (r (j n)) ((w.J (i n)) ^ 32 / idealColourCutRadius w (i n))
          (toAmp c (y n)) B S ∧
        BroadLine c (newtonCubicVelocity C w (i n) hn.1 hn.2.2) V ∧
        BroadKernel C w (i n) hn.1 hn.2.2 Q := by
    obtain ⟨Y, hY, _⟩ := broad_near_joint_family C w (δ := 1) (a := 1)
      one_pos one_pos (j n) (i n) hn.1 (I := {0}) isCompact_singleton (y := fun _ => y n)
      (fun _ _ => hn.2.1) (fun _ => hn.2.2) continuousOn_const
    obtain ⟨A, R, B, S, V, Q, hAR, hBS, hV, hQ, _⟩ := hY 0 (Set.mem_singleton 0)
    exact ⟨A, R, B, S, V, Q, hAR, hBS, hV, hQ⟩
  choose! A R B S V Q hAR hBS hV hQ using hAt
  exact ⟨A, R, B, S, V, Q, hReady.mono hAR, hReady.mono hBS,
    hReady.mono fun n hn => ⟨hn.2.1, hn.1, hn.2.2, hV n hn, hQ n hn⟩⟩

end QG.Scalar.Dynamics.Einstein
