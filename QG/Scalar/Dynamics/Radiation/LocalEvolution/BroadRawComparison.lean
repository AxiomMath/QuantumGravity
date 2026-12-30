import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadRemainderPair
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadRemoved

/-! Strong count limits at a common meeting index for the global and
local rows. All quantitative costs are measured on the incident energy ball. -/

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

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy


/-- At fixed scale first take both count limits. Only their difference
in the common frame is priced uniformly as the scale tends to infinity. -/
theorem BroadInputs.raw {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool) (P : Module.End ℂ EnergyCore),
        BroadContactSum cube Z.window δ a (j n) b hl hf P →
      let S := completedSectors.scaling (L n)
      let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
      ∃ x z : completedHilbert.E,
        Tendsto (fun k => Y.A true b k (j n) (U (v n).1)) atTop (𝓝 x) ∧
        Tendsto (fun k => Y.A false b k (j n) (S (v n).1)) atTop (𝓝 z) ∧
        ‖x - U (S.symm z) - U (P (v n)).1‖ ≤ L n^(-93/100:ℝ)*R n^(3/2:ℝ)*D n := by
  obtain ⟨Q⟩ := broad_pure_extension cube Z.window
  filter_upwards [h.1, hL.eventually broad_mixed_absorb,
    BroadInputs.remainders Y Q hL hδ ha hy h, BroadInputs.removed Y Q (v := v) hL hy hw h,
    BroadInputs.contact Y (v := v) hL hj hδ ha hy hI hw h]
    with n hR absorb remainder removed contact
  intro hN hl hf b P hp S U
  obtain ⟨I,hKeep,z,w,hz,hw,hRest⟩ := remainder (j n) b
  obtain ⟨u,d,hu,hd,hTail⟩ := removed hN (j n) b
  let T := broadRemainder Y Q (L n^32) (j n) b
  let A := fun t => broadNewtonSum Y (2*L n^(201/200:ℝ)) (j n) t I
  have hFinite := contact hl hf b I hKeep P hp
  obtain ⟨x,z',hx,hz',hBound⟩ := broad_limit_pair S U
    (fun k => Y.A true b k (j n) (U (v n).1)) (fun k => Y.A false b k (j n) (S (v n).1))
    (fun k => T true k (U (v n).1)) (fun k => T false k (S (v n).1)) hz hw hu hd
    (A true (U (v n).1) - U (S.symm (A false (S (v n).1)))) (P (v n)).1 hRest hFinite hTail
  refine ⟨x,z',hx,hz',hBound.trans ?_⟩
  have hAbs := absorb hR.1 ((norm_nonneg _).trans hR.2.2)
  simpa only [add_assoc,mul_assoc] using hAbs

end QG.Scalar.Dynamics.Radiation
