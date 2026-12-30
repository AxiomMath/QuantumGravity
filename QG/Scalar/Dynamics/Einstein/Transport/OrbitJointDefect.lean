import QG.Scalar.Dynamics.Einstein.Transport.OrbitJointSingle
import QG.Scalar.Dynamics.Einstein.Transport.OrbitJointFinite
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointGenerator

/-! The generator defect on a full joint column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private broad_defect_choose from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointDefect

/-- The true count-limit generator, pulled back by the physical frame,
minus the very same ordered contacts as in the leading equation. -/
theorem orbit_joint_defect (Y : NewtonRows Z visible E₀ δ a) {b : Bool}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : OrbitLabels c L y) (hI : BroadIntervals c W L y) (hp : BroadPrices Z.window L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    (G : ∀ n, BroadRawGroup Y true b (j n)) :
    BroadJointDefect C Z.window δ a j b L y (fun n => (G n).generator) := by
  apply orbit_joint_defect_of_finite Y hL hy G
  intro v hv P hP k hk I hIndex U
  have hk' : 1 ≤ k := by omega
  have hCard := broad_precision_card hL Z.window.d hk' (I := I)
    (hIndex.mono fun _ hn i hi => ((hn i).mp hi).2)
  have hRows : ∀ᶠ n in atTop, ∃ F : ℕ → EndE,
      P n = ∑ i ∈ I n, F i ∧ ∀ i ∈ I n,
        ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadJointContact C Z.window δ a (j n) i hl hf (F i) := by
    filter_upwards [hP,hIndex] with n hn hI'
    obtain ⟨hl,hf,h⟩ := hn
    obtain ⟨F,hSum,hF⟩ := h.extend hk' hI'
    exact ⟨F,hSum,fun i hi => ⟨hl,hf,hF i hi⟩⟩
  obtain ⟨F,hF⟩ := broad_defect_choose 0 hRows
  let u (n i : ℕ) := (L n:ℂ) •
    ((U n).symm (broadMaskedShell Y (L n) (j n) i (U n (v n).1)) -
      (F n i (newtonJointToFree completedSectors c (v n))).1)
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hSum : BroadApproxColumn Jc L (fun n => ∑ i ∈ I n, u n i) := by
    apply BroadApproxColumn.sum hJ hL hCard (v := u)
    intro φ hφ i hi
    have hRange := (hφ.eventually hIndex).mono fun n hn => (hn (i n)).mp (hi n)
    exact orbit_joint_single Y (hL.comp hφ) (hj.comp hφ) hδ ha (hy.comp hφ) (hI.comp hφ)
      (hp.comp hφ) (hφ.eventually hw) hk' (i := i)
      (hRange.mono fun _ hn => hn.2) (hRange.mono fun _ hn => hn.1.2)
      (F := fun n => F (φ n) (i n)) ((hφ.eventually hF).mono fun n hn => hn.2 _ (hi n))
      (v ∘ φ) (broad_joint_select hv hφ)
  apply hSum.congr
  filter_upwards [hF] with n hn
  rw [hn.1]
  simp only [u,broadNewtonSum,broadMaskedShell,ite_true,sum_apply,map_sum,LinearMap.sum_apply,
    Submodule.coe_sum,← Finset.smul_sum,Finset.sum_sub_distrib]

end QG.Scalar.Dynamics.Einstein
