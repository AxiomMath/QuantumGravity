import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointDefect
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadApproximation
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadIteration
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadRestore

/-! Combine the signed quadratic evolution with the pointwise translated
comparison. The correction is obtained on the whole signed interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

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

local notation "Auto" => Unitary completedHilbert completedHilbert

set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

open Einstein (JointColumn)

variable {δ a t : ℝ} {j : ℕ → ℕ} {b : Bool} {L : ℕ → ℝ}
    {y g : ℕ → ℝ → Amp} {α θ : ℕ → ℝ → ℝ}
    {V : ℕ → ℝ → ℝ → Auto}
    {G : ℕ → Spectrum completedHilbert} {W : ℕ → ℝ → Auto}

private theorem broad_joint_track {A : ℕ → ℝ → EndJ} (hV : BroadJointFlow Jc L t (-1/c.hbar) A V)
    {r q : ℕ → ℝ} (hr : ∀ n, r n ∈ uIcc 0 t) (hq : ∀ n, q n ∈ uIcc 0 t)
    {v : ℕ → CoreJ} (hv : JointColumn Jc L (fun n => (v n).1)) :
    ∃ z : ℕ → CoreJ, JointColumn Jc L (fun n => (z n).1) ∧
      ∀ᶠ n in atTop, V n (r n) (q n) (v n).1 = (z n).1 ∧
        HasDerivAt (fun u => V n (r n) u (v n).1)
          ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) • (A n (q n) (z n)).1) (q n) := by
  let p (n : ℕ) (z : CoreJ) := V n (r n) (q n) (v n).1 = z.1 ∧
    HasDerivAt (fun u => V n (r n) u (v n).1)
      ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) • (A n (q n) z).1) (q n)
  have h : ∀ᶠ n in atTop, ∃ z, p n z :=
    hV.orbit.mono fun n h => h.2.2 (r n) (q n) (hq n) (v n)
  choose! z hz using fun n (hn : ∃ z, p n z) => hn
  refine ⟨z,?_,h.mono hz⟩
  intro m ξ hξ
  obtain ⟨D,hD,hGraph⟩ := hV.columns r q hr hq _ hv m ξ hξ
  refine ⟨D,hD,?_⟩
  filter_upwards [h,hGraph] with n hn hG
  rwa [← (hz n hn).1]

theorem broad_arc_variation {A : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n))
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) t (y n) (g n) (α n) (θ n))
    (hA : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadQuadraticLift C w δ a (j n) b (L n)
      (y n s) (g n s) (α n s) (A n s))
    (hV : BroadJointFlow Jc L t (-1/c.hbar) A V) (hW : ∀ n, Stone (G n) (W n))
    (hD : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadJointDefect C w δ a j b L (fun n => y n (q n)) G) :
    BroadVariation Jc L t (fun n => broadArcFlow c (L n) (y n) (θ n) (W n)) V := by
  refine ⟨?_,hV.columns,?_⟩
  · exact hV.orbit.mono fun n hn r v => ⟨broad_arc_zero (hW n) r v,hn.1 r v⟩
  intro r s hr _ v hv q hq p hp
  obtain ⟨z,hz,hTrack⟩ := broad_joint_track hV hr hq hv
  let good (n : ℕ) := BroadQuadraticLift C w δ a (j n) b (L n)
    (y n (q n)) (g n (q n)) (α n (q n)) (A n (q n))
  have hGood : ∀ᶠ n in atTop, good n := hA.mono fun n hn => hn _ (hq n)
  choose! P Q hP hLine hQ using fun n (h : good n) => BroadQuadraticLift.split h
  obtain ⟨x,hx,hErr⟩ := hD q hq z hz P (hGood.mono hP)
  let κ := -(Complex.I * ((-1/c.hbar:ℝ):ℂ))
  obtain ⟨u,hu,hNear⟩ := hErr.smul hL κ p hp
  refine ⟨u,hu,?_⟩
  filter_upwards [hc,hθ,hGood,hTrack,hx,hNear] with n hc hθ hGood hd hx he
  let e := newtonJointToFree completedSectors c (z n)
  refine ⟨κ • (x n - (P n e).1),?_,?_⟩
  · have hF := hd.2
    rw [hQ n hGood (z n)] at hF
    exact broad_arc_derivative (s := s n) (hW n) hc hθ (hq n) (z := e) hd.1
      (hLine n hGood) hF hx
  · rw [smul_comm (L n : ℂ) κ]
    exact he

end QG.Scalar.Dynamics.Radiation
