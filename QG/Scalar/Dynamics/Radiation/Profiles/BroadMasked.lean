import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadColumns
import QG.Scalar.Dynamics.Radiation.Profiles.BroadRestoreShell
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadUncut

/-! Comparison on one of the retained near dyads, including both installed
colour multipliers, the physical cutoff and the global exclusion. -/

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


private theorem broad_output_tail {l : ℝ} (hl : 0 < l) (d : ℝ) :
    l^(-16:ℝ)*(l^4*d) = l^(-12:ℝ)*d := by
  rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hl]
  norm_num

theorem BroadInputs.masked {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hT : @BroadContacts c N cube Z.window δ a L y (fun n => r (j n)) i T)
    (hi : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
      let B := Y.mask (j n) (i n)
      ‖(B*S*B) (U (v n).1) - U (T n (v n)).1‖ ≤ L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n := by
  obtain ⟨M,_,hM⟩ := hy.bounded
  have out := BroadInputs.taylor (c := c) (v := v) (R := R) hL hδ ha hy hT h
  have scaled := BroadInputs.scaled (c := c) (L := L) (R := R) (D := D) (v := v) hL h 93
    (by norm_num : (0:ℝ) < 1/2000)
  unfold BroadContacts at hT
  filter_upwards [h.1,hy.smooth,hy.size,hM,hT,hi,
    hL.eventually (broad_restore_shell cube Z.window hδ ha M),
    hj.eventually (broad_factor_uncut Y hδ ha),hL.eventually (broad_reference_ceiling c),scaled,
    h.cut completedSectors rfl hL hy.centre 12 (by norm_num),
    out.cut completedSectors rfl hL hy.centre 16 (by norm_num),
    h.carrier hL hy hI Ec (p := 12) (by norm_num),
    out.carrier hL hy hI Ec (p := 16) (by norm_num)]
    with n hR hSmooth hSize hBound hRow hKeep restore uncut ceiling price
      cut₁ cut₂ carrier₁ carrier₂
  obtain ⟨hs,hs',hl,hf,hTaylor⟩ := hRow
  obtain ⟨b,hb,_,_,hEb⟩ := cut₁
  obtain ⟨q,hq,_,_,hEq⟩ := cut₂
  obtain ⟨P,hP,wave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W₀ Ec (r (j n))) (newtonColourExclusion_isometry c W₀ Ec (r (j n)))
  have hl₀ := zero_lt_one.trans_le hl
  have hD : 0 ≤ 2*L n^(201/200:ℝ) := by positivity
  have hTail := carrier₂ P hP wave
  rw [broad_output_tail hl₀] at hTail hq
  have hError := restore hl (R := R n) hR.1 hR.2.1 ((norm_nonneg _).trans hR.2.2)
    (i n) hs hs' (r (j n)) (y := y n) hSmooth.1 hBound hf hSize (Y := T n) hTaylor (v n)
    (price _ (le_max_left ..)) hD P hP (carrier₁ P hP wave) hTail b q hEb hEq hb hq
  dsimp only
  rw [uncut (i n) hKeep hD (ceiling.2 hs) P wave]
  exact hError

end QG.Scalar.Dynamics.Radiation
