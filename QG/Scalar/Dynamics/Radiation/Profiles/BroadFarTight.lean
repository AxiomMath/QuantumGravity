import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowColumns
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadDirect
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadOutput
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFarNorm
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadLowTail
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadProjectedFar

/-! Restoration of the full far-shell identity for tight comoving columns.
The two translated terms share one energy cap and one exclusion multiplier. -/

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

theorem BroadInputs.eitherFarTight (masked : Bool) {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (hi : ∀ᶠ n in atTop, L n^(102/100:ℝ) ≤ r (Z.window.d+i n) ∧ r (Z.window.d+i n) ≤ L n^32)
    (hT : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLowRow cube Z.window (i n) hl hf (T n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1))
    {a₀ : ℕ → ℝ} (hSub : ∀ m : ℕ, ∀ᶠ n in atTop, a₀ n^m ≤ L n)
    (hCap : ∀ᶠ n in atTop, 1 ≤ a₀ n ∧ boundedEnergy (base c) (R n*a₀ n) (v n).1) :
    ∀ᶠ n in atTop, ∀ j : ℕ,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
      let M := if masked then Y.mask j (i n) else 1
      ‖(M*A*M) (U (v n).1) - (U (S.symm (A (S (v n).1))) + U (T n (v n)).1)‖ ≤
        L n^(-10:ℝ)*D n := by
  have hCore := h.1.and hCap
  have hLab := broad_tight_lab (R := R) (v := fun n => (v n).1) hL hSub
    (hCore.mono fun _ hn => ⟨hn.1.1,hn.1.2.1,hn.2⟩)
  have hPure := broad_far_inputs Y (R := R) (D := D) (v := fun n => (v n).1) hL hSub
    (hCore.mono fun _ hn => ⟨hn.1.1,hn.1.2.1,hn.2.1,hn.2.2,hn.1.2.2⟩) hi
  have hOut := BroadInputs.low (C := cube) (w := Z.window) (v := v) (T := T) (i := i)
    (R := R) hL hy hw (by
      filter_upwards [hT,hi] with n hRow hs
      exact ⟨(Real.self_le_rpow_of_one_le hRow.choose (by norm_num : (1:ℝ) ≤ 102/100)).trans
        hs.1,hRow⟩) h
  filter_upwards [h.1,hy.smooth,hT,hi,hLab,
    h.cut completedSectors rfl hL hy.centre 120 (by norm_num),
    h.carrier hL hy hI Ec (p := 120) (by norm_num),
    hPure.output 102 hL hy hI Ec, hOut.output 8 hL hy hI Ec,
    hL.eventually (broad_far_full Y hδ ha),hL.eventually (broad_projected_far Y),
    hL.eventually (broad_dated_wide Y),hL.eventually (broad_reference_band cube Z.window),
    hL.eventually (broad_far_uncut Y),hL.eventually broad_rapid_restore]
    with n hN smooth row hs hv cap carrier pureOut lowOut mask proj price band uncut rate
  intro j U S A M
  obtain ⟨hl,hf,G,Q,hG,hEq⟩ := row
  obtain ⟨P,hP,wave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W₀ Ec (r j)) (newtonColourExclusion_isometry c W₀ Ec (r j))
  obtain ⟨u,hu,_,_,hEu⟩ := cap
  obtain ⟨⟨b,hEb,hb⟩,hPureP⟩ := pureOut
  obtain ⟨⟨d,hEd,hd⟩,hOutP⟩ := lowOut
  let B := L n^(201/200:ℝ)
  let X : Op completedHilbert := (base c).F.energy.P (Iic ((3/2)*B))
  have hB : 0 ≤ B := Real.rpow_nonneg (zero_le_one.trans hl) _
  have hE : 0 ≤ 2*B := mul_nonneg (by norm_num) hB
  have hXB : B ≤ (3/2)*B := by linarith only [hB]
  have hX : ∀ u, ‖X u‖ ≤ ‖u‖ :=
    (fromSpectral (base c).F.energy).toEvents.contract measurableSet_Iic
  have hXu : X (A u) = A u := by
    have hA : A = broadReference cube Z.window hE (i n) := uncut (i n) hs.1 hE le_rfl
    rw [hA]
    have hFix := (band hE le_rfl (i n)).2 (NewtonColourMask.one c) u hEu
    simp only [one_mul,mul_one] at hFix
    exact hFix
  have hProj : X (A (U (v n).1)) =
      X (U (S.symm (A (S (v n).1))) + U (T n (v n)).1) := by
    rw [hEq]
    exact proj hl (i n) hs.1 smooth.1 hf hG (v n) hv
  let P' : Op completedHilbert := if masked then P else 1
  have hMask : M*A*M = P'*A*P' := by
    cases masked
    · rfl
    · exact mask j P hP wave hE le_rfl (i n) hs.1
  have hContract (x : completedHilbert.E) : ‖P' x‖ ≤ ‖x‖ := by
    cases masked
    · exact le_rfl
    · exact hP.contract x
  have hε : 0 ≤ L n^(-120 : ℝ)*D n :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) _) ((norm_nonneg _).trans hN.2.2)
  have hNear (x : completedHilbert.E) (hx : ‖P x-x‖ ≤ L n^(-120 : ℝ)*D n) :
      ‖P' x-x‖ ≤ L n^(-120 : ℝ)*D n := by
    cases masked
    · simpa only [P',Bool.false_eq_true,ite_false,one_apply_eq_self,sub_self,norm_zero] using hε
    · exact hx
  rw [hMask]
  exact (broad_far_norm X P' A hX hContract (price hE le_rfl (i n) hs.2)
    (U (v n).1) (U (S.symm (A (S (v n).1)))) (U (T n (v n)).1) u b d
    hXu (boundedEnergy_mono hXB hEb) (boundedEnergy_mono hXB hEd) hProj
    (hNear _ (carrier P hP wave)) (hNear _ (hPureP P hP wave)) (hNear _ (hOutP P hP wave))
    hu hb hd).trans
    (rate ((norm_nonneg _).trans hN.2.2))

theorem BroadInputs.farTight {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (hi : ∀ᶠ n in atTop, L n^(102/100:ℝ) ≤ r (Z.window.d+i n) ∧ r (Z.window.d+i n) ≤ L n^32)
    (hT : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLowRow cube Z.window (i n) hl hf (T n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1))
    {a₀ : ℕ → ℝ} (hSub : ∀ m : ℕ, ∀ᶠ n in atTop, a₀ n^m ≤ L n)
    (hCap : ∀ᶠ n in atTop, 1 ≤ a₀ n ∧ boundedEnergy (base c) (R n*a₀ n) (v n).1) :
    ∀ᶠ n in atTop, ∀ j : ℕ,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
      let M := Y.mask j (i n)
      ‖(M*A*M) (U (v n).1) - (U (S.symm (A (S (v n).1))) + U (T n (v n)).1)‖ ≤
        L n^(-10:ℝ)*D n :=
  BroadInputs.eitherFarTight Y true hL hδ ha hy hI hw hi hT h hSub hCap

end QG.Scalar.Dynamics.Radiation
