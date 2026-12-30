import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatRestore
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadApproximation
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFlatReference
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFarUncut
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! Transfer the reference-shell joint approximation to the actual dated shell. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Einstein (JointColumn)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {L : ℕ → ℝ} {y : ℕ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1

/-- On the retained dyads the dated shell inherits the reference approximation
to every inverse-power order after translation and subtraction. -/
theorem broad_joint_dated (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c W₀ L y)
    (hsmall : Tendsto (fun n => responseCoherentSquareCenter (toAmp c (y n)) * Real.sqrt (1 + (W₀.stage ((L n)^5) : ℝ)))
      atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, (r (j n))^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ))
    {i : ℕ → ℕ} (hi : ∀ᶠ n in atTop, (L n)^(98/100 : ℝ) ≤ r (Z.window.d+i n))
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) {u : ℕ → completedHilbert.E} :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n : ℂ) •
      ((U n).symm (broadBareShell cube Z.window (L n) (i n) (U n (v n))) - u n)) →
    BroadApproxColumn Jc L (fun n => (L n : ℂ) •
      ((U n).symm (Z.window.datedShell completedSectors (Y.U (2*(L n)^(201/200 : ℝ)))
        (i n) (U n (v n))) - u n)) := by
  intro U hApprox
  let S (n : ℕ) := Z.window.datedShell completedSectors (Y.U (2*(L n)^(201/200 : ℝ))) (i n)
  let T (n : ℕ) := broadBareShell cube Z.window (L n) (i n)
  let dated (n : ℕ) : completedHilbert.E := (U n).symm (S n (U n (v n)))
  let reference (n : ℕ) : completedHilbert.E := (U n).symm (T n (U n (v n)))
  have hInputs := broad_joint_inputs c hL hv
  have hRapid : BroadApproxColumn Jc L (fun n => (L n : ℂ) • (dated n - reference n)) := by
    apply broad_approx_of_rapid
    intro p hp
    have hNear := BroadInputs.flatReference Y hδ ha hL hj hy hI hsmall hInputs
      (p := p+2) (by linarith)
    filter_upwards [hL.eventually_gt_atTop 0, hm, hi, hNear, hL.eventually (broad_far_uncut Y)]
      with n hl hThreshold hLo hNear hFar
    have hD : 0 ≤ 2*(L n)^(201/200 : ℝ) := by positivity
    have hT : T n = broadReference cube Z.window hD (i n) := dite_eq_left hD
    have hNorm : ‖S n (U n (v n)) - T n (U n (v n))‖ ≤ (L n)^(-(p+2)) * L n := by
      rw [hT]
      rcases le_total (r (Z.window.d+i n)) ((L n)^(102/100 : ℝ)) with hUpper | hLower
      · exact hNear (i n) hLo hUpper (hThreshold.trans hLo) hD
      · have hS : S n = broadReference cube Z.window hD (i n) :=
          hFar (i n) hLower hD le_rfl
        rw [hS, sub_self, norm_zero]
        positivity
    change ‖(L n : ℂ) •
      ((U n).symm (S n (U n (v n))) - (U n).symm (T n (U n (v n))))‖ ≤ (L n)^(-p)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hl.le, ← map_sub (U n).symm,
      LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left hNorm hl.le).trans_eq ?_
    calc
      _ = (L n)^(-(p+2)) * (L n)^2 := by ring
      _ = _ := by
        rw [← Real.rpow_natCast (L n) 2, ← Real.rpow_add hl]
        congr 1
        push_cast
        ring
  change BroadApproxColumn Jc L (fun n => (L n : ℂ) • (reference n - u n)) at hApprox
  refine (hApprox.add hRapid hL).congr (Eventually.of_forall fun n => ?_)
  change (L n : ℂ) • (reference n - u n) + (L n : ℂ) • (dated n - reference n) =
    (L n : ℂ) • (dated n - u n)
  rw [← smul_add]
  congr 1
  abel

end QG.Scalar.Dynamics.Radiation
