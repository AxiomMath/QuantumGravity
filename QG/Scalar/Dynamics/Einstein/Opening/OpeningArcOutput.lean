import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcCompare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningContactColumn
import QG.Scalar.Dynamics.Einstein.Opening.OpeningJointBand

/-! `sp:II:dy:subtract`. The scaled, displaced generator output is approximable on the very
same fluctuation cut as the input. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw
open private broad_defect_choose from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointDefect

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc

/-- Scaling back the defect once and each contact twice gives the
joint approximation for the whole generator. -/
private theorem scaled_output {y p : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop)
    (hc : BroadApproxColumn Jc L (fun n => (L n:ℂ)⁻¹^2 • p n))
    (hd : BroadApproxColumn Jc L (fun n => (L n:ℂ) • (y n - p n))) :
    BroadApproxColumn Jc L (fun n => (L n:ℂ)⁻¹^2 • y n) := by
  have herr : BroadApproxColumn Jc L (fun n => (L n:ℂ)⁻¹^2 • (y n - p n)) := by
    intro a ha
    obtain ⟨z,hz,hNear⟩ := hd a ha
    let q (n : ℕ) := (L n:ℂ)⁻¹^3
    have hq : ∀ᶠ n in atTop, ‖q n‖ ≤ 1 := by
      filter_upwards [hL.eventually_ge_atTop 1] with n hl
      dsimp only [q]
      rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hl)]
      exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl)
    refine ⟨_,hz.smul zero_le_one hq,?_⟩
    filter_upwards [hNear,hq,hL.eventually_gt_atTop 0] with n hNear hq hl
    have hScale : q n * (L n:ℂ) = (L n:ℂ)⁻¹^2 := by
      dsimp only [q]
      rw [pow_succ,mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'),mul_one]
    rw [← hScale, mul_smul,← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hNear
  exact (hc.add herr hL).congr (.of_forall fun n => by
    dsimp only
    rw [← smul_add,add_comm,sub_add_cancel])

/-- Use the actual raw contact list along any chosen dates. Project
the scaled output approximation, preserving a joint graph of order 16. -/
theorem OpeningArc.output (h : OpeningArc C Z.window δ a j i L x f)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) (hx : MiddleInput b x) (hi : OpeningIntervals c L x)
    (hb : Tendsto b atTop (𝓝 0))
    (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc (0:ℝ) 1)
    {v : ℕ → CoreJ} (hv : JointColumn Jc L (fun n => (v n).1)) :
    ∀ᶠ n in atTop,
      let T := (completedSectors.displacement (L n • f n (q n))).trans
        (completedSectors.scaling (L n))
      ∃ y z : completedHilbert.E,
        Graph (broadRawGroup Y true i (j n)).generator.operator (T (v n).1) (T y) ∧
        ‖(L n:ℂ)⁻¹^2 • y - z‖ ≤ 2*(L n^8)⁻¹ ∧
        (Jc).P (Iic (L n^(1/8:ℝ))) z = z ∧ (Jc).graphBound 16 z (L n^(1/4:ℝ)) ∧
        ‖z‖ ≤ L n^(1/4:ℝ) := by
  have ht : |(1:ℝ)| ≤ 1 := by norm_num
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hD := h.extra hx hL hb ht
  have hy := h.labels Z.scheduled hL hi hx hb ht
  obtain ⟨A,hA,_⟩ := broad_quadratic_forms Z.scheduled hPay hL hδ ha hc hD
  let good (n : ℕ) := BroadQuadraticLift C Z.window δ a (j n) i (L n)
    (toEnergy c (f n (q n))) (g n (q n)) (α n (q n)) (A n (q n))
  have hGood : ∀ᶠ n in atTop, good n := hA.mono fun n hn => hn.2 _ (hq n)
  choose! P Q hP _ _ using fun n (hg : good n) => BroadQuadraticLift.split hg
  let G := fun n => broadRawGroup Y true i (j n)
  obtain ⟨y,hGraph,hErr⟩ := broad_arc_defect Y hPay hL hj hδ ha hy hc hD G q hq
    v hv P (hGood.mono hP)
  have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
  have hPrice := broad_prices Z.scheduled hL hPay hValid hD hq
  have hSum := opening_contact_column C Z.window (j := j) (b := i) hL hδ ha
    (hy id tendsto_id q hq).1 hPrice (P := P) (hGood.mono hP) v hv
  obtain ⟨z,hz,approx⟩ := scaled_output hL hSum hErr 8 (by norm_num)
  have cut := (hz.opening_band (completedSectors.joint_nonnegative c.quantum zero_le_one) hL).2
  filter_upwards [cut,approx,hGraph,hL.eventually_gt_atTop 0] with n hCut hNear hg hl T
  obtain ⟨hFixed,hNorm,hLarge,_,h16,_,hErr⟩ := hCut
  simp only [opening_frame c (L n) (h.valid n (q n))] at hg
  refine ⟨y n,_,hg,?_,hFixed,h16,hNorm.trans hLarge⟩
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z n) _).trans (add_le_add ?_ hErr)
  convert hNear using 1
  rw [Real.rpow_neg hl.le,← Real.rpow_natCast (L n) 8]
  norm_num

end QG.Scalar.Dynamics.Einstein
