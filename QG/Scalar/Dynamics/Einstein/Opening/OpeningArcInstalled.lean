import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcCompare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcBand
import QG.Scalar.Dynamics.Einstein.Opening.OpeningJointBand

/-! Fix the physical interval once at entry. Both spectral orientations
are allowed. The moving generator comparisons use the whole joint orbit. -/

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

variable {s : Schedule} {near : ℕ → Op completedHilbert}
    {first : ℕ} {T : Bool → ℕ → Op completedHilbert} {V X : Auto} {B J : ℝ}

local notation "stage" => (fun k => W.stage (r k))

/-- The installed colour and the corresponding masked Stone group
share a joint exit at the profiled centre. -/
theorem OpeningArc.installed (h : OpeningArc C Z.window δ a j i L x f)
    (installed : FromRows c s visible first stage Y.K (Y.A true) near T 1 B V)
    (pos : Position c first near) (hB : 0 < B)
    (colour : Installed c s visible first stage (Y.K i) near (T i) (2*1) B X)
    (rows : ∀ᶠ d : ℝ in atTop,
      QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (Y.K i) (Y.A true i) near d)
    (spectators : ∀ k, QG.Scalar.Laboratory.NewtonRaySpectators c visible (Y.K k))
    (raw : ∀ k, Raw c visible first stage (Y.K k) (Y.A true k) 1)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) (hx : MiddleInput b x) (hi : OpeningIntervals c L x)
    (hb : Tendsto b atTop (𝓝 0))
    {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ d n ∧ d n ≤ L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hJ : 0 < J)
    (hBand : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) →
      ∀ᶠ n in atTop, OpeningBand c W J (L n) (d n) (f n (q n)))
    (hPos : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) → ∀ v, JointColumn Jc L v →
      ∀ᶠ n in atTop, OpeningGlobalPosition Y s near i (j n) (L n) (d n) (f n (q n))
        ((Jc).P (Iic (L n^(1/8:ℝ))) (v n)))
    (hTest : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) → ∀ v, JointColumn Jc L v →
      ∀ᶠ n in atTop, OpeningRowTest Y s i (j n) (L n) (d n) (f n (q n))
        ((Jc).P (Iic (L n^(1/8:ℝ))) (v n)))
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∃ w, JointColumn Jc L w ∧ ∀ᶠ n in atTop,
      let start : completedHilbert.E := frame (L n) (L n • x n) (v n)
      let last : completedHilbert.E := frame (L n) (L n • f n 1) (w n)
      ‖X start - last‖ ≤ 4 * L n^(-15/16:ℝ) ∧
      ‖(broadRawGroup Y true i (j n)).flow (-1/c.hbar) start - last‖ ≤ 3 * L n^(-15/16:ℝ) := by
  have entry : ∀ᶠ n in atTop, OpeningBand c W J (L n) (d n) (x n) := by
    simpa only [h.start] using hBand (fun _ => 0) (fun _ => left_mem_uIcc)
  have choose := hL.eventually
    (opening_interval_graph Y installed pos hB colour rows spectators raw hJ)
  have get := (choose.and (hd.and entry)).mono fun _ hn =>
    hn.1 hn.2.1.1 hn.2.1.2 hn.2.2
  obtain ⟨H,hH⟩ := broad_defect_choose (base c).F.energy get
  obtain ⟨P,hP⟩ := broad_defect_choose
    (fun _ : ℝ => (LinearIsometryEquiv.refl ℂ completedHilbert.E : Auto)) hH
  have hNonneg := completedSectors.joint_nonnegative c.quantum zero_le_one
  have graph : OpeningGeneratorBound c L (fun n t => toEnergy c (f n t))
      (fun n => (broadRawGroup Y true i (j n)).generator) H := by
    intro q hq z hz
    filter_upwards [hP,hm,hBand q hq,hPos q hq z hz,hTest q hq z hz,(hz.opening_band hNonneg hL).2]
      with n hP hMeet hF hPosition hRow hCut
    obtain ⟨hFixed,hNorm,hLarge,hz,hz',_,hDiff⟩ := hCut
    unfold broadLabel
    rw [opening_frame c (L n) hF.valid]
    exact hP.2.2 hMeet hF hz hz' hDiff hFixed (hNorm.trans hLarge) hPosition hRow
  obtain ⟨w,hw,both⟩ := h.compare Y hPay hL hj hδ ha hx hi hb
    (hP.mono fun _ hn => hn.1) graph hv
  refine ⟨w,hw,?_⟩
  filter_upwards [both,hP,(hv.opening_band hNonneg hL).2,hL.eventually_ge_atTop 1]
    with n hBoth hP hCut hl start last
  have hInv : (L n^6)⁻¹ ≤ L n^(-15/16:ℝ) := by
    rw [← Real.rpow_natCast (L n) 6,← Real.rpow_neg (zero_le_one.trans hl)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (P n (-1/c.hbar) start) _).trans ?_,hBoth.2⟩
  exact (add_le_add ((hP.2.1 hCut.2.2.2.1).trans hInv) hBoth.1).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
