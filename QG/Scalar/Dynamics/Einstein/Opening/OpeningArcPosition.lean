import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcOutput
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPlacedColumn
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVisiblePlane
import QG.Scalar.Dynamics.Einstein.Opening.OpeningOutputPosition

/-! Position on the entire global generator, on either side of the
narrow multiplication, for the fitted opening arcs. -/

noncomputable section
open Filter Set
open scoped Topology Classical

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

open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open QG.Scalar.Laboratory (newtonColourInput newtonColourVisible newton_ray_weight)

private theorem opening_meeting_all {p q : ℕ → ℕ → Prop} {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, p n (k n))
    (test : ∀ l : ℕ → ℕ, (∀ᶠ n in atTop, p n (l n)) → ∀ᶠ n in atTop, q n (l n)) :
    ∀ᶠ n in atTop, ∀ l, p n l → q n l := by
  classical
  let bad (n : ℕ) := ∃ l, p n l ∧ ¬q n l
  let l n := if h : bad n then h.choose else k n
  have hl : ∀ᶠ n in atTop, p n (l n) := by
    filter_upwards [hk] with n hn
    by_cases h : bad n
    · rw [show l n = h.choose from dite_eq_left h]
      exact h.choose_spec.1
    · rwa [show l n = k n from dite_eq_right h]
  filter_upwards [test l hl] with n h i hi
  by_contra hFail
  have hB : bad n := ⟨i,hi,hFail⟩
  rw [show l n = hB.choose from dite_eq_left hB] at h
  exact hB.choose_spec.2 h

/-- One distance floor precedes the whole finite plane, every chosen
sequence of dates and every moving dyad of the subtraction. -/
theorem opening_arc_position (g : Bump) (s : Schedule)
    (hSchedule : ∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k))
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (Y.K i n l))
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
      ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
        Tendsto L atTop atTop → ∀ hp : ∀ n, 0 < L n, Tendsto b atTop (𝓝 0) →
        (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
        ∀ ρ > (0:ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
        (∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2) →
        (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
        ∀ {i : Bool} {x : ℕ → Amp} {f : ℕ → ℝ → Amp},
        OpeningArc C Z.window δ a j i L x f → MiddleInput b x → OpeningIntervals c L x →
        OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (x n)) →
        ∀ {J : ℝ} (q : ℕ → ℝ), (∀ n, q n ∈ uIcc 0 1) →
        (∀ᶠ n in atTop, OpeningBand c W J (L n) (L n*(b n)^2) (f n (q n))) →
        ∀ v, JointColumn Jc L v → ∀ᶠ n in atTop,
          OpeningGlobalPosition Y s (nearTest c g space) i (j n) (L n) (L n*(b n)^2)
            (f n (q n)) ((Jc).P (Iic (L n^(1/8:ℝ))) (v n)) := by
  obtain ⟨space₀,test⟩ := opening_visible_plane W g s Y.hidden acts
  refine ⟨space₀,?_⟩
  intro space hSpace m z L b u j hL hp hb hu ρ hρ hr hs hm i x f h hx hi rot J q hq hBand v hv
  have ht (n : ℕ) : q n ∈ Icc (-1:ℝ) 1 := by
    have h := hq n
    rw [uIcc_of_le zero_le_one] at h
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans h.1,h.2⟩
  have rotation := h.rotation hx (fun n => (hu n).2.2) rot ht
  have hTest := test space hSpace z hL hp hb hu ρ hρ hr hs rotation hBand
  have hNonneg := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨hCol,hCut⟩ := hv.opening_band hNonneg hL
  obtain ⟨hd,scale⟩ := opening_meeting_scale W hL hb hρ hr
  have hj := (broad_meeting_radii hL hd one_pos
    (scale.mono fun _ hn => hn.2.trans_eq (one_mul _).symm) hm).1
  let d n := L n * (b n)^2
  let w n := newtonColourInput c (L n) (f n (q n)) ((Jc).P (Iic (L n^(1/8:ℝ))) (v n))
  let E := (completedSectors.fock c.hbar).energy
  let M k := E.bounded (fun e => narrow c s k e * narrow c s k e)
  let F n := Y.A true i ⌈L n^4⌉₊ (j n)
  let R := nearTest c g space
  let placed (n k : ℕ) (t : Bool) := if t then M k (w n) else w n
  have output (t : Bool) : ∀ᶠ n in atTop, ∀ k, d n/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d n →
      ‖R k (F n (placed n k t)) - F n (placed n k t)‖ ≤ (L n)⁻¹/4 := by
    apply opening_meeting_all hm
    intro l hl
    obtain ⟨p,hpCol,hNear⟩ := opening_placed_column c s hSchedule hL hp hb hρ hr hl
      (h.input hx tendsto_id ht) hBand hCol t
    have hOut := h.output Y hPay hL hj hδ ha hx hi hb q hq hpCol
    filter_upwards [hNear,hOut,(hpCol.opening_band hNonneg hL).2,hTest,hl,hBand,
      hL.eventually (opening_output_position (c := c))]
      with n hNear hOut hGraph hTest hl hn hStep
    obtain ⟨y,z,hg,hDist,hFixed,h16,hNorm⟩ := hOut
    have h17 := newton_ray_weight hn.valid hn.weighted hn.size (m := 17) (by decide)
    exact hStep hn.valid hn.weighted hn.energy hn.lower h17 hGraph.2.2.2.1
      (broadRawGroup Y true i (j n)).generator (fun k => Y.A true i k (j n))
      (fun k v hv => ⟨(broadRawGroup Y true i (j n)).step k v hv,
        ((Y.masked i (j n)).step k v hv).2⟩)
      hNear.1 hNear.2 hg hDist (R (l n))
      ((nearTest_position c g space 0).contract _ (Nat.zero_le _))
      (hTest (l n) hl i z hFixed h16 hNorm).1
  filter_upwards [output false,output true,hTest,hCut] with n first second test cut
  unfold OpeningGlobalPosition
  intro w' F' T E' k hk M' y hy
  obtain ⟨hFixed,hNorm,hLarge,_,h16,_⟩ := cut
  obtain ⟨hIn,hSub⟩ := (test k hk i _ hFixed h16 (hNorm.trans hLarge)).2 y hy
  have hF : ‖R k (F n y) - F n y‖ ≤ (L n)⁻¹/4 := by
    rcases hy with rfl | rfl
    · exact first k hk
    · exact second k hk
  refine ⟨hIn,?_⟩
  change ‖R k (F n y - T y) - (F n y - T y)‖ ≤ _
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hF hSub).trans_eq (by ring))

end QG.Scalar.Dynamics.Einstein
