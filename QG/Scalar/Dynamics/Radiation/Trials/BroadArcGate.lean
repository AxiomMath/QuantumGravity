import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadPositioned
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcMiddle

/-! A fixed global comparison along the entire reached colour path. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open Einstein
local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "τ" => (-1/c.hbar:ℝ)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {F : Bool → NewtonLocalGroup c}
    {V U : Bool → Auto} {L b : ℕ → ℝ} {x : ℕ → Amp}
variable {j : ℕ → ℕ} {d : ℕ → ℝ} {f : ℕ → ℝ → Amp}
    {i : Bool} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

open scoped Interval

def BroadArcWindow (c : Constants) (L d : ℕ → ℝ) (j : ℕ → ℕ) (f : ℕ → ℝ → Amp) : Prop :=
  ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ d n ∧ d n ≤ L n ∧
    d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n ∧
    ∀ r ∈ Icc (-1:ℝ) 1, |L n*xNorm 0 (toEnergy c (f n r))^2-d n| ≤ d n/4000

theorem BroadArcWindow.meeting (h : BroadArcWindow c L d j f) :
    ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n :=
  h.mono fun _ hn => hn.2.2.2.1.trans (mul_le_mul_of_nonneg_left hn.2.1 (by norm_num))

theorem BroadArcWindow.range (h : BroadArcWindow c L d j f) :
    ∀ᶠ n in atTop, L n^(99/100:ℝ)/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n :=
  (h.and h.meeting).mono fun _ hn => ⟨(div_le_div_of_nonneg_right hn.1.1
    (by norm_num : (0:ℝ) ≤ 8)).trans hn.1.2.2.1,hn.2⟩

private theorem broad_all_dates {T : ℕ → ℝ → Prop}
    (h : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) → ∀ᶠ n in atTop, T n (q n)) :
    ∀ᶠ n in atTop, ∀ t ∈ uIcc (0:ℝ) 1, T n t := by
  classical
  have pick (n : ℕ) : ∃ q ∈ uIcc (0:ℝ) 1, T n q → ∀ t ∈ uIcc (0:ℝ) 1, T n t := by
    by_cases ok : ∀ t ∈ uIcc (0:ℝ) 1, T n t
    · exact ⟨0,left_mem_uIcc,fun _ => ok⟩
    obtain ⟨q,hq⟩ := not_forall.mp ok
    exact ⟨q,(not_imp.mp hq).1,fun ht => ((not_imp.mp hq).2 ht).elim⟩
  choose q hq hq' using pick
  exact (h q hq).mono hq'

/-- Only one approximant is needed at each sequence of partial dates.
Both the energy interval and the carrier grid stay fixed along the path. -/
theorem BroadPositioned.arc_gate (h : BroadPositioned Y F s near P V U)
    (hP : BroadReachArcs C Z.window δ a P) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hLarge : BroadFrequencyLarge W L x) (hm : P L x)
    (hf : OpeningArc C Z.window δ a j i L x f) (hw : BroadArcWindow c L d j f)
    {R D : ℕ → ℝ} (u : ℕ → ℝ → completedHilbert.E)
    (hApprox : ∀ t : ℕ → ℝ, (∀ n, t n ∈ uIcc 0 1) →
      ∃ v, BroadInputs (base c) L R D v ∧ ∀ q > (0:ℝ), ∀ᶠ n in atTop,
        let a := L n • toAmp c (toEnergy c (f n (t n)))
        let z : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n) a (v n)
        ‖u n (t n)-z‖ ≤ (L n)^(-q)*D n)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, let l := L n
      let I := broadGridWindows l
      BroadGatePrice Y s near true i l (d n) p I
        (broadRawGroup Y true i (j n)).generator (U i) ∧
      ∀ t ∈ uIcc (0:ℝ) 1, BroadPrepared Y s near true i l (d n) (R n) (D n)
        (l^(-(p+45))*D n) I (u n t) := by
  obtain ⟨hB,hj⟩ := broad_meeting_upper (c := c) hw.meeting
  let q := p+45+1
  have hq : 0 < q := by dsimp only [q]; positivity
  have dates : ∀ᶠ n in atTop, ∀ t ∈ uIcc (0:ℝ) 1,
      let l := L n
      let I := broadGridWindows l
      BroadWindowTest c W Ec l (d n) true I ∧
      BroadPrepared Y s near true i l (d n) (R n) (D n) (l^(-(p+45))*D n) I (u n t) := by
    apply broad_all_dates
    intro t ht
    have ht' (n : ℕ) : t n ∈ Icc (-1:ℝ) 1 :=
      uIcc_subset_Icc (by norm_num) (by norm_num) (ht n)
    obtain ⟨hy,hFreq⟩ := broad_arc_entry hf Z.scheduled hδ ha hL hB hj hx hLarge tendsto_id ht'
    have hMenu := hP.arc hL hb hx hm hf hw.range ht
    obtain ⟨v,hv,hClose⟩ := hApprox t ht
    filter_upwards [h.1 q hq hL hb hy hFreq hMenu hv,hClose q hq,hw,hL.eventually_ge_atTop 2,hv.1]
      with n prep close step hl hR
    obtain ⟨test,hReady⟩ := prep.2 (d n) step.1 step.2.1 (step.2.2.2.2 _ (ht' n))
    have hl₀ : 0 < L n := (by norm_num : (0:ℝ) < 2).trans_le hl
    have hD := (norm_nonneg _).trans hR.2.2
    let z : completedHilbert.E :=
      pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L (fun k => f k (t k)) n) (v n)
    have hClose : ‖z-u n (t n)‖ ≤ (L n)^(-q)*D n :=
      (norm_sub_rev z (u n (t n))).trans_le close
    refine ⟨test,(hReady i).approx ((add_le_add hClose le_rfl).trans ?_)⟩
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
    rw [← mul_assoc,mul_comm (L n),← Real.rpow_add_one hl₀.ne',
      show -q+1 = -(p+45) by dsimp [q]; ring]
  filter_upwards [dates,hw,hL.eventually (h.2 p hp)] with n ht step price
  exact ⟨(price step.1 step.2.1).2 (j n) step.2.2.1 step.2.2.2.1
    (ht 0 left_mem_uIcc).1 i,fun r hr => (ht r hr).2⟩

end QG.Scalar.Dynamics.Radiation
