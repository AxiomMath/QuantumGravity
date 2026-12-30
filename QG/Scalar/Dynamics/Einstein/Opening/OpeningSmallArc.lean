import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcCompare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallGraph
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallShell
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallSum

/-! `sp:II:dy:restore`. A single retained arc transports the local and profiled colours on
small squares. -/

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
open QG.Scalar.Laboratory (NewtonLocalRotation NewtonLocalGroup)
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    {F : Bool → NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

/-- The profile can be removed on the moving graph, also on arbitrary
selected dates of the second colour. -/
theorem OpeningArc.small_graph (h : OpeningArc C Z.window δ a j i L x f)
    (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))
    {k : ℕ → ℕ} (hj : ∀ᶠ n in atTop, (r (k n))^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ uIcc 0 1)
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E := frame (L n) (L n • f n (q n)) (v n)
      ∃ y z, Graph (broadRawGroup Y true i (k n)).generator.operator u y ∧
        Graph (F i).generator.operator u z ∧ ‖y-z‖ ≤ (L n^2)⁻¹ := by
  have ht : |(1:ℝ)| ≤ 1 := by norm_num
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hD := h.extra hx hL hb ht
  have hy := h.labels Z.scheduled hL hi hx hb ht id tendsto_id q hq
  have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
  have hPrice := broad_prices Z.scheduled hL hPay hValid hD hq
  have hq' (n : ℕ) : q n ∈ Icc (-1:ℝ) 1 :=
    uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hq n)
  have hInput := h.input hx tendsto_id hq'
  have graph := opening_small_graph Y (j := k) hF hL hy.1 i (fun u hu =>
    opening_small_sum Y hL hy.1 hu hj i (by
      filter_upwards [opening_small_shell Y hδ ha hInput hL hb hSmall hy.2.1
        hPrice (hD.low hL hq) u hu] with n hn
      exact hn (k n))) hv
  filter_upwards [graph] with n hn
  simpa only [id_eq,opening_frame c (L n) (h.valid n (q n))] using hn

theorem OpeningArc.small_bound (h : OpeningArc C Z.window δ a j i L x f)
    (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))
    (hj : ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ L n^(98/100:ℝ)) :
    OpeningGeneratorBound c L (fun n t => toEnergy c (f n t))
      (fun n => (broadRawGroup Y true i (j n)).generator) (fun _ => (F i).generator) := by
  intro q hq v hv
  filter_upwards [h.small_graph Y hF hPay hL hδ ha hx hi hb hSmall hj hq hv,
    hL.eventually_ge_atTop 1] with n hn hl
  obtain ⟨y,z,hy,hz,cost⟩ := hn
  simp only [broadLabel,opening_frame c (L n) (h.valid n (q n))]
  refine ⟨y,z,hy,hz,cost.trans ?_⟩
  rw [← Real.rpow_two,← Real.rpow_neg (zero_le_one.trans hl)]
  exact (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (-2:ℝ) ≤ -31/32)).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hl) _) (by norm_num))

/-- A common quadratic exit for the true local group and the masked
colour at the meeting index. -/
theorem OpeningArc.small (h : OpeningArc C Z.window δ a j i L x f)
    (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (ht : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))
    (hj : ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∃ w, JointColumn Jc L w ∧ ∀ᶠ n in atTop,
      let start : completedHilbert.E := frame (L n) (L n • x n) (v n)
      let last : completedHilbert.E := frame (L n) (L n • f n 1) (w n)
      ‖(F i).flow (-1/c.hbar) start - last‖ ≤ 3 * L n^(-15/16:ℝ) ∧
      ‖(broadRawGroup Y true i (j n)).flow (-1/c.hbar) start - last‖ ≤ 3 * L n^(-15/16:ℝ) :=
  h.compare Y hPay hL ht hδ ha hx hi hb (P := fun _ => (F i).flow)
    (.of_forall fun _ => (F i).stone) (h.small_bound Y hF hPay hL hδ ha hx hi hb hSmall hj) hv

end QG.Scalar.Dynamics.Einstein
