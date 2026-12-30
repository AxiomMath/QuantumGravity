import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcPosition
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallArc

/-! Comparison of the masked finite-count rows on the opening arc. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
open private opening_meeting_all from QG.Scalar.Dynamics.Einstein.Opening.OpeningArcPosition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private theorem opening_transition_row_error (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      ∀ (G : Spectrum completedHilbert) (F : ℕ → Op completedHilbert),
        (∀ k (p : completedHilbert.E), finiteCount (base c) k p →
          Graph G.operator p (F k p) ∧ ‖F k p‖ ≤ 1 * ((k : ℝ) + 1) * ‖p‖) →
      let n := ⌈L^4⌉₊
      ∀ {x y : completedHilbert.E}, finiteCount (base c) n x →
        ‖x - U v‖ ≤ 4 * (L^8)⁻¹ → Graph G.operator (U v) y →
        ‖F n x - y‖ ≤ 480 * (L^4)⁻¹ := by
  filter_upwards [opening_colour_input (c := c), eventually_ge_atTop (1 : ℝ)]
    with L hCut hL
  intro f hf hWeights hEnergy hLower h₁₇ U v hv G F hStep n x y hx hNear hy
  obtain ⟨_, _, _, _, hTail⟩ := hCut hf hWeights hEnergy hLower h₁₇ hv
  have hDomain (k : ℕ) (p : completedHilbert.E) (hp : finiteCount (base c) k p) :
      ∃ a, Graph G.operator p a ∧ ‖a‖ ≤ 1 * ((k : ℝ) + 1) * ‖p‖ :=
    ⟨F k p, hStep k p hp⟩
  have hNear' : ‖U v - x‖ ≤ 4 * (L^8)⁻¹ := (norm_sub_rev _ _).trans_le hNear
  have hTailPrice : 2 * (L^8)⁻¹ ≤ 4 * (L^8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨z, hz, hRecover⟩ := newton_local_domain c G zero_le_one hDomain
    (by positivity) (U v) x hx hNear'
    (fun k => (hTail k).trans (mul_le_mul_of_nonneg_right hTailPrice (by positivity)))
  calc
    _ ≤ 40 * 1 * ((n : ℝ) + 1) * (4 * (L^8)⁻¹) := by
      rw [norm_sub_rev, ← graphUnique hz hy]
      exact hRecover (F n x) (hStep n x hx).1
    _ ≤ 40 * 1 * (3 * L^4) * (4 * (L^8)⁻¹) := by
      gcongr
      exact ceil_price (one_le_pow₀ hL)
    _ = _ := by field_simp; ring

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    {F : Bool → NewtonLocalGroup c}

/-- The meeting row and any row in the meeting-radius interval agree to
inverse-scale accuracy on either placement of the finite-count column. -/
theorem OpeningArc.transition_rows (h : OpeningArc C Z.window δ a j i L x f)
    (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (s : Schedule)
    (hSchedule : ∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k))
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-(5/8 : ℝ)))
    (hm : ∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2))
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ uIcc 0 1) {J : ℝ}
    (hBand : ∀ᶠ n in atTop, OpeningBand c W J (L n) (L n*(b n)^2) (f n (q n)))
    {v : ℕ → completedHilbert.E}
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v) :
    ∀ᶠ n in atTop,
      let d := L n*(b n)^2
      let w := newtonColourInput c (L n) (f n (q n)) (v n)
      ∀ l, d/8 ≤ c.mass*r l ∧ c.mass*r l ≤ 8*d →
      let M := (completedSectors.fock c.hbar).energy.bounded
        (fun e => narrow c s l e * narrow c s l e)
      ∀ u : completedHilbert.E, u = w ∨ u = M w →
        ‖Y.A true i ⌈L n^4⌉₊ l u - Y.A true i ⌈L n^4⌉₊ (j n) u‖ ≤ (L n)⁻¹ := by
  obtain ⟨hd, hScale⟩ := opening_meeting_scale W hL hb hρ hr
  have hRadius (l : ℕ → ℕ)
      (hl : ∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (l n) ∧
        c.mass*r (l n) ≤ 8*(L n*(b n)^2)) :
      ∀ᶠ n in atTop, (r (l n))^(2/3 : ℝ) ≤ L n^(98/100 : ℝ) :=
    (broad_meeting_radii hL hd one_pos
      (hScale.mono fun _ hn => hn.2.trans_eq (one_mul _).symm) hl).2.mono fun _ hn => hn.1
  have ht (n : ℕ) : q n ∈ Icc (-1 : ℝ) 1 := by
    have hq' := hq n
    rw [uIcc_of_le zero_le_one] at hq'
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hq'.1, hq'.2⟩
  have hInput := h.input hx tendsto_id ht
  have hNonneg := completedSectors.joint_nonnegative c.quantum zero_le_one
  let d (n : ℕ) := L n*(b n)^2
  let w (n : ℕ) := newtonColourInput c (L n) (f n (q n)) (v n)
  let E := (completedSectors.fock c.hbar).energy
  let M (l : ℕ) := E.bounded (fun e => narrow c s l e * narrow c s l e)
  let placed (n l : ℕ) (t : Bool) := if t then M l (w n) else w n
  have compare (t : Bool) : ∀ᶠ n in atTop, ∀ l, d n/8 ≤ c.mass*r l ∧ c.mass*r l ≤ 8*d n →
      ‖Y.A true i ⌈L n^4⌉₊ l (placed n l t) -
        Y.A true i ⌈L n^4⌉₊ (j n) (placed n l t)‖ ≤ (L n)⁻¹ := by
    apply opening_meeting_all hm
    intro l hl
    obtain ⟨p, hpCol, hNear⟩ := opening_placed_column c s hSchedule hL hp hb hρ hr hl
      hInput hBand hv t
    have hGraphJ := h.small_graph Y hF hPay hL hδ ha hx hi hb hSmall (hRadius j hm) hq hpCol
    have hGraphL := h.small_graph Y hF hPay hL hδ ha hx hi hb hSmall (hRadius l hl) hq hpCol
    filter_upwards [hNear, hGraphJ, hGraphL, (hpCol.opening_band hNonneg hL).2, hBand,
      hL.eventually (opening_transition_row_error c), hL.eventually_ge_atTop (1000 : ℝ)]
      with n hNear hGraphJ hGraphL hJoint hBand hStep hLarge
    obtain ⟨yj, zj, hyj, hzj, hErrJ⟩ := hGraphJ
    obtain ⟨yl, zl, hyl, hzl, hErrL⟩ := hGraphL
    have hz : zl = zj := graphUnique hzl hzj
    have hCommon : ‖yl-yj‖ ≤ 2*(L n^2)⁻¹ := by
      rw [← hz] at hErrJ
      refine (norm_sub_le_norm_sub_add_norm_sub _ zl _).trans ?_
      rw [norm_sub_rev zl yj, two_mul]
      exact add_le_add hErrL hErrJ
    have h17 := newton_ray_weight hBand.valid hBand.weighted hBand.size (m := 17) (by decide)
    have hRow (k : ℕ) {y : completedHilbert.E}
        (hy : Graph (broadRawGroup Y true i k).generator.operator
          (((completedSectors.displacement (L n • f n (q n))).trans
            (completedSectors.scaling (L n))) (p n).1) y) :
        ‖Y.A true i ⌈L n^4⌉₊ k (placed n (l n) t) - y‖ ≤ 480*(L n^4)⁻¹ :=
      hStep hBand.valid hBand.weighted hBand.energy hBand.lower h17 hJoint.2.2.2.1
        (broadRawGroup Y true i k).generator (fun m => Y.A true i m k)
        (fun m u hu => ⟨(broadRawGroup Y true i k).step m u hu,
          ((Y.masked i k).step m u hu).2⟩) hNear.1 hNear.2 hy
    have hL₁ : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 1000).trans hLarge
    have hDecay : (L n^4)⁻¹ ≤ (L n^2)⁻¹ :=
      inv_anti₀ (pow_pos (hp n) 2) (pow_le_pow_right₀ hL₁ (by decide))
    calc
      _ ≤ ‖Y.A true i ⌈L n^4⌉₊ (l n) (placed n (l n) t) - yl‖ +
          (‖yl-yj‖ + ‖yj - Y.A true i ⌈L n^4⌉₊ (j n) (placed n (l n) t)‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ yl _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ yj _))
      _ ≤ 480*(L n^4)⁻¹ + (2*(L n^2)⁻¹ + 480*(L n^4)⁻¹) := by
        rw [norm_sub_rev yj]
        exact add_le_add (hRow (l n) hyl) (add_le_add hCommon (hRow (j n) hyj))
      _ ≤ 962*(L n^2)⁻¹ := by linarith only [hDecay]
      _ ≤ L n * (L n^2)⁻¹ := mul_le_mul_of_nonneg_right
        ((by norm_num : (962 : ℝ) ≤ 1000).trans hLarge) (by positivity)
      _ = _ := by field_simp [(hp n).ne']
  filter_upwards [compare false, compare true] with n hFirst hSecond
  intro d' w' l hl M' u hu
  rcases hu with rfl | rfl
  · exact hFirst l hl
  · exact hSecond l hl

end QG.Scalar.Dynamics.Einstein
