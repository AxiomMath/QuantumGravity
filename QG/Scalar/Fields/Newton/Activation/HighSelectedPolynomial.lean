import QG.Scalar.Fields.Newton.Activation.HighShellCurve
import QG.Scalar.Fields.Newton.Activation.HighInnerProfiles
import QG.Scalar.Fields.Newton.Activation.NewtonNearMargin
import QG.Scalar.Fields.Newton.Activation.NewtonSlackSpectral

/-! Spectral and derivative hypotheses for both installed polynomials
at the lower edge of a selected moving near shell. -/

noncomputable section

open Filter Set Polynomial
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost
open private high_near_radius_top from QG.Scalar.Fields.Newton.Spin.HighRawSelected
open private trialOrderedHeight trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
  {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- The two stored polynomials, extended by zero below the first installed stage. -/
def highSelectedPolynomials (j : ℕ) : ℝ[X] × ℝ[X] :=
  if hj : trial.stages.first ≤ j then
    let W := trial.stages.words ⟨j, hj⟩
    (W.saturation, W.slack)
  else 0

/-- The physical slack uses the biased saturation of the installed Taylor row. -/
def highSelectedSlackOp (j : ℕ) (r : ℝ) {q : ℝ} (hq : 1 ≤ q) : Op completedHilbert :=
  let T := (highEdgeOps c S.blocks.a_pos b ℓ j r hq).1
  let p := (highSelectedPolynomials S trial j).1
  let M := (1 - 3 * Real.exp (-(j : ℝ))) • aeval T p
  trialOrderedPhysicalSlack (base c) trialProfiles j q r (trialOrderedHeight (b j))
    S.blocks.a ((c.mass⁻¹ ^ 3) • M)

/-- The scalar argument of the physical slack polynomial on the same edge. -/
def highSelectedSlackValue (i : ℕ) (q : ℝ) (f : Amp) (L : ℝ) : ℝ :=
  let j := S.design.windows.stage (scale i)
  let w := (newtonDyadWick S.design S.blocks.a (fun k => b k) ℓ f L i q).1
  let h := trialOrderedHeight (b j)
  let z := newtonOrderedCenter c trialProfiles j q (scale i) h f L
  let p := (highSelectedPolynomials S trial j).1
  c.mass⁻¹ ^ 3 * ((1 - 3 * Real.exp (-(j : ℝ))) * p.eval w) +
    trialOrderedLengthSymbol S.blocks.a h z

variable {L : ℕ → ℝ} {i : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}

/-- At every fixed derivative order the installed saturation and slack
satisfy the column hypotheses simultaneously along the selected curve. -/
theorem high_selected_polynomial
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (curve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y)
    {q : ℝ} (edge : q = 1 ∨ q = 2) (hq : 1 ≤ q) (k : ℕ) (hk : 3 ≤ k) :
    let a := S.blocks.a
    let d := trial.stages.b₀ * a^3
    let j (n : ℕ) := S.design.windows.stage (scale (i n))
    let T (n : ℕ) := (highEdgeOps c S.blocks.a_pos b ℓ (j n) (scale (i n)) hq).1
    let U (n : ℕ) := highSelectedSlackOp S trial (j n) (scale (i n)) hq
    let w (n : ℕ) (s : ℝ) :=
      (newtonDyadWick S.design a (fun k => b k) ℓ (toAmp c (y n s)) (L n) (i n) q).1
    let m (n : ℕ) (s : ℝ) := highSelectedSlackValue S trial (i n) q (toAmp c (y n s)) (L n)
    let g (n : ℕ) (t : ℝ) := Real.smoothTransition (trialOrderedHeight (b (j n)) * t / a^3 - 1)
    let p (n : ℕ) := (highSelectedPolynomials S trial (j n)).1
    let H (n : ℕ) := (highSelectedPolynomials S trial (j n)).2
    ∀ᶠ n in atTop, ∀ s ∈ I,
      (∃ R, IsSelfAdjoint (T n) ∧ ‖T n‖ ≤ R ∧
        (∀ t ∈ Icc (-R) R, |(p n).eval t| ≤ 2) ∧
        (∀ l ≤ k, ∀ t ∈ Icc (-d) d, |iteratedDeriv l (p n).eval t - iteratedDeriv l id t| ≤ 1) ∧
        |w n s| ≤ d ∧ (R ≤ d ∨ |w n s| ≤ d/2)) ∧
      (∃ R, IsSelfAdjoint (U n) ∧ ‖U n‖ ≤ R ∧
        (∀ t ∈ Icc (-R) R, |(H n).eval t| ≤ 2) ∧
        (∀ l ≤ k, ∀ t ∈ Icc (-C₀) C₀, |iteratedDeriv l (H n).eval t - iteratedDeriv l (g n) t| ≤ 1) ∧
        |m n s| ≤ C₀ ∧ (R ≤ C₀ ∨ |m n s| ≤ C₀/2)) := by
  intro a d j T U w m g p H
  let P := trial.stages
  have ha : 0 < a := S.blocks.a_pos
  have hd : 0 < d := mul_pos P.positive (pow_pos ha _)
  have hMass : 0 < c.mass*a := trial.bounds.scale_pos
  have hMargin : newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans trial.margin
  have hR := high_near_radius_top hL hNear
  have hJ := S.design.windows.unbounded.comp hR
  obtain ⟨_, _, measured⟩ := newton_ordered_value (x := base c) completedSectors rfl ha
  have hZero := movingCorePower_graph (completedSectors.fock c.hbar).energy 1 0
  rw [Nat.cast_one] at hZero
  filter_upwards [curve.date, hL.eventually_ge_atTop 1,
    hR.eventually_ge_atTop (scale S.blocks.trialPower), hJ.eventually_ge_atTop k,
    (trial.width.comp hJ).eventually_ge_atTop 1] with n hn hl hLate hkJ hWidth
  let r := scale (i n)
  let h := trialOrderedHeight (b (j n))
  have hh : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨hFirst, hPaid, _, _⟩ := P.paid r hLate
  let Jn : {j : ℕ // P.first ≤ j} := ⟨j n, hFirst⟩
  let W := P.words Jn
  have hOnset : W.onset ≤ r := hPaid
  have hr : 1 ≤ r := W.onset_le.trans hOnset
  have hr₀ := zero_lt_one.trans_le hr
  have hStage : 3 ≤ j n := hk.trans hkJ
  have hℓ : 0 < ℓ (j n) := P.widths _ hFirst
  have hValid : validStage (fun k => (b k : ℝ)) ℓ (j n) ∧ 1 ≤ r :=
    ⟨⟨hStage, P.lower _ hFirst, P.upper _ hFirst, hℓ⟩, hr⟩
  have hPoly : highSelectedPolynomials S trial (j n) = (W.saturation, W.slack) :=
    dite_eq_left hFirst
  let x := S.core.fullSignedRealization
  let F := S.fit.region.profiles
  have hF : F = highInnerTrialProfiles F :=
    high_inner_trial_profiles F (congrArg Profiles.step P.profiles)
      (congrArg Profiles.turn P.profiles) (congrArg Profiles.lambda P.profiles)
  let ps := trialOrderedEinsteinTerms c (j n)
  have hT_eq : T n = trialStagePhysicalTaylorWick x F (j n) hStage ha hq hr (ℓ (j n)) hℓ
      (trialOrderedGuard a (j n)) ps := by
    rw [show T n = (highEdgeOps c S.blocks.a_pos b ℓ (j n) r hq).1 from rfl,
      highEdgeOps, dite_eq_left hValid]
    rw [hF]
    rfl
  have hAdj := (trialStagePhysicalTaylorWick_spec x F (j n) hStage ha hq hr (ℓ (j n)) hℓ
    (trialOrderedGuard a (j n)) ps (trialPhysicalLogCutoff c)).1
  obtain ⟨⟨hSize, _⟩, _, hRange, R, _, hSat, hNorm⟩ := trial.controls Jn
  have hExp : Real.exp (-8*(j n : ℝ)^4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hBudget : Real.exp (-8*(j n : ℝ)^4)*P.b₀*a^3 ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left hd.le hExp).trans hSize
  intro s _
  let f := toAmp c (y n s)
  obtain ⟨he, hSmall, hLower, hUpper⟩ := hn.energy s
  have hf : Amplitude f := (hn.smooth s).2
  have hVal : |w n s| ≤ d/2 :=
    newton_wick_margin_near ha hMargin (fun k => b k) ℓ (j n) hWidth (zero_lt_one.trans_le hl)
      hr₀ hf he hSmall hLower hUpper q
  have hNearUpper : L n * normAmp (toEnergy c f)^2 / 4 ≤ c.mass*a*r := by
    have hNonneg : 0 ≤ c.mass*a*r := mul_nonneg hMass.le hr₀.le
    linarith only [hNonneg, hUpper]
  let z := newtonOrderedCenter c trialProfiles (j n) q r h f (L n)
  have hz : ‖z‖ ≤ 16*a := (measured trialProfiles (j n) q r h hr₀ hh hl
    hf (hn.weighted s) (amplitude_norm_of_X he).1 hNearUpper hZero).1
  have hSlack := newton_slack_spectral W (trial.controls Jn) trial.positive P.positive
    edge hq hOnset hz hVal
  constructor
  · refine ⟨R, ?_, ?_, ?_, ?_, hVal.trans (half_le_self hd.le), .inr hVal⟩
    · rw [hT_eq]
      exact hAdj
    · rw [hT_eq]
      exact hNorm q edge hq r hOnset
    · intro t ht
      change |(highSelectedPolynomials S trial (j n)).1.eval t| ≤ 2
      rw [hPoly]
      exact (hSat t ht).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 2))
    · intro l hlk t ht
      change |iteratedDeriv l (highSelectedPolynomials S trial (j n)).1.eval t -
        iteratedDeriv l id t| ≤ 1
      rw [hPoly]
      exact (W.saturation_jets l (hlk.trans hkJ) t ht).trans hBudget
  · have hU_eq : U n = trialOrderedPhysicalSlack x F (j n) q r h a
        ((c.mass⁻¹ ^ 3) • trialOrderedPhysicalMass x F (j n) hStage ha hq hr
          W.saturation (ℓ (j n)) hℓ (trialOrderedGuard a (j n)) ps) := by
      have hSlackProfile (M : Op completedHilbert) :
          trialOrderedPhysicalSlack (base c) trialProfiles (j n) q r h a M =
            trialOrderedPhysicalSlack (base c) F (j n) q r h a M := by
        rw [hF]
        rfl
      rw [show U n = highSelectedSlackOp S trial (j n) r hq from rfl,
        highSelectedSlackOp, hPoly]
      change trialOrderedPhysicalSlack (base c) trialProfiles (j n) q r h a
          ((c.mass⁻¹ ^ 3) • ((1 - 3 * Real.exp (-(j n : ℝ))) • aeval (T n) W.saturation)) = _
      rw [hT_eq, hSlackProfile]
      rfl
    have hScalar : |m n s| ≤ C₀ := by
      change |highSelectedSlackValue S trial (i n) q f (L n)| ≤ C₀
      rw [highSelectedSlackValue, show S.design.windows.stage (scale (i n)) = j n from rfl, hPoly]
      exact hSlack.2.2
    refine ⟨C₀, ?_, ?_, ?_, ?_, hScalar, .inl le_rfl⟩
    · rw [hU_eq]
      exact hSlack.1
    · rw [hU_eq]
      exact hSlack.2.1
    · intro t ht
      change |(highSelectedPolynomials S trial (j n)).2.eval t| ≤ 2
      rw [hPoly]
      exact (abs_of_nonneg (hRange t ht).1).trans_le ((hRange t ht).2.trans (by norm_num))
    · intro l hlk t ht
      change |iteratedDeriv l (highSelectedPolynomials S trial (j n)).2.eval t -
        iteratedDeriv l (g n) t| ≤ 1
      rw [hPoly]
      exact (W.slack_jets l (hlk.trans hkJ) t ht).trans hExp

end QG.Scalar.Fields
