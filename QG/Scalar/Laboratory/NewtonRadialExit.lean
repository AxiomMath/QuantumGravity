import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening
import QG.Scalar.Laboratory.NewtonDirect
import QG.Scalar.Laboratory.NewtonExitGap
import QG.Scalar.Laboratory.NewtonExitPhase
import QG.Scalar.Laboratory.NewtonExitPlacement
import QG.Scalar.Laboratory.NewtonExitTransport
import QG.Scalar.Laboratory.NewtonExitWeights

/-! The two physical ends of a fitted Newton wait. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields
open QG.Scalar.Geometry (ShortSignedEntrance xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- Unplaced comparison in the radial representation at one signed date.
Only convergence in the energy norm of order six, norm comparison and
a sublinear first residual graph enter the terminal reading. The fitted
centre is shared by the frame and both frequency estimates. -/
def NewtonRadialExit (F : Factors x) (e : Canonical.Background x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (z : Label) (t : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
    ∃ (Y : Amp) (v : x.H.E) (q : ℂ),
      X 6 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - e.flow (energyData c z) t) ≤ δ^2 ∧
      (S.fock c.hbar).energy.graphBound 1 v (L * δ^2) ∧ ‖q‖ = 1 ∧
      ‖x.F.free (L*t) (F.radial (newtonParticleEntry F A S B L z S.vac)) -
        q • F.radial (newtonRegularFrame F A S hL (toAmp c Y) v)‖ ≤ δ

variable {F : Factors x} (hF : Assigned x F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)

include hF hx hp hl

/-- The actual launch and the exact registered identification at the
terminal mark can be used on the same comparison column. The probe
scalar is determined by the fitted point, including the tensor sign. -/
theorem newton_ordinary_fit_of_radial_exit {z h : Label} {t : ℝ}
    {T : History → Tangent} {ρ τ : ℝ} (he : ShortSignedEntrance e T z ρ τ)
    (ht : |t| ≤ τ) (hc : commutingShift h = 0) (fit : NewtonRadialExit F e A S B z t) :
    NewtonOrdinaryFit w e S z h t := by
  let y := e.flow (energyData c z) t
  have hy : X 6 y := (he.solves.2 t (abs_le.mp (ht.trans he.horizon.2.le))).2.1 6
  have hGood : Canonical.GoodFamily e ((fun a : Label => [(a, (0 : ℝ))]) '' {z}) := by
    rw [image_singleton]
    exact he.singleton 0 (by simpa only [abs_zero] using he.horizon.1)
  have hEntry := newton_unplaced_launch hF w e A S B hx hp hl {z} isCompact_singleton hGood 1
  obtain ⟨ε, hε, hGaps⟩ := newton_exit_gap hF w e A S B hx hp
  have hGap := hGaps {(z, t)} (by rw [image_singleton]; exact he.singleton t ht)
  have hη : 0 < (c.length^2)⁻¹ :=
    inv_pos.mpr (pow_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) 2)
  obtain ⟨M, hM, hWeight⟩ := newton_exit_weights A
    (add_nonneg (xNorm_nonneg 6 y) zero_le_one)
  obtain ⟨K, hK, hPlace⟩ := newton_exit_placement c S (newtonPlacement F) hη hM hl
  obtain ⟨P, hP, hPhase⟩ := newton_exit_phase A h hc
  intro ζ hζ
  let δ := min ε (min 1 (ζ / (K + P + 3)))
  have hδ : 0 < δ := lt_min hε (lt_min zero_lt_one (by positivity))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ^2 ≤ δ := pow_le_of_le_one hδ.le hδ₁ (by decide)
  have hBudget : δ * (K + P + 3) ≤ ζ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hKδ := mul_nonneg hK.le hδ.le
  have hPδ := mul_nonneg hP hδ.le
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop δ⁻¹,
    hEntry, hGap, fit δ hδ] with L hL hLarge hLaunch hBound hFit
  obtain ⟨Y, v, q, hY, hAmp, hClose, hg, hq, hWait⟩ := hFit hL
  let f := responseLargeKickCenterLabel A hL (toAmp c Y)
  have hf : Amplitude f := amplitude_add hAmp (amplitude_smul _ (config_valid _))
  have hLδ : 1 ≤ L * δ := (inv_le_iff_one_le_mul₀ hδ).mp hLarge
  have hEntryL := hLaunch z rfl
  rw [pow_one] at hEntryL
  obtain ⟨hv, hError⟩ := newton_exit_transport hF w A S B hL hδ₁ hq
    (hEntryL.trans ((inv_le_iff_one_le_mul₀ hL).mpr (by rwa [mul_comm]))) hWait
  have hBall : xNorm 6 Y ≤ xNorm 6 y + 1 := by
    have hSum := xNorm_add_le hy (x_sub hY hy)
    rw [add_sub_cancel] at hSum
    exact hSum.trans (add_le_add le_rfl (hClose.trans (hδ₂.trans hδ₁)))
  obtain ⟨h₁, h₂, hw⟩ := hWeight hY hAmp hBall hL
  have hBelow := hBound hL (z, t) rfl Y hY hAmp (hClose.trans (pow_le_pow_left₀ hδ.le hδε 2))
  have hExit := hPlace hδ hδ₁ hLδ hf h₁ h₂ hw hBelow hv hg
  obtain ⟨u, hu, huN⟩ := hg
  refine ⟨f, v, u, q, hf, hq, hu, ?_, ?_, ?_⟩
  · exact huN.trans (mul_le_mul_of_nonneg_left (hδ₂.trans
      (by linarith only [hBudget, hKδ, hPδ, hδ])) hL.le)
  · refine (hPhase hy hY hAmp hL).trans
      ((mul_le_mul_of_nonneg_left (hClose.trans hδ₂) hP).trans ?_)
    linarith only [hBudget, hKδ, hδ]
  · refine hError.trans ((add_le_add le_rfl hExit).trans ?_)
    linarith only [hBudget, hPδ, hδ]

/-- Use the short entrance at each positive strength and date. The
seven radial comparisons are independent of the measuring probe. -/
theorem newton_low_fit_of_radial_exit {T : History → Tangent} {ρ : ℝ}
    (fit : NewtonTrialFits e T ρ (fun z _ => NewtonRadialExit F e A S B z)) :
    NewtonTrialFits e T ρ (NewtonLowEnergyFit w e S) := by
  intro p q f E hCal
  filter_upwards [fit p q f E hCal] with y hy ha ht z h hz he
  exact (newton_ordinary_fit_of_radial_exit hF w e A S B hx hp hl he
    (by rw [abs_of_pos ht]) hz.commuting (hy ha ht z h hz he)).toLowEnergyFit

end QG.Scalar.Laboratory
