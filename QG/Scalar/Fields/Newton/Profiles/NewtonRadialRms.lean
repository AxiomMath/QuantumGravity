import QG.Scalar.Fields.Newton.Profiles.NewtonExitSquareRate
import QG.Scalar.Fields.Newton.Profiles.NewtonTerminal
import QG.Scalar.Laboratory.NewtonRadialExit

/-! The terminal ordinary RMS bound from a quantitative radial exit fit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (ShortSignedEntrance)
open QG.Scalar.Laboratory (newton_exit_gap newton_exit_phase newton_exit_transport)

set_option autoImplicit false

/-- A phase-free radial fit at one signed date gives the terminal RMS bound
for a commuting probe on the actual waited launch. -/
theorem newton_radial_rms {c : Constants} {x : Realized c} {F : Factors x}
    (hF : Assigned x F) (ho : QG.Scalar.Integration.RegisteredCutOrders x)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    {z h : Label} {t : ℝ} {T : History → Tangent} {ρ τ : ℝ}
    (he : ShortSignedEntrance e T z ρ τ) (ht : |t| ≤ τ) (hc : commutingShift h = 0)
    (fit : ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∃ (Y : Amp) (v : x.H.E),
        X 6 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - e.flow (energyData c z) t) ≤ δ ∧
        (S.fock c.hbar).energy.graphBound 4 v (L^(1/4 : ℝ)) ∧
        (let f := responseLargeKickCenterLabel A hL (toAmp c Y)
         Amplitude (weightAmp (labelWeight 6) f) ∧
           normAmp (weightAmp (labelWeight 6) f) ≤ L^(1/4 : ℝ)) ∧
        ‖x.F.free (L*t) (F.radial (newtonParticleEntry F A S B L z S.vac)) -
          F.radial (newtonRegularFrame F A S hL (toAmp c Y) v)‖ ≤ L^(-29/32 : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      rms (w.Φ (responseProbe L (amplitude c.hbar h)))
        (x.wait (L*t) (launch w z L))
        (ell c (amplitude c.hbar h) (e.flow (energyData c z) t)) ε := by
  let y := e.flow (energyData c z) t
  have hy : X 6 y := (he.solves.2 t (abs_le.mp (ht.trans he.horizon.2.le))).2.1 6
  have hGood : Canonical.GoodFamily e ((fun a : Label => [(a, (0 : ℝ))]) '' {z}) := by
    rw [image_singleton]
    exact he.singleton 0 (by simpa only [abs_zero] using he.horizon.1)
  have hEntry := newton_unplaced_launch hF w e A S B hx hp hl {z} isCompact_singleton hGood 1
  obtain ⟨r, hr, hGaps⟩ := newton_exit_gap hF w e A S B hx hp
  have hGap := hGaps {(z, t)} (by rw [image_singleton]; exact he.singleton t ht)
  have hLength : 0 < (c.length^2)⁻¹ :=
    inv_pos.mpr (pow_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) 2)
  have hPlace := newton_exit_square_rate c S (newtonPlacement F) hLength hl
  obtain ⟨P, hP, hPhase⟩ := newton_exit_phase A h hc
  intro ε hε
  let M := |ell c (amplitude c.hbar h) y|
  refine (newton_terminal_rms_of_leading hF ho w e A S B hx (z := z) hc {t} M
    (by rintro _ rfl; exact le_rfl) ?_ ε hε).mono fun _ hRms => hRms t rfl
  intro η hη
  let δ := min (r^2) (η / (P+1))
  have hδ : 0 < δ := lt_min (sq_pos_of_pos hr) (div_pos hη (by positivity))
  have hBudget : P * δ ≤ η := by
    calc
      _ ≤ δ * (P+1) := by nlinarith only [hδ.le]
      _ ≤ η := (le_div_iff₀ (by positivity : 0 < P+1)).mp (min_le_right _ _)
  have hGraphScale := (tendsto_rpow_atTop (by norm_num : 0 < (3/4 : ℝ))).eventually_ge_atTop η⁻¹
  have hAbsorb := (tendsto_rpow_atTop (by norm_num : 0 < (1/32 : ℝ))).eventually_ge_atTop 3
  filter_upwards [eventually_ge_atTop (1 : ℝ), hEntry, hGap, hPlace, fit δ hδ, hGraphScale, hAbsorb]
    with L hL₁ hLaunch hBelow hPlace hFit hLarge hAbsorb
  intro s hs
  have hsEq : s = t := mem_singleton_iff.mp hs
  subst s
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨Y, v, hY, hAmp, hClose, hv, hLabel, hWait⟩ := hFit hL
  let f := responseLargeKickCenterLabel A hL (toAmp c Y)
  let u := S.scaling L (S.displacement (L • f) v)
  have hf : Amplitude f := amplitude_add hAmp (amplitude_smul _ (config_valid _))
  have hLabel' : Amplitude (weightAmp (labelWeight 6) f) ∧
      normAmp (weightAmp (labelWeight 6) f) ≤ L^(1/4 : ℝ) := hLabel
  have hCentre := hBelow hL (z, t) rfl Y hY hAmp (hClose.trans (min_le_left _ _))
  have hExit : ‖newtonPlacement F u - u‖ ≤ L^(-15/16 : ℝ) :=
    hPlace hL hf hLabel'.1 hLabel'.2 hCentre hv
  have hLaunch' : ‖launch w z L - newtonUnplaced F A S B L z S.vac‖ ≤ L^(-29/32 : ℝ) := by
    refine (hLaunch z rfl).trans ?_
    rw [pow_one, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hTransport := (newton_exit_transport hF w A S B (z := z) (t := t) hL
    (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by norm_num : (-29/32 : ℝ) ≤ 0))
    (Y := Y) (v := v) (q := 1) norm_one hLaunch' (by simpa only [one_smul] using hWait)).2
  obtain ⟨v₄, hv₄, hv₄Norm⟩ := hv
  obtain ⟨v₁, hv₁, hv₁Norm⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1 : ℝ) ≤ 4) hv₄
  have hGraphPrice : L^(1/4 : ℝ) ≤ L * η := by
    calc
      _ = L^(1/4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ L^(1/4 : ℝ) * (L^(3/4 : ℝ) * η) := mul_le_mul_of_nonneg_left
        ((inv_le_iff_one_le_mul₀ hη).mp hLarge) (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hL, show (1/4 : ℝ) + 3/4 = 1 by norm_num,
        Real.rpow_one]
  refine ⟨f, v, v₁, 1, hf, norm_one, hv₁, hv₁Norm.trans (hv₄Norm.trans hGraphPrice), ?_, ?_⟩
  · exact (hPhase hy hY hAmp hL).trans ((mul_le_mul_of_nonneg_left hClose hP).trans hBudget)
  · change ‖x.wait (L*t) (launch w z L) - (1 : ℂ) • x.J u‖ ≤ L^(-7/8 : ℝ)
    calc
      _ ≤ 2 * L^(-29/32 : ℝ) + ‖newtonPlacement F u - u‖ := hTransport
      _ ≤ 2 * L^(-29/32 : ℝ) + L^(-15/16 : ℝ) := add_le_add le_rfl hExit
      _ ≤ 2 * L^(-29/32 : ℝ) + L^(-29/32 : ℝ) :=
        add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
      _ = 3 * L^(-29/32 : ℝ) := by ring
      _ ≤ L^(1/32 : ℝ) * L^(-29/32 : ℝ) :=
        mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
