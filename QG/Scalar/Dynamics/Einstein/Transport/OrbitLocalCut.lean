import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.Transport.OrbitVisible
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLowerBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInteriorCut

/-! The interior and local laboratory cuts on unit-strength orbit entries. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {W : Windows} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {x : ℕ → Amp}

/-- Allow room for two whole local blocks, including their different
lower frequency gaps. Global columns use the same cuts before the grid. -/
theorem orbit_interior_cut (h : BroadInputs (base c) L R D v)
    (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) (hLarge : BroadFrequencyLarge W L x)
    {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let e := l*xNorm 0 (toEnergy c (x n))^2
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) (l^α/l) (l^α*R n/l) z ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ Icc (e-l^(9/10:ℝ)) (e+l^(9/10:ℝ)) ∧
          (∀ i, c.hbar*‖k i‖ ≤ l^(-(57/100):ℝ)) ∧
          (∑ i, if c.hbar*‖k i‖ < l^(-(18/10):ℝ) then c.hbar*‖k i‖ else 0) ≤ 2*l^(9/10:ℝ) ∧
          128*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 := by
  have hp' := add_pos hp one_pos
  filter_upwards [orbit_visible_margin hL (orbit_entry_labels W hL hx).2.1 h hα hα hp',
    orbit_lower_band hLarge hL hx (K := 128) (by norm_num) h hp',hL.eventually_ge_atTop 3]
    with n hA hB hl
  intro l u e
  obtain ⟨a,ha,haNorm,haCap,haSupp⟩ := hA
  obtain ⟨w,hw,hwSupp⟩ := hB
  obtain ⟨P,hP⟩ := broad_wave_frequency c (128*(W.stage (l^5):ℝ)^(-(23/32):ℝ))
  obtain ⟨hc,hNorm,hSupp⟩ := hP.join ha hw hwSupp
  have hD := (norm_nonneg _).trans haNorm
  have hl₀ : 0 < l := (by norm_num : (0:ℝ) < 3).trans_le hl
  refine ⟨P a,hc.trans ?_,hNorm.trans haNorm,broad_support_cap c ?_ haCap,?_⟩
  · calc
      _ = 3*(l^(-(p+1))*D n) := by dsimp only [l]; ring
      _ ≤ l*(l^(-(p+1))*D n) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [← mul_assoc,mul_comm l,← Real.rpow_add_one hl₀.ne',
        show -(p+1)+1 = -p by ring]
  · exact fun m => (hSupp m).mono fun _ hk hne => (hk hne).2
  · intro m
    filter_upwards [haSupp m,hSupp m] with k ha' hs hne
    obtain ⟨hEnergy,hLeg,hLow⟩ := ha' (hs hne).2
    exact ⟨hEnergy,hLeg,hLow,(hs hne).1⟩

theorem orbit_local_cut (h : BroadInputs (base c) L R D v)
    (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) (hLarge : BroadFrequencyLarge W L x)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let d := l*xNorm 0 (toEnergy c (x n))^2
      l^(99/100:ℝ) ≤ d →
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadLocalCut c W l d (R n) (1/1000) (18/10) (1/8) (d/16000) 128 z := by
  filter_upwards [orbit_interior_cut h hL hx hLarge (α := 1/1000) (by norm_num) hp,
    hL.eventually broad_interior_width, hL.eventually_ge_atTop 1] with n hc hw hl
  intro l u d hd
  have hWidth := hw hd
  obtain ⟨z,hz,hNorm,hHigh,hSupp⟩ := hc
  refine ⟨z,hz,hNorm,fun m => ?_⟩
  filter_upwards [hSupp m,hHigh m] with k hS hA hne
  obtain ⟨he,_,hir,hs⟩ := hS hne
  refine ⟨?_,hs,?_,hir.trans hWidth⟩
  · change d-(1/8)*(d/1000) ≤ (freeTotal c.hbar k).1 ∧
      (freeTotal c.hbar k).1 ≤ d+(1/8)*(d/1000)
    constructor <;> linarith only [he.1,he.2,hWidth,
      Real.rpow_nonneg (zero_le_one.trans hl) (9/10:ℝ)]
  · rw [div_mul_eq_mul_div]
    by_contra hBad
    apply hne
    funext σ
    exact not_ne_iff.mp fun hσ => hBad (hA σ hσ)

end QG.Scalar.Dynamics.Einstein
