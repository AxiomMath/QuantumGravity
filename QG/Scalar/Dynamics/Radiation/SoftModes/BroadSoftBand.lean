import QG.Scalar.Dynamics.Radiation.ThinShells.BroadGridMiddle
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPositionScale
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadBodyBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadVisibleMiddle
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadGridInput

/-! One laboratory column for the guard and carrier comparisons. -/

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

/-- Before a single dated term. The lower and upper tests leave room
for the measured transfers, without an infrared number bound. -/
def BroadSoftBand (c : Constants) (W : Windows) (l d : ℝ) (v : completedHilbert.E) : Prop :=
  ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
    (freeTotal c.hbar k).1 ∈ newtonColourBand d 3 ∧
    (∀ i, c.hbar*‖k i‖ ≤ l^(-(53/100):ℝ)) ∧
    (∑ i, if c.hbar*‖k i‖ < (l^2)⁻¹ then c.hbar*‖k i‖ else 0) ≤ d/100 ∧
    8*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2

theorem BroadSoftBand.restrict {l d : ℝ} {v w : completedHilbert.E}
    (h : BroadSoftBand c W l d v)
    (hw : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      completedSectors.wave m v k ≠ 0) : BroadSoftBand c W l d w := by
  intro m
  filter_upwards [h m,hw m] with k hV hW hne
  exact hV (hW hne)

private theorem broad_grid_margin_band :
    ∀ᶠ l : ℝ in atTop, ∀ {d e : ℝ}, l^(99/100:ℝ)/4 ≤ d → |e-d| ≤ d/4000 →
      Icc (e-l^(9/10:ℝ)) (e+l^(9/10:ℝ)) ⊆ newtonColourBand d 3 ∧
        2*l^(9/10:ℝ) ≤ d/100 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/100)).eventually_ge_atTop 4000]
    with l hl hf
  intro d e hd he
  have hl₀ := zero_lt_one.trans_le hl
  have h : 4000*l^(9/10:ℝ) ≤ d*4 := calc
    _ ≤ l^(9/100:ℝ) * l^(9/10:ℝ) :=
      mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hl₀.le _)
    _ = l^(99/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ d*4 := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp hd
  have h₀ := Real.rpow_nonneg hl₀.le (9/10:ℝ)
  refine ⟨?_,by linarith only [h,h₀]⟩
  intro x hx
  obtain ⟨ha,hb⟩ := abs_le.mp he
  change d-3*(d/1000) ≤ x ∧ x ≤ d+3*(d/1000)
  constructor <;> linarith only [hx.1,hx.2,ha,hb,h,h₀]

/-- One approximation before the choices of central energy, dyad,
colour, and occupation cut. -/
theorem BroadInputs.soft_band {L b R D : ℕ → ℝ} {x : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (h : BroadInputs (base c) L R D v)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (Ec : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let e := l*xNorm 0 (toEnergy c (x n))^2
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R n/l) z ∧
        ∀ d : ℝ, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l → |e-d| ≤ d/4000 →
          BroadSoftBand c W l d z ∧ BroadGrid c W Ec l d z := by
  have hp' := add_pos hp zero_lt_one
  filter_upwards [hL.eventually_ge_atTop 4,hL.eventually broad_grid_margin_band,
    hL.eventually (broad_grid_scale c 0),h.visible_column hL (hx.labels hL hb W).1 hp',
    hLarge.lower_band hL hb hx (K := 8) (by norm_num) h hp',
    h.grid_input hL hb hx hW hLarge Ec hp'] with n hl margin scale col sq grid
  intro l u e
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 4).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  obtain ⟨a,ha,haNorm,haHigh,haSupp⟩ := col
  obtain ⟨w,hw,hwSupp⟩ := sq
  obtain ⟨P,hP⟩ := broad_wave_frequency c (8*(W.stage (l^5):ℝ)^(-(23/32):ℝ))
  obtain ⟨hPa,hPNorm,hPSupp⟩ := hP.join ha hw hwSupp
  obtain ⟨I,z,hI,hz,_,hg,hTest⟩ := grid
  let t := l*(e/c.mass)/8
  obtain ⟨q,hqNorm,hqClose,hqSupp⟩ := broad_grid_join c l t I hI u (P a) z hg
  have hD := (norm_nonneg _).trans haNorm
  have hqa (m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m q k ≠ 0 →
      completedSectors.wave m a k ≠ 0 := by
    filter_upwards [hqSupp m,hPSupp m] with k hq hp hne
    exact (hp (hq hne).2).2
  refine ⟨q,hqClose.trans ((add_le_add hz hPa).trans ?_),hqNorm.trans (hPNorm.trans haNorm),
    broad_support_cap c hqa haHigh,?_⟩
  · calc
      _ = 4*(l^(-(p+1))*D n) := by dsimp only [l]; ring
      _ ≤ l*(l^(-(p+1))*D n) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [← mul_assoc,mul_comm l,← Real.rpow_add_one hl₀.ne',
        show -(p+1)+1 = -p by ring]
  intro d hd hd' he
  obtain ⟨hBand,hHidden⟩ := margin hd he
  obtain ⟨_,hSlack,hRange⟩ := scale (e := e) hd hd'
    (by linarith only [he,abs_nonneg (e-d)])
  refine ⟨?_,hl₀,t,I,hSlack,hI,?_,?_⟩
  · intro m
    filter_upwards [hqSupp m,hPSupp m,haSupp m] with k hq hPa ha hne
    obtain ⟨hs,ha'⟩ := hPa (hq hne).2
    obtain ⟨hen,hleg,hinv⟩ := ha ha'
    exact ⟨hBand hen, fun i => (hleg i).trans
      (Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)),hinv.trans hHidden,hs⟩
  · intro m k hk
    exact hTest m k (hRange _ hk).1 (hRange _ hk).2
  · intro m
    exact (hqSupp m).mono fun _ hk hne => (hk hne).1

end QG.Scalar.Dynamics.Radiation
