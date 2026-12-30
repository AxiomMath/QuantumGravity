import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInteriorCut

/-! A fixed grid and the interior support along a moving colour. -/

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

private theorem broad_inside_grid (c : Constants) {l e d : ℝ} (hl : 0 < l)
    (hd : 0 ≤ d) (h : |e-d| ≤ d/4000) :
    let t := l*(e/c.mass)/8
    t ≤ broadGridLevel c l d ∧ 7*broadGridLevel c l d/4 ≤ 71*t/40 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  intro t
  change l*(e/c.mass)/8 ≤ l*((d+d/4000)/c.mass)/8 ∧
    7*(l*((d+d/4000)/c.mass)/8)/4 ≤ 71*(l*(e/c.mass)/8)/40
  constructor
  · gcongr
    linarith
  · have hMargin : 7*(d+d/4000) ≤ (71/10:ℝ)*e := by
      linarith only [h₁, hd]
    calc
      _ = (l/(32*c.mass))*(7*(d+d/4000)) := by ring
      _ ≤ (l/(32*c.mass))*((71/10)*e) := mul_le_mul_of_nonneg_left hMargin (by positivity)
      _ = _ := by ring

private theorem broad_inside_hidden (c : Constants) {l : ℝ} (hl : 1 ≤ l) {m : ℕ} (k : Shell m) :
    (∑ i, if c.hbar*‖k i‖ < l^(-(19/10):ℝ) then c.hbar*‖k i‖ else 0) ≤
      ∑ i, if c.hbar*‖k i‖ < l^(-(18/10):ℝ) then c.hbar*‖k i‖ else 0 := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hCut := Real.rpow_le_rpow_of_exponent_le hl (by norm_num : -(19/10:ℝ) ≤ -(18/10))
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj (hi.trans_le hCut)).elim
  · exact mul_nonneg c.quantum.le (norm_nonneg _)
  · exact le_rfl

/-- Grid and occupation tests with one family of windows fixed by l.
The reference energy may be chosen anywhere in the common drift margin. -/
theorem BroadInputs.global_cut {L b R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {x : ℕ → Amp}
    (h : BroadInputs (base c) L R D v)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (Ec : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let e := l*xNorm 0 (toEnergy c (x n))^2
      let I := broadGridWindows l
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R n/l) z ∧
        ∀ d : ℝ, l^(99/100:ℝ) ≤ d → d ≤ l → |e-d| ≤ d/4000 →
          BroadWindowTest c W Ec l d true I ∧ BroadInside c W l d I z := by
  have hp' := add_pos hp one_pos
  filter_upwards [h.interior_cut hL hb hx hLarge (α := 1/100) (by norm_num) hp',
    h.fixed_grid hL hb hx hW hLarge Ec hp', hL.eventually broad_interior_width,
    hL.eventually (broad_grid_scale c 0), hL.eventually_ge_atTop 2]
    with n cut grid width scale hl
  intro l u e I
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  obtain ⟨a,ha,hNorm,hCap,hSupp⟩ := cut
  obtain ⟨w,hI,hw,_,hGrid,hTest⟩ := grid
  let t := l*(e/c.mass)/8
  obtain ⟨z,hz,hc,hs⟩ := broad_grid_join c l t I hI u a w hGrid
  have hD := (norm_nonneg _).trans hNorm
  refine ⟨z,hc.trans ((add_le_add hw ha).trans ?_),hz.trans hNorm,
    broad_support_cap c (fun m => (hs m).mono fun _ hk hne => (hk hne).2) hCap,?_⟩
  · calc
      _ = 2*(l^(-(p+1))*D n) := (two_mul _).symm
      _ ≤ l*(l^(-(p+1))*D n) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [← mul_assoc,mul_comm l,← Real.rpow_add_one hl₀.ne',
        show -(p+1)+1 = -p by ring]
  intro d hd hd' he
  have hd₀ := (Real.rpow_pos_of_pos hl₀ (99/100:ℝ)).trans_le hd
  have hWidth := width hd
  obtain ⟨hLevel,hSlack⟩ := broad_inside_grid c hl₀ hd₀.le he
  obtain ⟨_,_,hRange⟩ := scale (e := e) (d := d) (by linarith only [hd,hd₀])
    (by linarith only [hl₀,hd']) (by linarith only [hd₀,he])
  refine ⟨⟨hI,by simp,?_⟩,?_⟩
  · intro _ m k hk hBound
    exact hTest m k (hRange _ hk).1 (hRange _ hk).2 (fun V hV => (hBound V hV).trans hSlack)
  · intro m
    filter_upwards [hs m,hSupp m] with k hk hA hne
    obtain ⟨hT,hNZ⟩ := hk hne
    obtain ⟨hE,hLeg,hLow,hSq⟩ := hA hNZ
    refine ⟨?_,fun i => (hLeg i).trans
      (Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)),
      (broad_inside_hidden c hl₁ k).trans (hLow.trans ?_),?_,fun V hV => (hT V hV).trans hLevel⟩
    · change d-(1/2)*(d/1000) ≤ (freeTotal c.hbar k).1 ∧
        (freeTotal c.hbar k).1 ≤ d+(1/2)*(d/1000)
      obtain ⟨h₁,h₂⟩ := abs_le.mp he
      constructor <;> linarith only [h₁,h₂,hWidth,hE.1,hE.2,hd₀]
    · linarith only [hWidth,hd₀]
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num : (32:ℝ) ≤ 128)
        (by positivity)) hSq

end QG.Scalar.Dynamics.Radiation
