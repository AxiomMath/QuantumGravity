import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointSandwich
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadCubicControl
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadLineControl
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJointTranslation
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointProduct
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetSandwich

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

private theorem broad_retained_middle (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hp : BroadPrices w L y) (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n ^ 32)
    {V Q : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧
      ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadLine c (newtonCubicVelocity C w (i n) hl hf) (V n) ∧
          BroadKernel C w (i n) hl hf (Q n)) :
    let α n := newtonCubicScalar C w (i n) (L n) (toAmp c (y n)) / L n ^ 2
    let W n := newtonCubicLine c (L n) (V n)
    ∃ T : ℕ → EndJ, subpower atTop L α 0 ∧ BroadControlled Jc L W ∧
      BroadControlled Jc L Q ∧ BroadControlled Jc L T ∧
      BroadJointCubic C w i L y (fun n => newtonCubicNormal (L n) (α n) (W n) (Q n) (T n)) := by
  intro α W
  obtain ⟨hα, hW⟩ := broad_line_control C w hL hp hi
    (h.mono fun _ ⟨_, hl, hf, hV, _⟩ => ⟨hl, hf, hV⟩)
  obtain ⟨hQ, T, hT, hPure⟩ := broad_cubic_control C w hL hp hi
    (h.mono fun _ ⟨hy, hl, hf, _, hQ⟩ => ⟨hy, hl, hf, hQ⟩)
  let G (n : ℕ) : EndJ := (α n : ℂ) • 1
  have hG : BroadControlled Jc L G := by
    apply (BroadControlled.one Jc L).smul hL
    intro p hp'
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_abs] using hα p hp'
  refine ⟨fun n => (L n : ℂ) • T n, hα, hW, hQ, hT, ⟨?_, ?_⟩⟩
  · apply (((hG.add (hW.inv_scale hL 1)).add (hQ.inv_scale hL 2)).add
      (hT.inv_scale hL 3)).congr
    filter_upwards [hL.eventually_gt_atTop (0 : ℝ)] with n hLn
    have hInv : (L n : ℂ)⁻¹ * (L n : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hLn.ne')
    have hInv₁ : ((L n : ℂ)⁻¹) ^ 2 * (L n : ℂ) = (L n : ℂ)⁻¹ := by
      rw [pow_two, mul_assoc, hInv, mul_one]
    have hInv₂ : ((L n : ℂ)⁻¹) ^ 2 * (L n : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, hInv, one_pow]
    simp only [G, newtonCubicNormal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      smul_add, smul_smul, ← mul_assoc, hInv₁, hInv₂, pow_one, one_mul, ← pow_succ]
    rfl
  · filter_upwards [h, hPure] with n hn hPuren
    obtain ⟨hy, hl, hf, hV, hQn⟩ := hn
    obtain ⟨_, hTn⟩ := hPuren
    intro v
    exact broad_joint_translation hy hV hQn hTn v

private theorem broad_retained_sandwich_column {L : ℕ → ℝ} {P M Y : ℕ → EndJ} {F : ℕ → EndE}
    (hError : BroadControlled Jc L (fun n => (L n : ℂ) • (P n * M n * P n - Y n)))
    (hRestrict : ∀ᶠ n in atTop, BroadRestriction c (Y n) (F n))
    (v : ℕ → CoreJ) (hv : Einstein.JointColumn Jc L (fun n => (v n).1)) :
    Einstein.JointColumn Jc L (fun n => (L n : ℂ) • (((P n * M n * P n) (v n)).1 -
      (F n (newtonJointToFree completedSectors c (v n))).1)) := by
  intro m p hp
  obtain ⟨K, hK, hBound⟩ := hError v hv m p hp
  refine ⟨K, hK, ?_⟩
  filter_upwards [hBound, hRestrict] with n hBoundn hFn
  simpa only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, LinearMap.sub_apply,
    Submodule.coe_sub, hFn (v n)] using hBoundn

/-- The identity multiplier on a low shell leaves the same contracted row,
with the scaled pure cubic remainder controlled on joint columns. -/
theorem broad_low_sandwich (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hp : BroadPrices w L y) (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n ^ 32)
    {V Q : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧
      ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadLine c (newtonCubicVelocity C w (i n) hl hf) (V n) ∧
          BroadKernel C w (i n) hl hf (Q n))
    {F : ℕ → EndE}
    (hf : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (ha : Amplitude (toAmp c (y n))),
      BroadLowRow C w (i n) hl ha (F n)) :
    ∃ M : ℕ → EndJ, BroadJointCubic C w i L y M ∧ BroadJointSandwich c L y (fun _ => 1) M F := by
  obtain ⟨T, _, _, _, hT, hM⟩ := broad_retained_middle C w hL hp hi h
  let α n := newtonCubicScalar C w (i n) (L n) (toAmp c (y n)) / L n ^ 2
  let W n := newtonCubicLine c (L n) (V n)
  let M n := newtonCubicNormal (L n) (α n) (W n) (Q n) (T n)
  let Y n := broadContracted (L n) (α n) (W n) (Q n)
  have hError : BroadControlled Jc L (fun n => (L n : ℂ) • ((1 : EndJ) * M n * 1 - Y n)) := by
    apply hT.congr
    filter_upwards [hL.eventually_gt_atTop (0 : ℝ)] with n hLn
    have hInv : (L n : ℂ) * (L n : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hLn.ne')
    simp only [one_mul, mul_one, M, Y, newtonCubicNormal, broadContracted, add_sub_cancel_left,
      smul_smul, Complex.ofReal_inv, hInv, one_smul]
  have hRestrict : ∀ᶠ n in atTop, BroadRestriction c (Y n) (F n) := by
    filter_upwards [h, hf] with n hn hFn
    obtain ⟨_, hl, ha, hV, hQ⟩ := hn
    obtain ⟨_, _, hF⟩ := hFn
    exact hF.restrict hV hQ
  refine ⟨M, hM, ?_⟩
  intro k hk
  refine ⟨fun _ => 1, BroadControlled.one Jc L, ?_,
    broad_retained_sandwich_column hError hRestrict⟩
  intro v hv
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hLn
  let U := pulseLabFrame (Scattering.RadialRegistration.base c) completedSectors
    (L n) (L n • toAmp c (y n))
  change ‖U (v n).1 - U (v n).1‖ ≤ _
  rw [sub_self, norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans hLn) _

/-- The ordered smooth profiles on a near shell give an arbitrary-order
multiplier approximation and the prescribed free-core Taylor row. -/
theorem broad_near_sandwich (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hp : BroadPrices w L y) (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n ^ 32)
    {V Q : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧
      ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadLine c (newtonCubicVelocity C w (i n) hl hf) (V n) ∧
          BroadKernel C w (i n) hl hf (Q n))
    {F : ℕ → EndE} {d : ℕ → ℝ} {δ a : ℝ} {A R B S : ℕ → EndJ}
    (hδ : 0 < δ) (ha : 0 < a)
    (hR : ∀ᶠ n in atTop, BroadCharge c (L n) (d n) (1 / idealColourCutRadius w (i n))
      (toAmp c (y n)) (A n) (R n))
    (hS : ∀ᶠ n in atTop, BroadCharge c (L n) (d n)
      ((w.J (i n)) ^ 32 / idealColourCutRadius w (i n)) (toAmp c (y n)) (B n) (S n))
    (hf : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hb : Amplitude (toAmp c (y n))),
      BroadTaylorRow C w (i n) δ a (d n) hl hb (F n)) :
    ∃ M : ℕ → EndJ, BroadJointCubic C w i L y M ∧ BroadJointSandwich c L y
      (fun n => newtonGlobalSmooth c δ a (d n) (idealColourCutRadius w (i n)) (w.J (i n))) M F := by
  obtain ⟨T, hα, hW, hQ, hT, hM⟩ := broad_retained_middle C w hL hp hi h
  let α n := newtonCubicScalar C w (i n) (L n) (toAmp c (y n)) / L n ^ 2
  let W n := newtonCubicLine c (L n) (V n)
  let M n := newtonCubicNormal (L n) (α n) (W n) (Q n) (T n)
  let s n := idealColourCutRadius w (i n)
  let j n := w.J (i n)
  let χ n := newtonColourLogFactor δ a (j n)
  let ψ n := newtonColourAffineFactor δ (j n)
  let x n := newtonProfileCentre c (L n) (d n) (1 / s n) (toAmp c (y n))
  let z n := newtonProfileCentre c (L n) (d n) (j n ^ 32 / s n) (toAmp c (y n))
  let φ n := χ n (x n) * ψ n (z n)
  let B₁ n := broadProfileFirst (χ n) (ψ n) (x n) (z n) (R n) (S n)
  let B₂ n := broadProfileSecond (χ n) (ψ n) (x n) (z n) (A n) (R n) (B n) (S n)
  let Y n := broadTaylor (L n) (φ n) (α n) (B₁ n) (B₂ n) (W n) (Q n)
  have hy : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n)) :=
    h.mono fun _ ⟨hy, _, hf, _, _⟩ => ⟨hy, hf⟩
  have hRestrict : ∀ᶠ n in atTop, BroadRestriction c (Y n) (F n) := by
    filter_upwards [h, hR, hS, hf] with n hn hRn hSn hFn
    obtain ⟨_, hl, hb, hV, hQn⟩ := hn
    obtain ⟨_, _, hF⟩ := hFn
    exact hF.restrict hRn hSn hV hQn
  refine ⟨M, hM, ?_⟩
  intro k hk
  obtain ⟨P, hJet, hProfile⟩ := broad_joint_product hL hp hy hi hδ ha hR hS k hk
  have hJet' : BroadJet Jc L P (fun n => (φ n : ℂ) • 1) B₁ B₂ := hJet
  refine ⟨P, hJet'.controlled hL, hProfile, ?_⟩
  exact broad_retained_sandwich_column (hJet'.sandwich hL hα hW hQ hT) hRestrict

end QG.Scalar.Dynamics.Radiation
