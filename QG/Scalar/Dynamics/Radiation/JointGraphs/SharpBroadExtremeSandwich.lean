import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointSandwich
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetAlgebra
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadPairBounds
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadExtremeControl
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJointTranslation
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadPureBounds

/-! Exact joint-core translation of a shell above the retained radius range. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- An unmasked extreme shell realizes the exact translated cubic and has
a controlled sandwich with zero retained contact. -/
theorem broad_extreme_sandwich (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hi : ∀ᶠ n in atTop, L n^32 ≤ idealColourCutRadius w (i n))
    (hℓ : subpower atTop L (fun n => wickVertexDyadicStageLength (w.J (i n))) 0)
    (hd : ∀ᶠ n in atTop, normAmp (idealColourLocalCenter w (i n) (dilate (L n) (L n • toAmp c (y n)))) ≤
      L n^2/Real.sqrt (idealColourCutRadius w (i n))) {V Q : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLine c (newtonCubicVelocity C w (i n) hl hf) (V n) ∧ BroadKernel C w (i n) hl hf (Q n)) :
    ∃ A : ℕ → EndJ, BroadJointCubic C w i L y A ∧ BroadJointSandwich c L y (fun _ => 1) A (fun _ => 0) := by
  classical
  have hLarge := hL.eventually_ge_atTop (1:ℝ)
  obtain ⟨hScalar,hLine⟩ := broad_extreme_line C w hL hi hℓ hd <| h.mono fun _ hn => by
    obtain ⟨_,hl,hf,hV,_⟩ := hn
    exact ⟨hl,hf,hV⟩
  have hPair := broad_extreme_pair C w hL hi hℓ hd <| h.mono fun _ hn => by
    obtain ⟨hy,hl,hf,_,hQ⟩ := hn
    exact ⟨hy,hl,hf,hQ⟩
  obtain ⟨K,_,hPure⟩ := broad_pure_bounds C w
  let T (n : ℕ) : EndJ := if hl : 1 ≤ L n then (hPure hl (i n)).choose else 0
  have hT {n : ℕ} (hl : 1 ≤ L n) : T n = (hPure hl (i n)).choose := dite_eq_left hl
  have hPureT : BroadControlled Jc L (fun n => (L n:ℂ) • T n) := by
    apply BroadControlled.of_bounds hL
    intro m
    refine ⟨m+6,fun n => K m*(wickVertexDyadicStageLength (w.J (i n)))^(m+123),
      broad_subpower_price hL hℓ (K m) (m+123),?_⟩
    filter_upwards [hLarge] with n hl
    rw [hT hl]
    exact (hPure hl (i n)).choose_spec.2 m
  let α n := newtonCubicScalar C w (i n) (L n) (toAmp c (y n))
  let A n := newtonCubicNormal (L n) (α n/(L n)^2) (newtonCubicLine c (L n) (V n)) (Q n)
    ((L n:ℂ) • T n)
  have hScalarNorm : subpower atTop L (fun n => ‖((L n*α n:ℝ):ℂ)‖) 0 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, subpower, abs_abs, α] using hScalar
  have hScaled : BroadControlled Jc L (fun n => (L n:ℂ) • A n) := by
    have hConst := (BroadControlled.one Jc L).smul hL hScalarNorm
    apply (((hConst.add hLine).add hPair).add hPureT).congr
    filter_upwards [hLarge] with n hn
    have hl := (zero_lt_one.trans_le hn).ne'
    have hlC := Complex.ofReal_ne_zero.mpr hl
    have hCancel : (L n)^2*(α n/(L n)^2) = α n := mul_div_cancel₀ _ (pow_ne_zero _ hl)
    dsimp only [A,newtonCubicNormal]
    rw [hCancel,Complex.ofReal_inv,smul_smul,inv_mul_cancel₀ hlC,one_smul]
    simp only [smul_add,smul_smul,Complex.ofReal_mul,pow_two]
  have hCubic : BroadJointCubic C w i L y A := by
    constructor
    · apply (hScaled.inv_scale hL 3).congr
      filter_upwards [hLarge] with n hn
      have hlC := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
      rw [smul_smul,pow_succ ((L n:ℂ)⁻¹) 2,mul_assoc,inv_mul_cancel₀ hlC,mul_one]
    · filter_upwards [h] with n hn
      obtain ⟨hy,hl,hf,hV,hQ⟩ := hn
      intro v
      have hAction := (hPure hl (i n)).choose_spec.1
      rw [← hT hl] at hAction
      exact broad_joint_translation hy hV hQ hAction v
  refine ⟨A,hCubic,?_⟩
  intro k _
  refine ⟨fun _ => 1,BroadControlled.one Jc L,?_,?_⟩
  · intro v _
    filter_upwards [hLarge] with n hn
    dsimp only
    simp only [one_apply_eq_self,Module.End.one_apply,sub_self,norm_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hn) _
  · intro v hv
    simpa only [one_mul,mul_one,LinearMap.zero_apply,Submodule.coe_zero,sub_zero,
      LinearMap.smul_apply,Submodule.coe_smul_of_tower] using hScaled v hv

end QG.Scalar.Dynamics.Radiation
