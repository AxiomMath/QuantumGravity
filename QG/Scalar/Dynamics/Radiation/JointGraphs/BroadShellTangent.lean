import QG.Scalar.Dynamics.Radiation.Profiles.BroadSandwichPrice
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadCubicPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadLogJets
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadTangentInputs
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentInterpolation
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadScaledProfile

/-! The active profile support pays for two differentiated multiplier factors on each retained dyad. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

private theorem broad_near_inactive {l : ℝ} {j i : ℕ} {f : Amp}
    (hl : 1 ≤ l) (hf : Amplitude f) {P : ℝ} (hP : 0 ≤ P)
    (h : let χ := newtonColourLogFactor δ a (w.J i)
         let x := newtonProfileCentre c l (r j) (1/idealColourCutRadius w i) f
         χ x = 0 ∧ deriv χ x = 0) :
    BroadTangentBound (broadNearHessian C w δ a j hl hf i) P ∧
      Amplitude (broadNearDirection C w δ a j hl hf i) ∧
      c.hbar/l * normAmp (broadNearDirection C w δ a j hl hf i) ≤ P := by
  simp only [one_div] at h
  have hz : BroadTangentBound (fun _ => 0) P :=
    BroadTangentBound.of_norm hP fun x => ⟨zero_amplitude, by
      rw [normAmp_zero]
      exact mul_nonneg hP (Real.sqrt_nonneg _)⟩
  have h₁ : broadNearHessian C w δ a j hl hf i = fun _ => 0 := by
    funext x
    simp [broadNearHessian, broadSandwichHessian, broadProfileDirection,
      h.1,h.2,broadProductDirection]
  have h₂ : broadNearDirection C w δ a j hl hf i = 0 := by
    simp [broadNearDirection,newtonCubicDirection,h.1]
  rw [h₁,h₂,normAmp_zero,mul_zero]
  exact ⟨hz,zero_amplitude,hP⟩

/-- The geometric half weight bounds the entire stage sum, irrespective
of the number of retained dyads. -/
private theorem broad_active_price {l s d A K B M u z ε : ℝ} (hl : 1 ≤ l) (hs : 0 < s)
    (hd : 0 ≤ d) (hu : 1 ≤ u) (hz : 1 ≤ z) (hA : 1 ≤ A)
    (hD : d/l ≤ A) (hW : (1+6*l/s)^2*d ≤ l*(144*z)^2*A)
    (hB : 1 ≤ B)
    (hActive : d/s ≤ A*z*(u^(1/8:ℝ))⁻¹)
    (hSmall : (53*B*(K*M)^2*A*(144*A))*z^126*(u^(1/32:ℝ))⁻¹ ≤ ε) :
    53*(B*z^122*(d/s))*(K*u^(1/64:ℝ)*(M*z))^2*A ≤
      ε * Real.sqrt (min (l/s) (s/l)) := by
  have h := (broad_tangent_interpolation hl hs hd hu hz hA hD hW).1 hActive
  have hC : 0 ≤ 53*B*(K*M)^2*A := by positivity
  calc
    _ = (53*B*(K*M)^2*A)*(z^124*(u^(1/64:ℝ))^2*(d/s)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hC).trans
      ((show _ = (53*B*(K*M)^2*A*(144*A))*z^126*(u^(1/32:ℝ))⁻¹ *
        Real.sqrt (min (l/s) (s/l)) from by ring).trans_le
          (mul_le_mul_of_nonneg_right hSmall (Real.sqrt_nonneg _)))

/-- On a bounded ball in ordinary amplitude and the second energy norm,
the constants precede the date, shell, scale and desired accuracy. -/
theorem broad_shell_tangent (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (H : ℝ) :
    ∃ E : ℝ, ∀ {l ε : ℝ} (hl : 1 ≤ l) (_ : 0 ≤ ε)
      {y : Amp}, SmoothEnergy y → ∀ hf : Amplitude (toAmp c y),
      xNorm 2 y ≤ H → normAmp (toAmp c y) ≤ H → ∀ j i : ℕ,
      let s := idealColourCutRadius w i
      let u := w.J i
      let z := wickVertexDyadicStageLength u
      let P := ε * Real.sqrt (min (l/s) (s/l))
      c.length*(6/s) ≤ (Real.sqrt (r j))⁻¹ →
      E*z^126*(u^(1/32:ℝ))⁻¹ ≤ ε → E*z^122*(l^(1/100:ℝ))⁻¹ ≤ ε →
      (s < l^(102/100:ℝ) → BroadTangentBound (broadNearHessian C w δ a j hl hf i) P ∧
        Amplitude (broadNearDirection C w δ a j hl hf i) ∧
        c.hbar/l * normAmp (broadNearDirection C w δ a j hl hf i) ≤ P) ∧
      (l^(102/100:ℝ) ≤ s → BroadTangentBound (fun v => broadKernelDirection C w i hl hf v.2) P ∧
        Amplitude (newtonCubicVelocity C w i hl hf) ∧
        c.hbar/l * normAmp (newtonCubicVelocity C w i hl hf) ≤ P) := by
  obtain ⟨B,hB,hCubic⟩ := broad_cubic_price C w
  obtain ⟨K,hK,hJets⟩ := broad_tangent_jets hδ ha
  obtain ⟨A₀,hA₀,hInput⟩ := broad_tangent_inputs c H
  obtain ⟨_,_,hVel⟩ := broad_velocity_weight C w
  let A := max A₀ (24 / min c.length 1 * K)
  let M := 24 / min c.length 1 + A^2 + A*c.length
  let E := max (53*B*(K*M)^2*A*(144*A)) (B*A^2)
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hBase : A₀ ≤ A := le_max_left ..
  have hA : 1 ≤ A := hA₀.trans hBase
  have hM : 1 ≤ M := by
    have h₁ : 0 ≤ 24 / min c.length 1 := by positivity
    have h₂ := mul_nonneg (zero_le_one.trans hA) hLength.le
    exact (one_le_pow₀ hA (n := 2)).trans
      ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₂))
  refine ⟨E,?_⟩
  intro l ε hl hε y hy hf hY hN j i s u z P hMeet hSmall hFar
  let f := toAmp c y
  let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
  let D := d/l
  let β := newtonCubicScalar C w i l f/l^2
  let U := newtonCubicVelocity C w i hl hf
  have hl₀ := zero_lt_one.trans_le hl
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 2 ≤ u := le_trans (by norm_num) (w.stage i).1
  have hu₁ : 1 ≤ u := le_trans (by norm_num) hu
  have hz : 1 ≤ z := (idealColourCut_stage w i).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hD : 0 ≤ D := div_nonneg hd hl₀.le
  have hP : 0 ≤ P := mul_nonneg hε (Real.sqrt_nonneg _)
  obtain ⟨hCharge,hLocal⟩ := hInput hl hy hf hY hN
  have hDA : D ≤ A := (hLocal w i).1.trans hBase
  have hW : (1+6*l/s)^2*d ≤ l*(144*z)^2*A := (hLocal w i).2.trans
    (mul_le_mul_of_nonneg_left hBase (mul_nonneg hl₀.le (sq_nonneg _)))
  obtain ⟨hT,hV,hVU,hβ⟩ := hCubic hl i hf
  have hU : Amplitude U := (hVel hl i 0 hf).1
  constructor
  · intro _
    let χ := newtonColourLogFactor δ a u
    let ψ := newtonColourAffineFactor δ u
    let x := newtonProfileCentre c l (r j) (1/s) f
    let t := newtonProfileCentre c l (r j) (u^32/s) f
    by_cases hActive : χ x ≠ 0 ∨ deriv χ x ≠ 0
    · obtain ⟨hx,hdx,_⟩ := broad_kernel_charge w i hl₀ hMeet hf
      obtain ⟨hχ',hχ'',hψ',hψ'',hSupport⟩ := hJets u hu x hx t
      have hχ : |χ x| ≤ 1 := newtonColourCut_bound δ a u x 0
      have hψ : |ψ t| ≤ 1 := newtonColourCut_bound δ 0 u 0 t
      have hφ : |χ x * ψ t| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans hψ
      have hActive' : d/s ≤ A*z*(u^(1/8:ℝ))⁻¹ := by
        calc
          _ ≤ (24*z/min c.length 1)*Real.sqrt x := hdx
          _ ≤ (24*z/min c.length 1)*(K*(u^(1/8:ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left (hSupport hActive) (by positivity)
          _ = (24 / min c.length 1*K)*z*(u^(1/8:ℝ))⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_right ..) (zero_le_one.trans hz)) (by positivity)
      have hGain : 1 ≤ u^(1/64:ℝ) := Real.one_le_rpow hu₁ (by norm_num)
      have hJ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hGain)
        (one_le_mul_of_one_le_of_one_le hM hz)
      obtain ⟨hp,hp',Q,hQ,hF,hF'⟩ := broad_scaled_profile hl w i hMeet hf hA hDA
        ((hCharge (r j) (u^32/s)).trans hBase) χ ψ K _ hK hGain hχ hψ hχ' hχ'' hψ' hψ''
      have hK₀ : 0 ≤ B*z^122*(d/s) := by positivity
      obtain ⟨hH,hG⟩ := broad_sandwich_price hp hV hF hT hK₀ hD hQ hJ hA hDA hφ hβ hp' hVU hF'
      have hPrice := broad_active_price (K := K) (M := M) hl hs hd hu₁ hz hA hDA hW hB
        hActive' ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
          (pow_nonneg (zero_le_one.trans hz) 126)) (by positivity)).trans hSmall)
      obtain ⟨hDir,he⟩ := broad_sandwich_velocity (φ := χ x*ψ t) (α := β) c hl hp hU
      exact ⟨hH.mono hPrice,hDir,he.trans_le (hG.trans hPrice)⟩
    · push Not at hActive
      exact broad_near_inactive hl hf hP hActive
  · intro hLower
    have hZ := (broad_tangent_interpolation hl hs hd hu₁ hz hA hDA hW).2 hLower
    have hSmall' : B*A^2*z^122*(l^(1/100:ℝ))⁻¹ ≤ ε :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right ..) (pow_nonneg (zero_le_one.trans hz) 122)) (by positivity)).trans hFar
    have hBound : B*z^122*(d/s)*A ≤ P := by
      calc
        _ = B*A*(z^122*(d/s)) := by ring
        _ ≤ B*A*(A*z^122*(l^(1/100:ℝ))⁻¹*Real.sqrt (min (l/s) (s/l))) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
        _ = B*A^2*z^122*(l^(1/100:ℝ))⁻¹*Real.sqrt (min (l/s) (s/l)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSmall' (Real.sqrt_nonneg _)
    have hK₀ : 0 ≤ B*z^122*(d/s) := by positivity
    refine ⟨hT.mono ((le_mul_of_one_le_right hK₀ hA).trans hBound),hU,?_⟩
    rw [normAmp_real_smul _ hU,neg_div,abs_neg,abs_of_pos (div_pos c.quantum hl₀)] at hVU
    exact hVU.trans ((mul_le_mul_of_nonneg_left hDA hK₀).trans hBound)

end QG.Scalar.Dynamics.Radiation
