import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellColourBand
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellColourJoint
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellColourSupport

/-! The old signed colour in the first-type shifted induction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Scattering

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulseOutside_mono from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell
open private shell_impulse_cut_inherits from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulse
open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
open private colour_tt_radial colour_tt_join colour_hard_annulus from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

variable {c : Constants} {x : Realized c}

/-- The first-type shell on the same literal limit witnesses accepted
by `sharp_shift_shell_hard_colour_of_limits`. -/
theorem sharp_shift_shell_first_colour_of_limits {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ramp : ℝ → ℝ} (hRamp : ContDiff ℝ ∞ ramp)
    (hRamp₀ : ∀ t ≤ 1/4, ramp t = 0) (hRamp₁ : ∀ t ≥ 1, ramp t = 0)
    (w : SplittingWindows n c) (hw : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (U : Fin 2 → ℕ → ℕ → Op x.H) (W : Fin 2 → ℕ → ℝ → Unitary x.H x.H)
    (V : Fin 2 → ℝ → Unitary x.H x.H) :
    let r (j : ℕ) := (2 : ℝ)^(w.d+j)
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ramp (r n) (ℓ n) (w.I n) (housingSectors x) (w.cap n) (w.F n) (D j) u v) →
    (∀ i M (t : ℝ) (v : x.H.E),
      let T (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell (housingSectors x) c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
      Tendsto (fun j => NormedSpace.exp (((t : ℂ)*Complex.I) • T j) v) atTop (𝓝 (W i M t v))) →
    (∀ i (v : x.H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) v) (fun t => V i t v) atTop) →
    ∀ {C₀ ρ θ θ' α β η : ℝ},
      1 ≤ C₀ → 0 ≤ ρ → ρ < θ/10 → 0 < θ → θ < θ' → θ' < 1/10000 →
      α < 1 → β ≤ α → 0 < η → (14/100 : ℝ) ≤ β-η →
      ∃ C₁ ≥ C₀, ∀ N : ℝ, ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
        ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
        let I := Icc (d^(-α)/C₀) (C₀*d^(-β))
        let J := Icc (d^(-(α+η))/C₁) (C₁*d^(-(β-η)))
        ∀ v : x.H.E, Supported x v (fun _ k _ =>
          Body.energy c k ∈ Icc (d^(1-ρ)/C₀) (C₀*d^(1+ρ)) ∧
          (responseBandSums c I k).1 ≤ d^(1-θ')) →
        ∃ y : x.H.E, ‖y‖ ≤ ‖v‖ ∧ ‖V i t v - y‖ ≤ K*d^(-N)*‖v‖ ∧
          Supported x y (fun _ k _ =>
            Body.energy c k ∈ Icc (d^(1-ρ)/C₁) (C₁*d^(1+ρ)) ∧
            (responseBandSums c J k).1 ≤ d^(1-θ)) ∧
          ∀ {T : Set ℝ}, MeasurableSet T →
            (∀ e ∈ T, c.length*(6/(2 : ℝ)^w.d) < e) →
            ∀ p : Prop, Supported x v (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) →
              Supported x y (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) := by
  intro r ℓ D hU hW hV
  let S := housingSectors x
  intro C₀ ρ θ θ' α β η hC hρ hρθ hθ hθθ hθ' hα hβα hη hUpper
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hCpos := zero_lt_one.trans_le hC
  obtain ⟨_, F, hF, hJoint⟩ := sharp_signed_inner_colour_joint_shell_of_limits
    C R hRamp hRamp₀ hRamp₁ w hw hcap S (A := C₀/c.length) U W V hU hW hV
  let C₁ := 2*F*C₀
  have hC₁ : C₀ ≤ C₁ := le_mul_of_one_le_left hCpos.le (by linarith)
  have hC₁pos := hCpos.trans_le hC₁
  refine ⟨C₁,hC₁,?_⟩
  intro N
  let p₀ := 1-(θ+θ')/2
  let p₁ := (p₀+(1-θ))/2
  have hp₀ : 0 < p₀ := by dsimp only [p₀]; linarith
  have hInPower : 1-θ' < p₀ := by dsimp only [p₀]; linarith
  have hp₀₁ : p₀ < p₁ := by dsimp only [p₀,p₁]; linarith
  have hOutPower : p₁ < 1-θ := by dsimp only [p₀,p₁]; linarith
  obtain ⟨K,hK,hJointEventually⟩ := hJoint hp₀ hp₀₁ ⌈N⌉₊
  refine ⟨K,hK.le,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hJointEventually,
    shell_colour_filling_enclosure c w hC hα hβα hη hUpper,
    shell_impulse_eventual_rpow_le (A := c.mass) (B := 1) hInPower zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hOutPower hm,
    shell_impulse_eventual_rpow_le (A := 1) (B := 1/(2*C₀))
      (show 1-θ' < 1-ρ by linarith) (by positivity),
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass/(2*C₀))
      (show (9/10 : ℝ) < 1-ρ by linarith) (by positivity)]
    with d hd hShell hBand hIn hOut hSmall hLarge
  simp only [one_mul] at hIn hOut hSmall hLarge
  intro i t ht I J v hv
  have hd₀ := zero_lt_one.trans_le hd
  let seed := Icc ((d^(-α)/C₀)/c.length) ((C₀*d^(-β))/c.length)
  let B := colourFillingRadii w.d w.J i seed
  let A := {e : ℝ | e/c.length ∈ B}
  have hB : MeasurableSet B := colourFillingRadii_measurable w.d w.J i measurableSet_Icc
  have hA : MeasurableSet A := hB.preimage (measurable_id.div_const c.length)
  obtain ⟨hIA,hAJ₀,hLeg⟩ := hBand i
  have hAJ : A ⊆ J := fun _ he =>
    ⟨(div_le_div_of_nonneg_left (by positivity) hCpos hC₁).trans (hAJ₀ he).1,
      (hAJ₀ he).2.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))⟩
  have hBlocks (j : ℕ) (hj : Nat.sqrt (w.d+j) % 2 = i.val) :=
    colourFillingRadii_whole_blocks hw w.J w.stage i seed j hj
  have hLegWave (m : ℕ) : ∀ᵐ k ∂volume, (∃ j : Fin m, ‖k j‖ ∈ B ∧
      (C₀/c.length)*d^(-14/100 : ℝ) < ‖k j‖) → S.wave m v k = 0 :=
    Eventually.of_forall fun _ ⟨j,hj,hGt⟩ => (not_lt_of_ge (hLeg _ hj) hGt).elim
  let E := impulseOutsideEnergy S c hA.compl
  let O := impulseOutsideEnergy S c hA
  have hEvents := shell_colour_frequency_events S c hB
  let l := c.mass*(d^(1-ρ)/(2*C₀))
  let u := c.mass*(C₀*d^(1+ρ))
  have hl : d^(9/10 : ℝ) ≤ l := hLarge.trans_eq (by dsimp only [l]; ring)
  have hlu : l ≤ u := by
    apply mul_le_mul_of_nonneg_left _ hm.le
    calc
      d^(1-ρ)/(2*C₀) ≤ d^(1-ρ) := div_le_self (by positivity) (by linarith)
      _ ≤ d^(1+ρ) := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
      _ ≤ C₀*d^(1+ρ) := le_mul_of_one_le_left (by positivity) hC
  have hSmall' : d^(1-θ') ≤ d^(1-ρ)/(2*C₀) := hSmall.trans_eq (by ring)
  have hE : E.P (Icc l u) v = v := by
    apply (shell_colour_outside_fixed hA.compl measurableSet_Icc v).mpr
    intro m
    refine (hv m).mono fun k hk σ hσ => ?_
    obtain ⟨hTot,hOutI⟩ := hk σ hσ
    have hOutA := (impulseOutside_mono c hIA k).trans hOutI
    have hBal := shell_impulse_energy_partition c A k
    have hPos := shell_impulse_band_nonneg c A k
    have hDouble : d^(1-ρ)/C₀ = 2*(d^(1-ρ)/(2*C₀)) := by ring
    refine ⟨mul_le_mul_of_nonneg_left ?_ hm.le, mul_le_mul_of_nonneg_left ?_ hm.le⟩
    · linarith only [hBal, hOutA, hTot.1, hSmall', hDouble]
    · linarith only [hBal, hPos, hTot.2]
  have hO : O.P (Iic (d^p₀)) v = v := by
    apply (shell_colour_outside_fixed hA measurableSet_Iic v).mpr
    intro m
    exact (hv m).mono fun k hk σ hσ => (mul_le_mul_of_nonneg_left
      ((impulseOutside_mono c hIA k).trans (hk σ hσ).2) hm.le).trans hIn
  let P := E.P (Icc (l/F) (F*u))
  let Q := O.P (Iic (d^p₁))
  let z := V i t v
  let y := P (Q z)
  have hChecked := hShell i t ht B hB hBlocks hl hlu v hLegWave
    (by rw [hEvents.1]; exact hE) (by rw [hEvents.2]; exact hO)
  rw [hEvents.1, hEvents.2] at hChecked
  obtain ⟨hyE,hyO,hErr⟩ : P y = y ∧ Q y = y ∧ ‖z-y‖ ≤ K/d^(⌈N⌉₊ : ℕ)*‖v‖ := hChecked
  have hKRate : K/d^(⌈N⌉₊ : ℕ) ≤ K*d^(-N) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hd₀.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg (Nat.le_ceil N))) hK.le
  have hyNorm : ‖y‖ ≤ ‖v‖ := calc
    _ ≤ ‖Q z‖ := impulse_shell_projection_norm E measurableSet_Icc _
    _ ≤ ‖z‖ := impulse_shell_projection_norm O measurableSet_Iic _
    _ = _ := (V i t).norm_map v
  refine ⟨y,hyNorm,hErr.trans (mul_le_mul_of_nonneg_right hKRate (norm_nonneg _)), ?_, ?_⟩
  · have hyInside := (shell_colour_outside_fixed hA.compl
      (measurableSet_Icc (a := l/F) (b := F*u)) y).mp hyE
    have hyOutside := (shell_colour_outside_fixed hA (measurableSet_Iic (a := d^p₁)) y).mp hyO
    intro m
    filter_upwards [hyInside m,hyOutside m] with k hkIn hkOut σ hσ
    have hInK := hkIn σ hσ
    have hOutK := hkOut σ hσ
    have hBal := shell_impulse_energy_partition c A k
    have hPos := shell_impulse_band_nonneg c A k
    have hLoEq : l/F = c.mass*(d^(1-ρ)/C₁) := by dsimp only [l,C₁]; ring
    have hHiEq : F*u = c.mass*((F*C₀)*d^(1+ρ)) := by dsimp only [u]; ring
    have hLow : d^(1-ρ)/C₁ ≤ (responseBandSums c Aᶜ k).1 :=
      (mul_le_mul_iff_right₀ hm).mp (hLoEq ▸ hInK.1)
    have hHigh : (responseBandSums c Aᶜ k).1 ≤ (F*C₀)*d^(1+ρ) :=
      (mul_le_mul_iff_right₀ hm).mp (hHiEq ▸ hInK.2)
    have hCap : (responseBandSums c A k).1 ≤ d^(1-θ) :=
      (mul_le_mul_iff_right₀ hm).mp (hOutK.trans hOut)
    have hAbsorb : d^(1-θ) ≤ (F*C₀)*d^(1+ρ) :=
      (Real.rpow_le_rpow_of_exponent_le hd (by linarith)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hF hC))
    exact ⟨⟨by linarith only [hBal,hPos,hLow], by
      dsimp only [C₁]; nlinarith only [hBal,hCap,hAbsorb,hHigh]⟩,
      (impulseOutside_mono c hAJ k).trans hCap⟩
  · intro T hT hAbove p hvTT
    let H₀ := c.length*(6/(2 : ℝ)^w.d)
    let G : Set Space3 := {k | frequency c k ≤ H₀}
    let M := impulseMaxTTObservable c T hT
    have hG : MeasurableSet G :=
      measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
    have hAnn := colour_hard_annulus w (le_refl H₀)
    have hComm {D : Set Prop} (hD : MeasurableSet D) (v' : x.H.E) :=
      sharp_inner_colour_exterior_event_of_limits C R ramp w U W V hG hAnn M
        (impulseMaxTT_ignoresActive hT (fun _ hk e he => (show frequency c _ ≤ H₀ from hk).trans_lt
          (hAbove e he)))
        (colourRadialSpecies.orthogonal (colour_tt_radial c hT)) (colour_tt_join c hT hAbove) hD hU hW hV i t v'
    have hzTT := shell_colour_spin_support M p (V i t) v hComm hvTT
    have hQTT := shell_impulse_cut_inherits Q _ z
      (shell_colour_outside_mask hA (measurableSet_Iic (a := d^p₁)) z) hzTT
    exact shell_impulse_cut_inherits P _ (Q z)
      (shell_colour_outside_mask hA.compl (measurableSet_Icc (a := l/F) (b := F*u)) (Q z)) hQTT

/-- Both time-one signs of the installed old colour advance the first-type
description at fixed total-energy exponent. The block enlargement changes
the two frequency exponents by the prescribed slack, and the two commuting
outgoing cutoffs retain every supported maximal TT event above all active
colour annuli. The colour family is chosen before the shell parameters. -/
theorem sharp_shift_shell_colour {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ramp : ℝ → ℝ} (hRamp : ContDiff ℝ ∞ ramp)
    (hRamp₀ : ∀ t ≤ 1/4, ramp t = 0) (hRamp₁ : ∀ t ≥ 1, ramp t = 0)
    (w : SplittingWindows n c) (hw : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (Z : Unitary x.H x.H) (hZ : w.Rotation C R ramp (housingSectors x) Z) :
    ∃ V : Fin 2 → ℝ → Unitary x.H x.H, Z = (V 0 1).trans (V 1 1) ∧
      (∀ i, (V i 1).symm = V i (-1)) ∧
      ∀ {C₀ ρ θ θ' α β η : ℝ},
        1 ≤ C₀ → 0 ≤ ρ → ρ < θ/10 → 0 < θ → θ < θ' → θ' < 1/10000 →
        α < 1 → β ≤ α → 0 < η → (14/100 : ℝ) ≤ β-η →
        ∃ C₁ ≥ C₀, ∀ N : ℝ, ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
          ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
          let I := Icc (d^(-α)/C₀) (C₀*d^(-β))
          let J := Icc (d^(-(α+η))/C₁) (C₁*d^(-(β-η)))
          ∀ v : x.H.E, Supported x v (fun _ k _ =>
            Body.energy c k ∈ Icc (d^(1-ρ)/C₀) (C₀*d^(1+ρ)) ∧
            (responseBandSums c I k).1 ≤ d^(1-θ')) →
          ∃ y : x.H.E, ‖y‖ ≤ ‖v‖ ∧ ‖V i t v - y‖ ≤ K*d^(-N)*‖v‖ ∧
            Supported x y (fun _ k _ =>
              Body.energy c k ∈ Icc (d^(1-ρ)/C₁) (C₁*d^(1+ρ)) ∧
              (responseBandSums c J k).1 ≤ d^(1-θ)) ∧
            ∀ {T : Set ℝ}, MeasurableSet T →
              (∀ e ∈ T, c.length*(6/(2 : ℝ)^w.d) < e) →
              ∀ p : Prop, Supported x v (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) →
                Supported x y (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let S := housingSectors x
  have hInv (i : Fin 2) := splitting_timeOne_inverse C R hRamp hRamp₀ hRamp₁ w hw S i
    (U i) (W i) (V i) (hU i) (hW i) (hV i)
  refine ⟨V,rfl,hInv,?_⟩
  exact sharp_shift_shell_first_colour_of_limits C R hRamp hRamp₀ hRamp₁ w hw hcap U W V hU hW hV

end QG.Scalar.Dynamics.Radiation
