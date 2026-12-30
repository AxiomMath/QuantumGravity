import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulsePrice
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseOutside
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT

/-! The first-type shell through the two signs of one annular impulse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

open private impulseOutside_mono from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

variable {c : Constants} {x : Realized c}

private theorem shell_impulse_cut_inherits (P : Op x.H) (p : ∀ n, Shell n → Prop)
    (w : x.H.E) (hP : ∀ n, x.F.wave n (P w) =ᵐ[volume]
      fun k => if p n k then x.F.wave n w k else 0)
    {R : ∀ n, Shell n → Spins n → Prop} (hR : Supported x w R) :
    Supported x (P w) R :=
  fun n => ((shell_impulse_mask_support P p w hP hR) n).mono fun _ hk σ hσ => (hk σ hσ).1

/-- One step of the first-type induction. A missed annulus permits a fixed
factor on the total-energy shell, and a meeting annulus forces `d ≤ L^8`.
In both orientations the outgoing projection also retains every maximal
TT event whose frequencies are strictly above the impulse annulus. -/
theorem sharp_shift_shell_impulse (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    {C ρ ρ' θ θ' δ α β η N : ℝ}
    (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hρGap : ρ < ρ') (hρSmall : ρ' < θ/10)
    (hθ : 0 < θ) (hθGap : θ < θ') (hδ : 0 < δ)
    (hα : α < 1/2) (hβ : 1/8 < β) (hη : 0 < η) (hN : 0 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 →
      L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') → ∀ (B : WhiteBasis),
      let I := Icc (d^(-α)/C) (C*d^(-β))
      let J := Icc (d^(-(α+η))/(4*C)) ((4*C)*d^(-(β-η)))
      let loss := if d ≤ L^8 then ρ' else ρ
      let U := a.W S B (dilate L ((L*t) • f))
      ∀ v : x.H.E, Supported x v (fun _ k _ =>
        Body.energy c k ∈ Icc (d^(1-ρ)/C) (C*d^(1+ρ)) ∧
        (responseBandSums c I k).1 ≤ d^(1-θ')) →
      ∀ sign : Bool, ∃ y : x.H.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then U else U.symm) v - y‖ ≤ K*d^(-N)*‖v‖ ∧
        Supported x y (fun _ k _ =>
          Body.energy c k ∈ Icc (d^(1-loss)/(4*C)) ((4*C)*d^(1+loss)) ∧
          (responseBandSums c J k).1 ≤ d^(1-θ)) ∧
        ∀ {T : Set ℝ}, MeasurableSet T →
          (∀ k ∈ impulseAnnulus r R L, ∀ e ∈ T, frequency c k < e) →
          ∀ p : Prop, Supported x v (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) →
            Supported x y (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) := by
  have hC₀ := zero_lt_one.trans_le hC
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨K₁, hK₁, hOutside⟩ := shell_impulse_missed_tail a S hF hf hr hR hBand hθ hθGap hδ hN
  obtain ⟨K₂, hK₂, hTotal⟩ := shell_impulse_widened_total a S hf hC hρ hρGap
    (show ρ' ≤ 2*θ' by linarith) hδ hN
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hOutside,
    shell_impulse_eventual_rpow_le (A := 1) (B := 1/(2*C))
      (show 1-θ' < 1-ρ by linarith) (by positivity),
    impulseAnnulus_meeting_enclosure c hr hR hC₀ hα hβ hη] with d hd hOut hSmall hMeetBand
  intro L t hL ht hLd hShift B I J loss U v hv sign
  let w := (if sign then U else U.symm) v
  have hI : MeasurableSet I := measurableSet_Icc
  have hJ : MeasurableSet J := measurableSet_Icc
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ := zero_lt_one.trans_le hd
  have hPow (p q : ℝ) (h : p ≤ q) : d^p ≤ d^q := Real.rpow_le_rpow_of_exponent_le hd h
  have hIJ : I ⊆ J := by
    intro e he
    refine ⟨?_, ?_⟩
    · calc
        d^(-(α+η))/(4*C) ≤ d^(-(α+η))/C :=
          div_le_div_of_nonneg_left (by positivity) hC₀ (by linarith)
        _ ≤ d^(-α)/C := div_le_div_of_nonneg_right (hPow _ _ (by linarith)) hC₀.le
        _ ≤ e := he.1
    · calc
        e ≤ C*d^(-β) := he.2
        _ ≤ C*d^(-(β-η)) := mul_le_mul_of_nonneg_left (hPow _ _ (by linarith)) hC₀.le
        _ ≤ (4*C)*d^(-(β-η)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hw : ‖w‖ = ‖v‖ := by
    cases sign
    · exact U.symm.norm_map v
    · exact U.norm_map v
  have hTT {T : Set ℝ} (hT : MeasurableSet T)
      (hAbove : ∀ k ∈ impulseAnnulus r R L, ∀ e ∈ T, frequency c k < e)
      (p : Prop) (hSupp : Supported x v (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p)) :
      Supported x w (fun _ k σ => ResponseMaxTTIn c T k σ ↔ p) := by
    obtain ⟨hFwd, hRev⟩ := shifted_impulse_maxTT_support a S hF B hr hR hL₀ hf.1 hBand t
      hT hAbove p hSupp
    cases sign
    · exact hRev
    · exact hFwd
  have hPrice (i : ℝ) (hi : i ≤ max K₁ K₂) :
      i*d^(-N)*‖v‖ ≤ max K₁ K₂*d^(-N)*‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (by positivity)) (norm_nonneg _)
  by_cases hMiss : ∀ k ∈ impulseAnnulus r R L, frequency c k ∉ I
  · let Q := (impulseOutsideEnergy S c hI).P (Iic (c.mass*d^(1-θ)))
    have hMask := shell_impulse_outside_mask S hF hI
      (measurableSet_Iic (a := c.mass*d^(1-θ))) w
    have hSupp := shell_impulse_missed_support a S hF B hr hR hL₀ hf.1 hBand t hI hMiss
      (A' := d^(1-θ)) v hv sign
    have hOut' := hOut hL ht hLd hShift B hI hMiss v
      (fun n => (hv n).mono fun _ hk σ hσ => (hk σ hσ).2) sign
    refine ⟨Q w, (impulse_shell_projection_norm _ measurableSet_Iic w).trans_eq hw,
      hOut'.trans (hPrice K₁ (le_max_left _ _)), ?_, ?_⟩
    · have hLoss : ρ ≤ loss := by dsimp only [loss]; split <;> linarith
      have hLo : d^(1-loss)/(4*C) ≤ d^(1-ρ)/C - d^(1-θ') := by
        simp only [one_mul] at hSmall
        have hBase : 0 ≤ d^(1-ρ)/C := by positivity
        have hHalve : (1/(2*C))*d^(1-ρ) = (d^(1-ρ)/C)/2 := by ring
        rw [hHalve] at hSmall
        have hQuarter : d^(1-ρ)/(4*C) = (d^(1-ρ)/C)/4 := by ring
        exact (div_le_div_of_nonneg_right (hPow (1-loss) (1-ρ) (by linarith)) (by positivity)).trans
          (by rw [hQuarter]; linarith)
      have hHi : C*d^(1+ρ) + d^(1-θ) ≤ (4*C)*d^(1+loss) := calc
        _ ≤ C*d^(1+ρ) + C*d^(1+ρ) := add_le_add le_rfl
          ((hPow _ _ (by linarith)).trans (le_mul_of_one_le_left (by positivity) hC))
        _ = (2*C)*d^(1+ρ) := by ring
        _ ≤ (4*C)*d^(1+loss) := mul_le_mul (by linarith)
          (hPow _ _ (by linarith)) (by positivity) (by positivity)
      intro n
      exact (hSupp n).mono fun k hk σ hσ =>
        ⟨⟨hLo.trans (hk σ hσ).1.1, (hk σ hσ).1.2.trans hHi⟩,
          (impulseOutside_mono c hIJ k).trans (hk σ hσ).2⟩
    · intro T hT hAbove p hvTT
      exact shell_impulse_cut_inherits Q _ w hMask (hTT hT hAbove p hvTT)
  · have hMeet : ∃ k ∈ impulseAnnulus r R L, frequency c k ∈ I := by
      by_contra hNo
      exact hMiss (fun k hk he => hNo ⟨k, hk, he⟩)
    obtain ⟨_, hdL, J₀, _, _, hCover, hWindow⟩ := hMeetBand hL hI Subset.rfl hMeet
    have hCoverJ (k : Space3) (hk : k ∈ impulseAnnulus r R L) : frequency c k ∈ J := by
      have he := hWindow (hCover k hk)
      change d^(-α-η) ≤ frequency c k ∧ frequency c k ≤ d^(-β+η) at he
      change d^(-(α+η))/(4*C) ≤ frequency c k ∧ frequency c k ≤ (4*C)*d^(-(β-η))
      rw [show -(α+η) = -α-η by ring, show -(β-η) = -β+η by ring]
      exact ⟨(div_le_self (by positivity) (by linarith)).trans he.1,
        he.2.trans (le_mul_of_one_le_left (by positivity) (by linarith))⟩
    let D := Icc (c.mass*(d^(1-ρ)/C)) (c.mass*(C*d^(1+ρ)))
    let F := Icc (c.mass*(d^(1-ρ')/(4*C))) (c.mass*((4*C)*d^(1+ρ')))
    let P := x.F.energy.P F
    have hInput : x.F.energy.P D v = v := by
      apply (shell_impulse_mask_fixed S hF _ _ v
        (shell_impulse_total_mask (D := D) measurableSet_Icc v)).mpr
      intro n
      refine (hv n).mono fun _ hk σ hσ => ?_
      exact ⟨mul_le_mul_of_nonneg_left (hk σ hσ).1.1 hm.le,
        mul_le_mul_of_nonneg_left (hk σ hσ).1.2 hm.le⟩
    have hTotal' := hTotal hL ht hd hLd hShift B
    rw [← hF] at hTotal'
    have hErr : ‖w - P w‖ ≤ K₂*d^(-N)*‖v‖ := hTotal' v hInput sign
    let Q := (impulseOutsideEnergy S c hJ).P (Iic (c.mass*d^(1-θ')))
    have hBoth := shifted_impulse_band_enlarged a S hF B hr hR hL₀ hf.1 hBand t hIJ hJ hCoverJ
      (fun n => (hv n).mono fun _ hk σ hσ => (hk σ hσ).2)
    have hFixed : Q w = w := by
      cases sign
      · exact hBoth.2
      · exact hBoth.1
    have hOutSupp := (impulseOutside_cap_iff S hF hJ (d^(1-θ')) w).mp hFixed
    have hMask := shell_impulse_total_mask (D := F) measurableSet_Icc w
    refine ⟨P w, (impulse_shell_projection_norm _ measurableSet_Icc w).trans_eq hw,
      hErr.trans (hPrice K₂ (le_max_right _ _)), ?_, ?_⟩
    · have hLoss : loss = ρ' := ite_eq_left hdL
      rw [hLoss]
      intro n
      refine ((shell_impulse_mask_support P _ w hMask hOutSupp) n).mono fun k hk σ hσ => ?_
      obtain ⟨hOutside', hTot⟩ := hk σ hσ
      exact ⟨⟨(mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hTot).1,
        (mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hTot).2⟩,
        hOutside'.trans (hPow _ _ (by linarith))⟩
    · intro T hT hAbove p hvTT
      exact shell_impulse_cut_inherits P _ w hMask (hTT hT hAbove p hvTT)

end QG.Scalar.Dynamics.Radiation
