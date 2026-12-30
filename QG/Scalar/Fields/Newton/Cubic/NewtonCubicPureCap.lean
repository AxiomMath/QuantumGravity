import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJointPrice
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

/-! Joint transfer and the inverse-scale number price of each active pure
cubic shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private joint_cap_wave from QG.Scalar.Fields.Newton.Cubic.NewtonCubicJoint
open private newton_cubic_stage_price from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {N : ℕ} {c : Constants}

private theorem cubic_cap_widen (E : Spectrum H) {a b : ℝ} (hab : a ≤ b) {u : H.E}
    (hu : E.P (Iic a) u = u) : E.P (Iic b) u = u := by
  conv_lhs => rw [← hu]
  change (E.P (Iic b)*E.P (Iic a)) u = u
  rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
    inter_eq_right.mpr (Iic_subset_Iic.mpr hab), hu]

/-- In each sector the scaled joint energy dominates the ordinary number,
so the joint cap gives the number cap at the same threshold. -/
theorem newton_cubic_joint_number_cap (S : Sectors H) (c : Constants) {L t : ℝ}
    (hL : 0 ≤ L) {u : H.E} (hu : (S.jointEnergy (L*c.hbar) 1).P (Iic t) u = u) :
    (S.fock c.hbar).number.P (Iic t) u = u := by
  apply S.ext
  intro n
  have hj := joint_cap_wave S c L t n u
  rw [hu] at hj
  have hn : ∀ᵐ k ∂volume, S.wave n ((S.fock c.hbar).number.P (Iic t) u) k =
      if (n:ℝ) ≤ t then S.wave n u k else 0 :=
    (S.fock c.hbar).count (Iic t) measurableSet_Iic n u
  filter_upwards [hn, hj] with k hn hj
  rw [hn]
  by_cases hnt : (n:ℝ) ≤ t
  · exact ite_eq_left hnt
  · have hFree : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun j _ => mul_nonneg c.quantum.le (norm_nonneg (k j))
    have hOutside : ¬ L*(freeTotal c.hbar k).1 + (n:ℝ) ≤ t :=
      fun h => hnt ((le_add_of_nonneg_left (mul_nonneg hL hFree)).trans h)
    rw [ite_eq_right hnt, hj, ite_eq_right hOutside]

/-- Each active pure cubic shell is symmetric and has a uniform additive
joint transfer. Its capped operator norm has the inverse-scale price
with three ordinary number weights. -/
theorem newton_cubic_pure_cap (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (_hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
      let E := completedSectors.jointEnergy (L*c.hbar) 1
      let Q := newtonCubicShell C w i
      (∀ u v : (idealColourEnergyPower completedSectors c).domain,
        ⟪Q u,(v : completedHilbert.E)⟫_ℂ = ⟪(u : completedHilbert.E),Q v⟫_ℂ) ∧
      ∀ t ≥ (0:ℝ), ∀ v : (idealColourEnergyPower completedSectors c).domain,
        E.P (Iic t) v = (v : completedHilbert.E) →
        E.P (Iic (t+(pulseShellWidth w+2))) (Q v) = Q v ∧
          ‖Q v‖ ≤ (K/L)*(1+t)^3*‖(v : completedHilbert.E)‖ := by
  obtain ⟨V,hV,hLimit⟩ := newton_cubic_reference C w
  obtain ⟨K₀,hK₀,hNumber⟩ := newton_cubic_number C w
  let A := (18:ℝ)^122
  refine ⟨K₀*A, by unfold A; positivity, ?_⟩
  intro L hL i z hi E Q
  let S := completedSectors
  let rᵢ := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hL₀ := zero_lt_one.trans_le hL
  have hJ : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hRadius : L*(w.J i)^32 ≤ rᵢ := hi.2.1
  have hLr : L ≤ rᵢ := (le_mul_of_one_le_right hL₀.le (one_le_pow₀ hJ)).trans hRadius
  have hr := hL₀.trans_le hLr
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  obtain ⟨hSym,hTransfer⟩ := pulse_contact_transfer C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w S V hV i Q (hLimit i)
  refine ⟨hSym, ?_⟩
  intro t ht v hv
  constructor
  · have hCount (b : ℝ) (m : ℕ) (x : (idealColourEnergyPower S c).domain)
        (_ : (S.fock c.hbar).energy.P (Iic b) (x : completedHilbert.E) = (x : completedHilbert.E))
        (hm : (S.fock c.hbar).number.P (Iic (m:ℝ)) (x : completedHilbert.E) = (x : completedHilbert.E)) :
        (S.fock c.hbar).number.P (Iic ((m+2:ℕ):ℝ)) (Q x) = Q x := by
      refine cubic_cap_widen _ (show ((m+1:ℕ):ℝ) ≤ ((m+2:ℕ):ℝ) from ?_) ?_
      · exact_mod_cast (show m+1 ≤ m+2 by omega)
      · exact newton_cubic_reference_count C (ramp c) (profile c) w S V hV
          (newtonCubicShell C w) hLimit i m x hm
    have hOut := newton_cubic_joint_transfer S c hL₀ (div_nonneg hC₁ hr.le) Q hTransfer hCount v hv
    refine cubic_cap_widen E ?_ hOut
    have hWidth : L*(2*w.C₁/rᵢ) ≤ pulseShellWidth w := by
      calc
        _ = (L/rᵢ)*(2*w.C₁) := by ring
        _ ≤ 1*(2*w.C₁) := mul_le_mul_of_nonneg_right ((div_le_one hr).mpr hLr) hC₁
        _ ≤ _ := by unfold pulseShellWidth; linarith [c.quantum]
    linarith
  · let F := (S.fock c.hbar).number
    obtain ⟨u, hu, huN⟩ := reached_wait_capped_power F (wickVertexDyadic_number_nonnegative S c.hbar)
      ht (by norm_num : (0:ℝ) ≤ 3) (newton_cubic_joint_number_cap S c hL₀.le hv)
    rw [Real.rpow_ofNat] at huN
    have hStage : ℓ^122 ≤ A*(rᵢ/L) := by
      have hjPrice : (w.J i)^8 ≤ rᵢ/L := (le_div_iff₀ hL₀).mpr
        (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hJ (by decide : 8 ≤ 32)) hL₀.le).trans hRadius)
      exact (newton_cubic_stage_price hJ).trans (mul_le_mul_of_nonneg_left hjPrice (by positivity))
    have hScale : K₀*ℓ^122*rᵢ⁻¹ ≤ (K₀*A)/L := calc
      _ ≤ K₀*(A*(rᵢ/L))*rᵢ⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStage hK₀) (inv_nonneg.mpr hr.le)
      _ = _ := by field_simp
    calc
      ‖Q v‖ ≤ K₀*ℓ^122*rᵢ⁻¹*‖u‖ := hNumber i v hu
      _ ≤ ((K₀*A)/L)*‖u‖ := mul_le_mul_of_nonneg_right hScale (norm_nonneg _)
      _ ≤ ((K₀*A)/L)*((1+t)^3*‖(v : completedHilbert.E)‖) :=
        mul_le_mul_of_nonneg_left huN (by unfold A; positivity)
      _ = _ := by ring

end QG.Scalar.Fields
