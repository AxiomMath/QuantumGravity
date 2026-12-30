import QG.Scalar.Scattering.DatedPackets.FieldJoinRule
import QG.Scalar.Scattering.Transport.FieldContactLimit
import QG.Scalar.Scattering.DatedPackets.FieldJoinSupport

/-! An attachment adds nonnegative free energy. Its adjoint can therefore
test a clipped shell without introducing an additional energy error. -/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private fieldJoinSupport_join fieldJoinSupport_energy_wave
  from QG.Scalar.Scattering.DatedPackets.FieldJoinSupport

variable {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)

include hF in
private theorem fieldAttach_above (D : ℝ) (R : ℕ) (v u : x.H.E) :
    let P := x.F.energy.P (Iic D)
    P (fieldAttach S R v (u - P u)) = 0 := by
  intro P
  let Q : Op x.H := 1 - P
  let A (n : ℕ) (k : Shell n) := ¬ (freeTotal c.hbar k).1 ≤ D
  have hQ (n : ℕ) (a : x.H.E) :
      ∀ᵐ k ∂volume, S.wave n (Q a) k = @ite _ (A n k) (Classical.propDecidable _) (S.wave n a k) 0 := by
    have he : Q a + P a = a := by simp only [Q, sub_apply, one_apply_eq_self, sub_add_cancel]
    filter_upwards [S.wave_add n (Q a) (P a), fieldJoinSupport_energy_wave S hF D n a]
      with k hk hP
    rw [he] at hk
    change S.wave n a k = S.wave n (Q a) k + S.wave n (P a) k at hk
    change S.wave n (P a) k = _ at hP
    rw [hP] at hk
    dsimp only [A]
    by_cases h : (freeTotal c.hbar k).1 ≤ D
    · rw [ite_eq_left h] at hk
      rw [ite_eq_right (not_not.mpr h)]
      exact add_eq_right.mp hk.symm
    · rw [ite_eq_right h, add_zero] at hk
      rw [ite_eq_left h, hk]
  have hFix : Q (u - P u) = u - P u := by
    have hid : P (P u) = P u := by
      change (x.F.energy.P (Iic D) * x.F.energy.P (Iic D)) u = _
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    simp only [Q, sub_apply, one_apply_eq_self, map_sub, hid, sub_self, sub_zero]
  have h := fieldJoinSupport_join S 1 Q Q (fun _ _ => True) A A
    (fun n a => .of_forall fun k => by simp [one_apply_eq_self]) hQ hQ
    (fun i j k _ h₂ => by
      dsimp only [A] at h₂ ⊢
      rw [freeTotal_time, Fin.sum_univ_add]
      rw [freeTotal_time] at h₂
      exact fun he => h₂ ((le_add_of_nonneg_left
        (Finset.sum_nonneg fun a _ => mul_nonneg c.quantum.le (norm_nonneg _))).trans he))
    (fun n σ k => by
      unfold A
      rw [show freeTotal c.hbar (k ∘ σ) = freeTotal c.hbar k from
        (ShellObservable.charge c.hbar).perm n σ k]) R R (one_apply_eq_self v) hFix
  change fieldAttach S R v (u - P u) - P (fieldAttach S R v (u - P u)) =
    fieldAttach S R v (u - P u) at h
  exact sub_eq_self.mp h

include hF in
theorem fieldAttach_adjoint_energy (D : ℝ) (R : ℕ) (v : x.H.E) {z : x.H.E}
    (hz : x.F.energy.P (Iic D) z = z) :
    x.F.energy.P (Iic D) ((fieldAttach S R v).adjoint z) = (fieldAttach S R v).adjoint z := by
  let P := x.F.energy.P (Iic D)
  let J := fieldAttach S R v
  have hP : P.adjoint = P := x.F.energy.symm _ measurableSet_Iic
  apply ext_inner_left ℂ
  intro u
  have hh : ⟪J (u-P u),z⟫_ℂ = 0 := by
    calc
      _ = ⟪J (u-P u),P.adjoint z⟫_ℂ := by rw [hP, show P z = z from hz]
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, fieldAttach_above S hF D R v u,
        inner_zero_left]
  rw [map_sub, inner_sub_left, sub_eq_zero] at hh
  change ⟪u,P (J.adjoint z)⟫_ℂ = ⟪u,J.adjoint z⟫_ℂ
  calc
    _ = ⟪P u,J.adjoint z⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hP]
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hh]

variable {S}

theorem FieldFlightProduct.dispersed (hF : x.F = S.fock c.hbar)
    {r : ℕ} {u : ℝ → x.H.E} (h : FieldFlightProduct x S r u) :
    FieldDispersed S c.hbar r u := by
  refine ⟨h.low hF, h.bounded, ?_⟩
  induction h with
  | flight v _ => exact fun hf R _ => fieldLocalInput_remove_decay S hF v hf R
  | @join r s u v hu hv ihu ihv =>
    intro f hf R hR ε hε
    obtain ⟨U,hU⟩ := hu.bounded
    obtain ⟨V,hV⟩ := hv.bounded
    have hU₀ := (norm_nonneg _).trans (hU 0)
    have hV₀ := (norm_nonneg _).trans (hV 0)
    let K := (4 : ℝ)^(r+s)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let δ := ε / (K*(U+V)+1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [ihu hf R (by omega) δ hδ, ihv hf R (by omega) δ hδ] with t ht ht' b
    let T := fieldLocalInput S c.hbar b
    have hU' : ‖T (u t)‖ ≤ U := (T.norm_map _).le.trans (hU t)
    have hV' : ‖T (v t)‖ ≤ V := (T.norm_map _).le.trans (hV t)
    rw [fieldLocalInput_join S c.quantum.ne', fieldRemove_join S hf
      (fieldLocalInput_low S c.quantum.ne' b (hu.low hF t))
      (fieldLocalInput_low S c.quantum.ne' b (hv.low hF t)) hR]
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add
      ((fieldMultiply_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (ht b).le hV' (norm_nonneg _) hδ.le) hK))
      ((fieldMultiply_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hU' (ht' b).le (norm_nonneg _) hU₀) hK))) ?_)
    have he : δ * (K*(U+V)+1) = ε := div_mul_cancel₀ _ (by positivity)
    change K * (δ * V) + K * (U * δ) < ε
    linarith

end QG.Scalar.Scattering
