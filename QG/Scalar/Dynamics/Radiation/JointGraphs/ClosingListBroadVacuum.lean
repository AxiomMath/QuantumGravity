import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadMomentTangent
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerFree
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Closure of the broad vacuum expansion under physical composition and inversion. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open private inverse_scale_column inverse_expansion from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ → ℝ}

/-- The leading map implements a fitted tangent and propagates joint
columns in both directions. The remainder admits a joint correction. -/
def BroadVacuum (x : Realized c) (S : Sectors x.H) (L : ℕ → ℝ)
    (U : ℕ → Unitary x.H x.H) : Prop :=
  let E := S.jointEnergy c.hbar 1
  ∃ V : ℕ → Unitary x.H x.H, FittedTangentAt S V atTop ∧
    (∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))) ∧
    (∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))) ∧
    ForwardExpansion E L U V

private theorem broadVacuum_column_neg {H : Hilbert} {E : Spectrum H}
    {u : ℕ → H.E} (hu : JointColumn E L u) :
    JointColumn E L (fun n => -u n) := by
  simpa only [neg_one_smul] using
    hu.smul (q := fun _ => (-1 : ℂ)) zero_le_one (Eventually.of_forall fun _ => by simp)

private theorem broadVacuum_error_sum {l a : ℝ} (hl : 2 ≤ l) :
    l^(-(a+1)) + l^(-(a+1)) ≤ l^(-a) := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  calc
    _ = 2*l^(-(a+1)) := by ring
    _ ≤ l*l^(-(a+1)) := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl₀.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl₀]
      congr 1
      ring

/-- Expand the second map on the corrected column of the first map. -/
theorem BroadVacuum.trans {U₁ U₂ : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h₁ : BroadVacuum x S L U₁) (h₂ : BroadVacuum x S L U₂) :
    BroadVacuum x S L (fun n => (U₁ n).trans (U₂ n)) := by
  obtain ⟨V₁,hT₁,hF₁,hB₁,hE₁⟩ := h₁
  obtain ⟨V₂,hT₂,hF₂,hB₂,hE₂⟩ := h₂
  refine ⟨fun n => (V₁ n).trans (V₂ n),hT₁.trans hT₂,?_⟩
  refine ⟨fun v hv => hF₂ _ (hF₁ v hv),fun v hv => hB₁ _ (hB₂ v hv),?_⟩
  intro v hv a ha
  have hPrec : 0 < a+1 := by positivity
  obtain ⟨u,hu,hErr₁⟩ := hE₁ v hv (a+1) hPrec
  let w (n : ℕ) := V₁ n (v n) - (L n : ℂ)⁻¹ • u n
  have hw : JointColumn (S.jointEnergy c.hbar 1) L w :=
    (hF₁ v hv).sub (inverse_scale_column hL hu)
  obtain ⟨p,hp,hErr₂⟩ := hE₂ w hw (a+1) hPrec
  have hCorrection := (hF₂ u hu).sub (broadVacuum_column_neg hp)
  refine ⟨fun n => V₂ n (u n) + p n,by simpa only [sub_neg_eq_add] using hCorrection,?_⟩
  filter_upwards [hL.eventually_ge_atTop 2,hErr₁,hErr₂] with n hn hErr₁ hErr₂
  change ‖U₂ n (U₁ n (v n)) -
    (V₂ n (V₁ n (v n)) - (L n : ℂ)⁻¹ • (V₂ n (u n) + p n))‖ ≤ _
  have hLead : V₂ n (V₁ n (v n)) - (L n : ℂ)⁻¹ • (V₂ n (u n) + p n) =
      V₂ n (w n) - (L n : ℂ)⁻¹ • p n := by
    dsimp only [w]
    rw [map_sub,map_smul,smul_add]
    abel
  have hNear : ‖U₂ n (U₁ n (v n)) - U₂ n (w n)‖ ≤ (L n)^(-(a+1)) := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact hErr₁
  rw [hLead]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U₂ n (w n)) _).trans
    ((add_le_add hNear hErr₂).trans (broadVacuum_error_sum hn))

/-- Correct the inverse by applying the forward expansion to the inverse
leading column and solving for the first correction with the opposite sign. -/
theorem BroadVacuum.symm {U : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadVacuum x S L U) :
    BroadVacuum x S L (fun n => (U n).symm) := by
  obtain ⟨V,hT,hF,hB,hE⟩ := h
  refine ⟨fun n => (V n).symm,hT.symm,hB,?_⟩
  refine ⟨fun v hv => hF v hv,?_⟩
  intro v hv a ha
  have hPrec : 0 < a+1 := by positivity
  let w (n : ℕ) := (V n).symm (v n)
  have hw : JointColumn (S.jointEnergy c.hbar 1) L w := hB v hv
  obtain ⟨u,hu,hErr⟩ := hE w hw (a+1) hPrec
  obtain ⟨k,hk⟩ := exists_nat_gt (a+2)
  obtain ⟨p,hp,hApprox⟩ := inverse_expansion hL hB hE k u hu
  refine ⟨fun n => -p n,broadVacuum_column_neg hp,?_⟩
  filter_upwards [hL.eventually_ge_atTop 2,hL.eventually_ge_atTop ((k : ℝ)+1),hErr,hApprox]
    with n hn hBig hErr hApprox
  have hl : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hn
  have hOne : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hn
  have hCancel : V n (w n) = v n := (V n).apply_symm_apply _
  rw [hCancel] at hErr
  change ‖(U n).symm (v n) - (w n - (L n : ℂ)⁻¹ • -p n)‖ ≤ _
  rw [← (U n).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  rw [show v n - U n (w n - (L n : ℂ)⁻¹ • -p n) =
      -(U n (w n) - (v n - (L n : ℂ)⁻¹ • u n) +
        (L n : ℂ)⁻¹ • (U n (p n) - u n)) by
    rw [map_sub,map_smul,map_neg,smul_neg,smul_sub]
    abel]
  rw [norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add hErr ?_).trans (broadVacuum_error_sum hn))
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hl.le]
  have hFactor : (L n)⁻¹ * ((k : ℝ)+1) ≤ 1 := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_one hl).mpr hBig
  calc
    _ ≤ (L n)⁻¹*(((k : ℝ)+1)*(L n)^(1-(k : ℝ))) :=
      mul_le_mul_of_nonneg_left hApprox (inv_nonneg.mpr hl.le)
    _ = ((L n)⁻¹*((k : ℝ)+1))*(L n)^(1-(k : ℝ)) := by ring
    _ ≤ (L n)^(1-(k : ℝ)) := mul_le_of_le_one_left (Real.rpow_nonneg hl.le _) hFactor
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hOne (by linarith)

theorem BroadVacuum.congr {U U' : ℕ → Unitary x.H x.H} (h : BroadVacuum x S L U)
    (hU : ∀ᶠ n in atTop, ∀ v, U n v = U' n v) : BroadVacuum x S L U' := by
  obtain ⟨V,hT,hF,hB,hE⟩ := h
  refine ⟨V,hT,hF,hB,?_⟩
  intro v hv a ha
  obtain ⟨u,hu,hPrice⟩ := hE v hv a ha
  refine ⟨u,hu,?_⟩
  filter_upwards [hU,hPrice] with n hU hPrice
  rwa [← hU]

/-- Exact implementation uses the given unitary as its own leading map. -/
theorem BroadVacuum.exact_of_tangent {U : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (hT : FittedTangentAt S U atTop)
    (hF : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => U n (v n)))
    (hB : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => (U n).symm (v n))) :
    BroadVacuum x S L U := by
  refine ⟨U,hT,hF,hB,?_⟩
  intro v hv a _
  refine ⟨fun n => v n - v n,hv.sub hv,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  simp only [sub_self,smul_zero,sub_zero,norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans hn) _

theorem BroadVacuum.refl (S : Sectors x.H) (hL : Tendsto L atTop atTop) :
    BroadVacuum x S L (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) :=
  BroadVacuum.exact_of_tangent hL (fittedTangentAt_refl S atTop) (fun _ hv => hv) (fun _ hv => hv)

/-- The broad vacuum comparison expressed between laboratory frames. -/
def BroadVacuumTransfer (x : Realized c) (S : Sectors x.H) (L : ℕ → ℝ)
    (a g : ℕ → Amp) (U : ℕ → Unitary x.H x.H) : Prop :=
  BroadVacuum x S L (fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
    (pulseLabFrame x S (L n) (g n)).symm)

theorem BroadVacuumTransfer.trans {a g z : ℕ → Amp} {U₁ U₂ : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h₁ : BroadVacuumTransfer x S L a g U₁)
    (h₂ : BroadVacuumTransfer x S L g z U₂) :
    BroadVacuumTransfer x S L a z (fun n => (U₁ n).trans (U₂ n)) := by
  apply (BroadVacuum.trans hL h₁ h₂).congr
  exact Eventually.of_forall fun n v => by
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

theorem BroadVacuumTransfer.symm {a g : ℕ → Amp} {U : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadVacuumTransfer x S L a g U) :
    BroadVacuumTransfer x S L g a (fun n => (U n).symm) := by
  apply (BroadVacuum.symm hL h).congr
  exact Eventually.of_forall fun n v => by
    simp only [LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply]

theorem BroadVacuumTransfer.refl (S : Sectors x.H) (hL : Tendsto L atTop atTop) (a : ℕ → Amp) :
    BroadVacuumTransfer x S L a a (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
  apply (BroadVacuum.refl S hL).congr
  exact Eventually.of_forall fun n v =>
    ((pulseLabFrame x S (L n) (a n)).symm_apply_apply v).symm

theorem BroadVacuumTransfer.congr {a a' g g' : ℕ → Amp} {U U' : ℕ → Unitary x.H x.H}
    (h : BroadVacuumTransfer x S L a g U) (ha : a =ᶠ[atTop] a') (hg : g =ᶠ[atTop] g')
    (hU : ∀ᶠ n in atTop, ∀ v, U n v = U' n v) : BroadVacuumTransfer x S L a' g' U' := by
  apply BroadVacuum.congr h
  filter_upwards [ha,hg,hU] with n ha hg hU
  intro v
  simp only [LinearIsometryEquiv.trans_apply,ha,hg,hU]

end QG.Scalar.Dynamics.Radiation
