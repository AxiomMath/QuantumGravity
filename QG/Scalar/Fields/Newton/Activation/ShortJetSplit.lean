import QG.Scalar.Fields.Newton.Activation.ShortJetAlgebra

/-! On the common energy cut a bound at the highest order pays every
lower error, using the operator norm on the complementary cut. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {J : Spectrum H} {L : ℝ}

theorem shortWeight_zero (L : ℝ) (v : movingEnergyCore J) :
    shortWeight J L 0 v = ‖v.val‖ := by
  have hv : movingCorePower J 0 v = v.val := by
    apply graphUnique (movingCorePower_graph J 0 v)
    simpa only [Nat.cast_zero] using (powerZero J v.val v.val).mpr rfl
  rw [shortWeight,mul_zero,pow_zero,one_mul,hv]

theorem short_weight_split (hJ : J.nonnegative) (hL : 1 ≤ L) (m : ℕ)
    (v : movingEnergyCore J) :
    ∃ l h : movingEnergyCore J, v = l+h ∧ ‖h.val‖ ≤ shortWeight J L m v ∧
      ∀ k : ℕ, m ≤ k → shortWeight J L k l ≤ shortWeight J L m v := by
  obtain ⟨l,h,e,lo,hi⟩ := newton_jet_split J hJ hL m v
  refine ⟨l,h,e,?_,lo⟩
  rw [← shortWeight_zero L h]
  exact hi 0 (Nat.zero_le _)

/-- A single error on the top graph suffices for a simultaneous
replacement. The high part costs the two original operator bounds. -/
theorem ShortJets.approx {q : ℕ} {S : Sectors H} {c : Constants} {f : Amp}
    {T Y : Op H} {t : Amp → ℝ} {A B C : ℝ}
    (h : ShortJets q S c L f T t C) (hY : ‖Y‖ ≤ B) (hA : 0 ≤ A)
    (error : let J := S.jointEnergy c.hbar 1
      let V := (S.displacement (L • f)).trans (S.scaling L)
      ∀ v : movingEnergyCore J,
        ‖Y (V v.val) - T (V v.val)‖ ≤ A * shortWeight J L (q+1) v) :
    ShortJets q S c L f Y t (A + (B+C) + C) := by
  let J := S.jointEnergy c.hbar 1
  let V := (S.displacement (L • f)).trans (S.scaling L)
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hB := (norm_nonneg Y).trans hY
  have hC := h.nonneg
  have hBC : 0 ≤ B+C := add_nonneg hB hC
  have hBig : C ≤ A + (B+C) + C := le_add_of_nonneg_left (add_nonneg hA hBC)
  refine ⟨h.1,fun m hm => ?_⟩
  have jet := h.2 m hm
  refine ⟨hY.trans (by linarith only [hC,hA]),jet.scalar.trans hBig,?_⟩
  intro v
  obtain ⟨w,r,b⟩ := jet.step v
  refine ⟨w,?_,b.trans (mul_le_mul_of_nonneg_right hBig (shortWeight_nonneg h.1 _ _))⟩
  obtain ⟨l,u,e,hi,lo⟩ := short_weight_split hJ h.1 (m+1) v
  have bound : ‖Y (V v.val) - T (V v.val)‖ ≤ (A + (B+C)) * shortWeight J L (m+1) v := by
    have ht : ‖Y - T‖ ≤ B+C := (norm_sub_le _ _).trans (add_le_add hY jet.op)
    have hhi := (Y-T).le_of_opNorm_le ht (V u.val)
    rw [V.norm_map,sub_apply] at hhi
    have hlow := (error l).trans (mul_le_mul_of_nonneg_left (lo _ (Nat.succ_le_succ hm)) hA)
    have hhigh := hhi.trans (mul_le_mul_of_nonneg_left hi hBC)
    conv_lhs => rw [e,Submodule.coe_add,map_add,map_add,map_add,add_sub_add_comm]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hlow hhigh)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add bound r)

end QG.Scalar.Fields
