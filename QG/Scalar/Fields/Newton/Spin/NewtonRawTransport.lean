import QG.Scalar.Fields.Newton.Profiles.NewtonPhysicalCut
import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation
import QG.Scalar.Fields.Newton.Spin.NewtonRawRate
import QG.Scalar.Fields.Newton.Spin.NewtonWindowColumn
import QG.Scalar.Fields.Newton.Spin.NewtonCountWindow

/-! The normalized incoming column and the loss in returning to the physical scale. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem newton_count_cut (x : Realized c) (j : ℕ) (a : ℝ) {r : ℝ}
    (hr : 0 < r) (u : x.H.E) :
    let w := (x.F.scaling r).symm u
    let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
    ‖w - W w‖ ≤ 2 * ‖u - x.F.energy.P (Iic (c.mass*(4*a*r))) u‖ := by
  intro w W
  let P := x.F.energy.P (Iic (c.mass*(4*a*r^2)))
  have hFix : W (P w) = P w := by
    have hW : W = trialAnnularCountWindow x.F (trialPhysicalAnnulus_measurable c j 1)
        (trialAnnularEnergyWindow j a) r := by
      simp only [W, newtonCountWindow, Nat.cast_zero, zero_div, add_zero]
    rw [hW]
    exact DFunLike.congr_fun (trialStageAnnularEnergyWindow_energyCut x j (a := a) hr) w
  have hTail : ‖w - P w‖ = ‖u - x.F.energy.P (Iic (c.mass*(4*a*r))) u‖ := by
    dsimp only [P,w]
    rw [show c.mass*(4*a*r^2) = r * (c.mass*(4*a*r)) by ring,
      trialFockScaling_energy x hr, ← map_sub, LinearIsometryEquiv.norm_map]
  have hW : ‖W‖ ≤ 1 := newtonCountWindow_norm_le _ _ _ _ _ _
  rw [← hTail,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P w) _).trans (add_le_add le_rfl ?_)
  nth_rw 1 [← hFix]
  rw [← map_sub]
  exact ((W.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hW)).trans_eq
    (norm_sub_rev _ _)

private theorem newton_tail_rate {L B r : ℝ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (hr : 0 < r) (hrB : r ≤ B * L) : 2 * (L ^ 10)⁻¹ ≤ B ^ 16 / r := by
  have hL₁ : 1 ≤ L := by linarith
  have hB₀ := zero_lt_one.trans_le hB
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hr]
  have hB' : B ≤ B ^ 16 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (by decide : (1:ℕ) ≤ 16)
  have hL' := pow_le_pow_right₀ hL₁ (by decide : (2:ℕ) ≤ 10)
  calc
    _ ≤ L * (B * L) := mul_le_mul hL hrB hr.le (zero_le_one.trans hL₁)
    _ = B * L ^ 2 := by ring
    _ ≤ _ := mul_le_mul hB' hL' (sq_nonneg _) (by positivity)

set_option maxHeartbeats 1200000 in
/-- The incident column in the annular frame has both the first graph
bound and the count tail required for a Wick comparison. One price
covers every operator between the two physical cuts at this radius. -/
theorem newton_raw_transport (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {A B a b : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := normAmp (toEnergy c f)^2
      b ≤ e → ∀ (j : ℕ) {r C : ℝ}, 0 < r → L ≤ A*r → r ≤ B*L → 0 < C → C^8192 ≤ r →
      movingOrderedWaitTaylorMassProfile c a (L/r*e) ≠ 0 →
      ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
      let u := S.scaling L (S.displacement (L • f) v)
      let v' := S.scaling (L/r) v
      let u' := S.displacement (r • newtonShellLabel f L r) v'
      let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
      let P := x.F.energy.P (Iic (c.mass*(4*a*r)))
      (S.fock c.hbar).energy.graphBound 1 v' (B^16*N) ∧
      ‖u' - W u'‖ ≤ B^16*N/r ∧
      ∀ {T : Op x.H} {t : ℝ}, ‖T‖ ≤ C → |t| ≤ C →
        ‖T u' - t • u'‖ ≤ C/r * (B^16*N) →
        ‖(P * carry (x.F.scaling r) T * P) u - t • u‖ ≤ L^(-1+5/4096:ℝ)*N := by
  filter_upwards [newton_physical_cut (c := c) S ha hb, newton_raw_rate hA hB,
    eventually_ge_atTop (2 : ℝ)] with L hCut hRate hL
  intro f hf hfW hE h₁₇ e he j r C hr hLo hHi hC hPrice hSupport v N hv u v' u' W P
  have hL₀ : 0 < L := by linarith
  have hB₀ := zero_lt_one.trans_le hB
  obtain ⟨z,hz,hzN⟩ := hv
  have hN := (norm_nonneg z).trans hzN
  have hTail : ‖u - P u‖ ≤ (L^10)⁻¹ * N := by
    dsimp only [P]
    rw [hFree]
    exact (hCut hf hfW hE h₁₇ he hr hSupport hz).trans
      (mul_le_mul_of_nonneg_left hzN (by positivity))
  have hDil : (x.F.scaling r).symm u = u' := by
    rw [hFree]
    exact newton_shell_dilation S hL₀ hr hf v
  refine ⟨?_,?_,?_⟩
  · obtain ⟨y,hy,hyn⟩ := newton_shell_dilation_graph (c := c) S hL₀ hr hB hHi hz
    obtain ⟨w,hw,hwn⟩ := powerMono (S.energyScale c.quantum).nonnegative
      (by norm_num : (1:ℝ) ≤ 16) hy
    exact ⟨w,hw,hwn.trans (hyn.trans (mul_le_mul_of_nonneg_left hzN (by positivity)))⟩
  · rw [← hDil]
    refine (newton_count_cut x j a hr u).trans
      ((mul_le_mul_of_nonneg_left hTail (by norm_num)).trans ?_)
    rw [← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (newton_tail_rate hL hB hr hHi) hN
  · intro T t hT ht hCol
    have hI : IsIdempotentElem P := by
      show P * P = P
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hI, x.F.energy.symm _ measurableSet_Iic⟩
    rw [← hDil] at hCol
    refine (newton_window_column (x.F.scaling r) hP hT hTail hCol).trans ?_
    have h := mul_le_mul_of_nonneg_right (hRate r C hr hC hLo hHi hPrice) hN
    rw [add_mul, mul_assoc, mul_assoc] at h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl ht) (by positivity))) h

end QG.Scalar.Fields
