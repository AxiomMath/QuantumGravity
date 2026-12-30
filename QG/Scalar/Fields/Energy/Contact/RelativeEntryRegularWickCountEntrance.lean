import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBand
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCutFactor

/-! First-order comparison of the cut Weyl and ordinary entrance in joint energy and occupation graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private response_annular_budget_bounds response_annular_log_pow_div
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-- The vacuum has zero free energy and zero occupation on the same carrier. -/
theorem relativeEntry_vacuum_joint_graph {H : Hilbert} (S : Sectors H) (h p : ℝ) :
    Graph ((S.jointEnergy h 1).power p) S.vac S.vac := by
  apply ((shellEnergy h 1).spectral_graph S (powerMeas p) _ _).mpr
  intro n
  by_cases hn : n = 0
  · subst n
    exact ae_of_all _ fun k => by simp [shellEnergy, powerSymbol]
  · filter_upwards [vacuum_positive (S.fock h) hn] with k hk
    change S.wave n S.vac k = 0 at hk
    rw [hk, smul_zero]

private theorem ordinary_entrance_joint_power_bound {H : Hilbert} (c : Constants) (S : Sectors H)
    (m : ℕ) : ∃ C > 0, ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (m+1)) f) →
      ∀ (s : ℝ) {v u : H.E}, Graph ((S.jointEnergy c.hbar 1).power m) v u →
        (S.jointEnergy c.hbar 1).graphBound m (S.displacement (s • f) v)
          (Real.exp (C * normAmp (weightAmp (labelWeight (m+1)) f) * |s|) * ‖u‖) := by
  obtain ⟨C, hC, hReal⟩ := ordinary_linear_graph_on_scale S c.quantum (S.jointScale c.quantum zero_le_one) m
  refine ⟨C, hC, ?_⟩
  intro f hf hw s v u hv
  have hE := S.joint_nonnegative c.quantum zero_le_one
  by_cases hm : m = 0
  · subst m
    rw [Nat.cast_zero] at hv ⊢
    have he := (powerZero (S.jointEnergy c.hbar 1) v u).mp hv
    refine ⟨_, (powerZero (S.jointEnergy c.hbar 1) _ _).mpr rfl, ?_⟩
    rw [LinearIsometryEquiv.norm_map, he]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by unfold normAmp; positivity))
  · obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
    obtain ⟨T, _, Q, _, _, hQ, hT, _, hComm⟩ := hReal hf hw hX
    obtain ⟨z, hz, hzn⟩ := propagate_inverse hE hX (ordinary_line S hf) m
      (Nat.pos_of_ne_zero hm) T Q hT hComm s u
    rw [← (graphInverse_iff hE m _ _).mp hv] at hz
    exact ⟨z, (graphInverse_iff hE m _ _).mpr hz, hzn.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hQ (abs_nonneg _))) (norm_nonneg _))⟩

set_option maxHeartbeats 1800000 in
/-- The exact cut Weyl line minus the ordinary coherent line, with both
quadratures and the scalar phase retained. The estimate holds on each
fixed comoving joint energy and occupation graph, uniformly over the given annulus,
amplitude bounds and bounded signed strengths. -/
theorem relativeEntry_cut_minus_ordinary_joint_graph {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 0 ≤ R₀)
    (m : ℕ) {B₀ N : ℝ} (hB₀ : 0 ≤ B₀) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ B : WhiteBasis, ∀ {f : Amp}, Amplitude f →
      (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ R₀) → f k = 0) →
      normAmp f ≤ N → Amplitude (weightAmp (labelWeight (m+1)) f) →
      normAmp (weightAmp (labelWeight (m+1)) f) ≤ N →
      ∀ b : ℝ, |b| ≤ B₀ → (S.jointEnergy c.hbar 1).graphBound m
        ((S.scaling L).symm (A.W S B (dilate L (b • f)) S.vac) - S.displacement (b • f) S.vac)
        (C * rareReturn_annularLog δ L^(2*(m+3)+5) / L * |b|) := by
  obtain ⟨Cq, hCq, hQuadratic⟩ := relativeEntry_annular_quadratic_jointGraph A S hδ hR₀
  obtain ⟨Cd, hCd, hDrift⟩ := rareReturn_annular_drift A hδ hR₀
  obtain ⟨Cs, hCs, hScalar⟩ := rareReturn_annular_linear_contraction A hδ hR₀
  obtain ⟨Cl, hCl, hLinear⟩ := relativeEntry_annular_comoving_joint_displacement S c.quantum
  obtain ⟨Co, hCo, hOrd⟩ := ordinary_entrance_joint_power_bound c S m
  let τ := -1 / c.hbar
  let K₀ := 2*(2 + 2/δ + (4*Real.pi/3) + 2*(1+R₀))
  let n := 2*(m+3)+5
  let J := 2*N
  let Dq := (Cq m + Cq (m+1))*J * |τ| * K₀^n
  let Dd := Cl m * 3*Cd * |τ| * J^2*B₀*K₀^n
  let Ds := |τ| * Cs*J^3*B₀^2*K₀^n
  let D := 1 + Dq + Dd + Ds
  have hK₀ : 1 ≤ K₀ := by
    dsimp [K₀]
    linarith only [div_pos (by norm_num : (0:ℝ)<2) hδ, Real.pi_pos, hR₀]
  have hKnonneg : 0 ≤ K₀ := zero_le_one.trans hK₀
  have hJ : 0 ≤ J := mul_nonneg (by norm_num) hN
  have hKpow : 0 ≤ K₀^n := pow_nonneg hKnonneg _
  have hCqSum : 0 ≤ Cq m + Cq (m+1) := add_nonneg (hCq m).le (hCq (m+1)).le
  have hDq₀ : 0 ≤ Dq := mul_nonneg (mul_nonneg (mul_nonneg hCqSum hJ) (abs_nonneg _)) hKpow
  have hDd₀ : 0 ≤ Dd := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (hCl m).le (by norm_num)) hCd.le) (abs_nonneg _))
    (sq_nonneg _)) hB₀) hKpow
  have hDs₀ : 0 ≤ Ds := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg _) hCs.le) (pow_nonneg hJ _)) (sq_nonneg _)) hKpow
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hDq₀) hDd₀) hDs₀
  have hDq_le : Dq ≤ D :=
    (le_add_of_nonneg_left zero_le_one).trans ((le_add_of_nonneg_right hDd₀).trans
      (le_add_of_nonneg_right hDs₀))
  have hDd_le : Dd ≤ D :=
    (le_add_of_nonneg_left (add_nonneg zero_le_one hDq₀)).trans
      (le_add_of_nonneg_right hDs₀)
  have hDs_le : Ds ≤ D :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one hDq₀) hDd₀)
  let cost (L : ℝ) := D * rareReturn_annularLog δ L^n / L
  have hSmall : ∀ᶠ L : ℝ in atTop, cost L * B₀ ≤ 1 := by
    have hlim := (response_annular_log_pow_div hδ n).const_mul (D * B₀)
    rw [mul_zero] at hlim
    have hev := hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [hev] with L hL
    have he : cost L * B₀ = D * B₀ * (rareReturn_annularLog δ L^n / L) := by
      change D * rareReturn_annularLog δ L^n / L * B₀ = _
      rw [div_mul_eq_mul_div, mul_right_comm D, mul_div_assoc]
    exact he.trans_le hL.le
  have hExpSum : 0 < Real.exp 2 + Real.exp 1 + 1 :=
    add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) zero_lt_one
  refine ⟨Real.exp (Co*N*B₀)*(Real.exp 2 + Real.exp 1 + 1)*D,
    mul_pos (mul_pos (Real.exp_pos _) hExpSum) hD, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hSmall] with L hL hsmall
  intro B f hf hSupp hfn hw hwn b hb
  let E := (S.jointEnergy c.hbar 1)
  have hE := S.joint_nonnegative c.quantum zero_le_one
  let g := dilate L (b • f)
  have hbf : Amplitude (b • f) := line_valid hf b
  have hg : Amplitude g := dilate_valid hL hbf
  let d := shift g
  let P := A.form d
  let Q := P.quadraticPart.pullback (dilationFrame hL)
  let Hlog := rareReturn_annularLog δ L
  let r := δ/(2*Hlog)
  let R := 2*(1+R₀)*Hlog
  let Z := K₀ * Hlog
  have hH : 1 ≤ Hlog := le_max_left _ _
  have hr : 0 < r := by dsimp [r]; positivity [zero_lt_one.trans_le hH]
  have hR : 0 ≤ R := by dsimp [R]; positivity [zero_lt_one.trans_le hH]
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hK₀ hH
  have hd : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R₀/L) → frameRep d k = 0 := by
    apply shift_support hg
    intro k hk
    have hfz : f (L • k) = 0 := by
      apply hSupp
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      intro hone
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hone.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hone.2)⟩
    funext i
    simp [g, dilate, hfz]
  have hNorm : ‖d‖ ≤ J * |b| := by
    have h := shift_bound hg
    change ‖d‖ ≤ 2 * normAmp g at h
    rw [show normAmp g = |b| * normAmp f from relativeEntry_dilate_strength_norm hL hf b] at h
    calc
      _ ≤ 2 * (|b| * normAmp f) := h
      _ ≤ 2 * (|b| * N) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfn (abs_nonneg _)) (by norm_num)
      _ = J * |b| := by dsimp only [J]; ac_rfl
  let qWeight (j : ℕ) := ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / Real.sqrt (r^3)
  let Kq (j : ℕ) := Cq j * ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / (L * Real.sqrt (r^3)) * ‖d‖
  have hQ : Q.GraphControl S B E Kq := hQuadratic hL d B hd
  have hH₀ : 0 ≤ Hlog := zero_le_one.trans hH
  have hCost₀ : 0 ≤ cost L := div_nonneg (mul_nonneg hD.le (pow_nonneg hH₀ _)) hL.le
  have hCommon₁ : cost L * |b| ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb hCost₀).trans hsmall
  have hqBudget (j : ℕ) (hj : j ≤ m+1) : qWeight j ≤ Z^n := by
    have h := (response_annular_budget_bounds hδ hR₀ hH j).1
    change qWeight j ≤ Z^(2*(j+2)+5) at h
    exact h.trans (pow_le_pow_right₀ hZ (by dsimp [n]; omega))
  have hDq (j : ℕ) (hj : j ≤ m+1) (hj' : Cq j ≤ Cq m + Cq (m+1)) :
      Kq j * |τ| ≤ cost L * |b| := by
    have hz : Z^n = K₀^n * Hlog^n := mul_pow _ _ _
    have hWeight := hqBudget j hj
    have hW₀ : 0 ≤ qWeight j := by dsimp only [qWeight]; positivity
    calc
      _ = Cq j * (qWeight j / L) * ‖d‖ * |τ| := by
        dsimp only [Kq, qWeight]
        rw [div_div, ← mul_div_assoc, mul_comm (Real.sqrt (r^3)) L]
        simp only [mul_assoc]
      _ ≤ (Cq m + Cq (m+1)) * (Z^n / L) * (J * |b|) * |τ| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hj' (div_le_div_of_nonneg_right hWeight hL.le)
            (div_nonneg hW₀ hL.le) hCqSum)
            hNorm (norm_nonneg _) (mul_nonneg hCqSum (div_nonneg
              (pow_nonneg (zero_le_one.trans hZ) _) hL.le))) (abs_nonneg _)
      _ = Dq * Hlog^n / L * |b| := by
        rw [hz]
        simp only [Dq, div_eq_mul_inv]
        ac_rfl
      _ ≤ cost L * |b| := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDq_le
          (pow_nonneg (zero_le_one.trans hH) _)) hL.le) (abs_nonneg _)
  have hQm := hDq m (Nat.le_succ _) (le_add_of_nonneg_right (hCq (m+1)).le)
  have hQm₁ := hDq (m+1) le_rfl (le_add_of_nonneg_left (hCq m).le)
  let q := Q.action S B τ S.vac
  obtain ⟨uq, huq, hNuq⟩ := hQ.action_bound hE (m+1) τ (relativeEntry_vacuum_joint_graph S c.hbar _)
  have huqN : ‖uq‖ ≤ Real.exp 1 := by
    rw [S.vac_norm, mul_one] at hNuq
    exact hNuq.trans (Real.exp_le_exp.mpr (hQm₁.trans hCommon₁))
  obtain ⟨zq, hzq, hNzq⟩ := hQ.action_sub_bound hE m τ
    (relativeEntry_vacuum_joint_graph S c.hbar ↑(m+1))
  have hqN : ‖zq‖ ≤ Real.exp 1 * (cost L * |b|) := by
    rw [S.vac_norm, mul_one] at hNzq
    refine hNzq.trans ?_
    calc
      _ = Real.exp (Kq m * |τ|) * (Kq m * |τ|) := by ac_rfl
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (hQm.trans hCommon₁)) hQm
        (mul_nonneg (hQ.nonneg m) (abs_nonneg _)) (Real.exp_nonneg _)
  let U := S.scaling L
  let v := U.symm (S.M (P.drift τ) (U q))
  have hDform := (hDrift hL d B hd τ 0).1
  have hDsupport : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep (P.drift τ) k = 0 := by
    have he : r/L = δ/(2*L*Hlog) := by
      dsimp only [r]
      rw [div_div, mul_right_comm (2 : ℝ) Hlog L]
    simpa only [r, he, P, d, R, Hlog] using hDform.1
  let V := (1+R)^(m+1) * (1+r^(-3/4 : ℝ))
  have hV : 0 ≤ V := mul_nonneg (pow_nonneg (add_nonneg zero_le_one hR) _)
    (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _))
  let Kd := Cl m * V * ‖P.drift τ‖
  have hKd : 0 ≤ Kd := mul_nonneg (mul_nonneg (hCl m).le hV) (norm_nonneg _)
  have hDb : Kd ≤ cost L * |b| := by
    have hW := (response_annular_budget_bounds hδ hR₀ hH m).2
    change V * Hlog^4 ≤ Z^(m+6) at hW
    have hW' := hW.trans (pow_le_pow_right₀ hZ (by dsimp [n]; omega : m+6 ≤ n))
    have hDr : ‖P.drift τ‖ ≤ 3*(Cd*Hlog^4/L) * |τ| *‖d‖^2 := hDform.2
    have hpow : ‖d‖^2 ≤ J^2 * (B₀ * |b|) := by
      calc
        _ ≤ (J * |b|)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
        _ = J^2 * (|b| * |b|) := by rw [mul_pow, pow_two |b|]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (sq_nonneg _)
    have hFixed : 0 ≤ Cl m * 3*Cd * |τ| * J^2*B₀ / L :=
      div_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hCl m).le (by norm_num)) hCd.le)
          (abs_nonneg _)) (sq_nonneg _)) hB₀) hL.le
    have hDrCoeff : 0 ≤ 3*(Cd*Hlog^4/L)*|τ| :=
      mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg hCd.le (pow_nonneg hH₀ _)) hL.le)) (abs_nonneg _)
    calc
      _ ≤ Cl m * V * (3*(Cd*Hlog^4/L)*|τ| * (J^2*(B₀*|b|))) :=
        mul_le_mul_of_nonneg_left (hDr.trans (mul_le_mul_of_nonneg_left hpow hDrCoeff))
          (mul_nonneg (hCl m).le hV)
      _ = (Cl m * 3*Cd * |τ| * J^2*B₀ / L) * (V*Hlog^4) * |b| := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ (Cl m * 3*Cd * |τ| * J^2*B₀ / L) * Z^n * |b| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW' hFixed) (abs_nonneg _)
      _ = Dd * Hlog^n / L * |b| := by
        rw [show Z^n = K₀^n*Hlog^n from mul_pow _ _ _]
        simp only [Dd, div_eq_mul_inv]
        ac_rfl
      _ ≤ cost L * |b| := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDd_le
          (pow_nonneg (zero_le_one.trans hH) _)) hL.le) (abs_nonneg _)
  have hDriftGraph : E.graphBound m (v-q) (Real.exp Kd * Kd * ‖uq‖) := by
    simpa only [one_smul, abs_one, one_mul, mul_one] using
      hLinear B hL hr hR (P.drift τ) hDsupport m 1 (v := q) (u := uq) huq
  obtain ⟨zd, hdGraph, hNzd⟩ := hDriftGraph
  have hDnorm : ‖zd‖ ≤ Real.exp 2 * (cost L * |b|) := by
    have hLexp := Real.exp_le_exp.mpr (hDb.trans hCommon₁)
    calc
      ‖zd‖ ≤ Real.exp Kd * Kd * ‖uq‖ := hNzd
      _ ≤ Real.exp 1 * (cost L * |b|) * Real.exp 1 :=
        mul_le_mul (mul_le_mul hLexp hDb hKd (Real.exp_nonneg _)) huqN
          (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hCost₀ (abs_nonneg _)))
      _ = (Real.exp 1 * Real.exp 1) * (cost L * |b|) := mul_right_comm _ _ _
      _ = _ := by rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
  let phase := wave τ P.r
  have hphase : ‖phase - 1‖ ≤ cost L * |b| := by
    have hSc := (hScalar hL d B hd).1 d d
    have hPR : |P.r| ≤ Cs*Hlog^4/L*‖d‖^3 := by
      rw [show P.r = A.A d d d by exact A.form_r d, ← Real.norm_eq_abs]
      exact hSc.trans_eq (by rw [pow_succ ‖d‖ 2, pow_two ‖d‖]; ac_rfl)
    have hpow : ‖d‖^3 ≤ J^3 * (B₀^2 * |b|) := by
      calc
        _ ≤ (J * |b|)^3 := pow_le_pow_left₀ (norm_nonneg _) hNorm 3
        _ = J^3 * (|b|^2 * |b|) := by rw [mul_pow, pow_succ |b| 2]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hb 2) (abs_nonneg _)) (pow_nonneg hJ _)
    have hwave : ‖phase - 1‖ ≤ |τ|  * |P.r| := by
      simpa [phase, wave] using wave_sub_bound τ P.r 0
    have hP₂ : Hlog^4 ≤ Z^n := by
      refine (pow_le_pow_left₀ (zero_le_one.trans hH) ?_ 4).trans (pow_le_pow_right₀ hZ (by dsimp [n]; omega))
      exact le_mul_of_one_le_left (zero_le_one.trans hH) hK₀
    have hScalarCost : 0 ≤ Cs*Hlog^4/L :=
      div_nonneg (mul_nonneg hCs.le (pow_nonneg hH₀ _)) hL.le
    have hFixed : 0 ≤ |τ| * Cs * J^3 * B₀^2 / L :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hCs.le)
        (pow_nonneg hJ _)) (sq_nonneg _)) hL.le
    calc
      _ ≤ |τ|  * |P.r| := hwave
      _ ≤ |τ| * (Cs*Hlog^4/L * (J^3 * (B₀^2 * |b|))) :=
        mul_le_mul_of_nonneg_left (hPR.trans (mul_le_mul_of_nonneg_left hpow hScalarCost))
          (abs_nonneg _)
      _ = (|τ| * Cs * J^3 * B₀^2 / L) * Hlog^4 * |b| := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ (|τ| * Cs * J^3 * B₀^2 / L) * Z^n * |b| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP₂ hFixed) (abs_nonneg _)
      _ = Ds * Hlog^n / L * |b| := by
        rw [show Z^n = K₀^n*Hlog^n from mul_pow _ _ _]
        simp only [Ds, div_eq_mul_inv]
        ac_rfl
      _ ≤ cost L * |b| := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDs_le
          (pow_nonneg (zero_le_one.trans hH) _)) hL.le) (abs_nonneg _)
  obtain ⟨z, hz, hzN₀⟩ := relativeEntry_wick_factor_defect E m
    (relativeEntry_vacuum_joint_graph S c.hbar m) S.vac_norm (waveNorm τ P.r)
    ⟨zq, hzq, hqN⟩ ⟨zd, hdGraph, hDnorm⟩ hphase
  have hzN : ‖z‖ ≤ (Real.exp 2 + Real.exp 1 + 1) * (cost L * |b|) :=
    hzN₀.trans_eq (by rw [add_mul, add_mul, one_mul])
  have hActual : U.symm (A.W S B g S.vac) - S.displacement (b • f) S.vac =
      S.displacement (b • f) (phase • v - S.vac) :=
    relativeEntry_cut_factor A S B hL hbf
  obtain ⟨a, ha, hna⟩ := hOrd hf hw b hz
  rw [hActual]
  refine ⟨a, ha, hna.trans ?_⟩
  calc
    _ ≤ Real.exp (Co*N*B₀) * ((Real.exp 2 + Real.exp 1 + 1) * (cost L * |b|)) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul
        (mul_le_mul_of_nonneg_left hwn hCo.le) hb (abs_nonneg _)
        (mul_nonneg hCo.le hN))) hzN (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by simp only [cost, n, div_eq_mul_inv, mul_assoc]

end QG.Scalar.Fields
