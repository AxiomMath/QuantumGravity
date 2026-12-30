import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseDilation
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePolynomialGraph

/-! Polynomial graph control of the quadratic part of the physical cut impulse. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants}

set_option maxHeartbeats 650000 in
theorem shifted_annular_quadratic_integer (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ {L : ℝ} (hL : 0 < L) (B : WhiteBasis)
      {t s : ℝ}, |t| ≤ T → 0 ≤ s →
      ∀ {v z : H.E},
        Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power m) v z →
        (impulseShiftedEnergy (S.fock c.hbar).energy s).graphBound m
          ((responseLargeKickQuadratic a hL f).action S B t v)
          (C * rareReturn_annularLog δ L ^ (2*(2*(m+2)+5)*m) * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  let n := 2*(m+2)+5
  obtain ⟨δ,hδ,K,hK,hGraph⟩ := response_large_annular_quadratic_graph_at a S hf
  let C := 1 + ∑ j ∈ Finset.range (m+1), K j
  have hC : 0 < C := by
    change 0 < 1 + ∑ j ∈ Finset.range (m+1), K j
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hK j).le)
  have hKC (j : ℕ) (hj : j ≤ m) : K j ≤ C :=
    (Finset.single_le_sum (f := K) (fun i _ => (hK i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
  let D := (1 + Real.exp 1 ^ 2) * (1 + T*C)^2
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hT hC.le)))
  refine ⟨δ,hδ,2^m*(D^m+1),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro L hL B t s ht hs v z hz
  let P := responseLargeKickQuadratic a hL f
  let hlog := rareReturn_annularLog δ L
  let k := C * hlog^n
  have hlog₁ : 1 ≤ hlog := le_max_left _ _
  have hlog₀ := zero_lt_one.trans_le hlog₁
  have hk : 0 < k := mul_pos hC (pow_pos hlog₀ _)
  let p₀ := k⁻¹
  have hp₀ : 0 < p₀ := inv_pos.mpr hk
  have hi (u : ℝ) : (P.action S B u).symm = P.action S B (-u) := by
    ext w
    apply (P.action S B u).injective
    rw [LinearIsometryEquiv.apply_symm_apply, P.group, add_neg_cancel, P.action_zero]
  have hSmall (j : ℕ) (hj : j ≤ m) (p : ℝ) (hp : |p| = p₀) {v' z' : H.E}
      (hz' : Graph (E.power j) v' z') : E.graphBound j (P.action S B p v') (Real.exp 1 * ‖z'‖) := by
    obtain ⟨y,hy,hyN⟩ := hGraph j hL B p hz'
    have hn : 2*(j+2)+5 ≤ n := by dsimp [n]; omega
    have hn' : hlog^(2*(j+2)+5) ≤ hlog^n := pow_le_pow_right₀ hlog₁ hn
    have hbound : K j * hlog^(2*(j+2)+5) * |p| ≤ 1 := by
      rw [hp]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul (hKC j hj) hn' (pow_nonneg hlog₀.le _) hC.le) hp₀.le).trans_eq ?_
      exact mul_inv_cancel₀ hk.ne'
    exact ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound) (norm_nonneg _))⟩
  have hP (v₁ z₁ : H.E) (hz₁ : Graph (E.power m) v₁ z₁) :
      E.graphBound m (P.action S B t v₁) (D^m*hlog^(2*n*m)*‖z₁‖) := by
    obtain ⟨y,hy,hyN⟩ := response_quadratic_energy_interpolate E hE
      (P.action S B) hi p₀ hp₀ (Real.exp 1) (Real.one_le_exp zero_le_one)
      m hSmall (response_large_annular_first_energy_interpolation a S hf hL B hp₀.ne') t hz₁
    refine ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have htDiv : |t/p₀| ≤ T*C*hlog^n := by
      rw [abs_div, abs_of_pos hp₀, show p₀ = k⁻¹ from rfl, div_inv_eq_mul]
      exact (mul_le_mul_of_nonneg_right ht hk.le).trans_eq (by dsimp [k]; ring)
    have htOne : 1 + |t/p₀| ≤ (1+T*C)*hlog^n := by
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ hlog₁) htDiv
    have hfactor :
        (1 + Real.exp 1^2) * (1 + |t/p₀|)^2 ≤ D*hlog^(2*n) := by
      calc
        _ ≤ (1 + Real.exp 1^2) * ((1+T*C)*hlog^n)^2 := by gcongr
        _ = _ := by dsimp only [D]; rw [mul_pow, ← pow_mul, Nat.mul_comm 2 n]; ring
    calc
      _ ≤ (D*hlog^(2*n))^m := pow_le_pow_left₀ (by positivity) hfactor m
      _ = _ := by rw [mul_pow, ← pow_mul]
  obtain ⟨y,hy,hyN⟩ := impulse_shift_of_power_bound hE hs m (P.action S B t)
    (show 0 ≤ D^m*hlog^(2*n*m) by positivity) hP hz
  refine ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  change _ ≤ 2^m*(D^m+1)*hlog^(2*n*m)
  rw [mul_assoc (2^m) (D^m+1), add_mul (D^m) 1, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (one_le_pow₀ hlog₁)) (by positivity)

theorem impulse_annular_log_bound {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ L ≥ (1 : ℝ), rareReturn_annularLog δ L ^ m ≤ C*L^ε := by
  let a := 1+2/δ
  let p := ε/(m+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  let K := 1+(2+a)^p/p
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K^m,one_le_pow₀ hK,fun L hL => ?_⟩
  have hLp := zero_lt_one.trans_le hL
  have hArg : 1 ≤ 2+a*L := by nlinarith [mul_nonneg ha.le hLp.le]
  have hLog : 0 ≤ Real.log (2+a*L) := Real.log_nonneg hArg
  have hLog' : Real.log (2+a*L) ≤ ((2+a)^p/p)*L^p := by
    refine (Real.log_le_rpow_div (zero_le_one.trans hArg) hp).trans ?_
    rw [show (2+a)^p/p*L^p = ((2+a)*L)^p/p by
      rw [Real.mul_rpow (by positivity) hLp.le]; ring]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hArg)
      (by nlinarith) hp.le) hp.le
  have hBase := Real.one_le_rpow hL hp.le
  have hMax : rareReturn_annularLog δ L ≤ K*L^p := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hK hBase
    · exact ((Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩ :
        Real.sqrt (Real.log (2+a*L)) ≤ 1+Real.log (2+a*L))).trans (by
          change 1+Real.log (2+a*L) ≤ (1+(2+a)^p/p)*L^p
          exact (add_le_add hBase hLog').trans_eq (by ring))
  have hpM : p*(m : ℝ) ≤ ε := by
    have he : p*((m : ℝ)+1) = ε := by dsimp [p]; field_simp
    linarith
  calc
    _ ≤ (K*L^p)^m := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hMax m
    _ = K^m*L^(p*(m : ℝ)) := by
      rw [mul_pow, show (L^p)^m = L^(p*(m : ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hpM) (by positivity)

end QG.Scalar.Dynamics.Radiation
