import QG.Scalar.Fields.SplitStress.LabSplitNormal

/-! Bounded normal forms of total degree at most four on the third inverse graph power. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private J_meas J_pos secondEnergy raw_inverse_ae kernel_measurable cost_pos
  from QG.Boson.Removal.GraphBounds
open private J_join leg_weight_lower cost_weight_eq from QG.Boson.Removal.Ratio
open private integrand term form_bound from QG.Boson.Removal.Bounded
open private moving_normal_term_bound from QG.Scalar.Fields.Transfers.MovingNormalBounded
open private Sectors.inverse_waves from QG.Boson.Scale

set_option autoImplicit false

variable {H : Hilbert} {d e n : ℕ}

private theorem inverse_cube_le_spectator {ω : Space3 → ℝ} (hNon : ∀ k, 0 ≤ ω k)
    (hde : d + e ≤ 4) (b : Modes e) (x : Modes n) :
    1 / J ω (join b x) ^ 3 ≤ Real.sqrt (1 / J ω x ^ d) * Real.sqrt (1 / J ω x ^ e) := by
  have hx := J_pos hNon x
  have hbx := J_pos hNon (join b x)
  have hOne : 1 ≤ J ω x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hNon _)
  have hJoin : J ω x ≤ J ω (join b x) := by
    rw [J_join]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hNon _)
  have hPow : J ω x ^ (d + e) ≤ J ω (join b x) ^ (3 + 3) :=
    (pow_le_pow_right₀ hOne (show d + e ≤ 3 + 3 by omega)).trans
      (pow_le_pow_left₀ hx.le hJoin _)
  rw [← Real.sqrt_mul (div_nonneg zero_le_one (pow_nonneg hx.le _)),
    div_mul_div_comm, one_mul, ← pow_add]
  calc
    _ = Real.sqrt (1 / J ω (join b x) ^ (3 + 3)) := by
      rw [show (3 + 3 : ℕ) = 3 * 2 by decide, pow_mul,
        show 1 / (J ω (join b x) ^ 3) ^ 2 = (1 / J ω (join b x) ^ 3) ^ 2 by
          rw [div_pow, one_pow],
        Real.sqrt_sq (div_nonneg zero_le_one (pow_nonneg hbx.le _))]
    _ ≤ _ := Real.sqrt_le_sqrt (one_div_le_one_div_of_le (pow_pos hx _) hPow)

private theorem inverse_cube_le_joint_weights {ω : Space3 → ℝ} (hω : ∀ k, 1 ≤ ω k)
    (hde : d + e ≤ 4) (a : Modes d) (b : Modes e) (x : Modes n) :
    1 / J ω (join b x) ^ 3 ≤ weight ω a x * weight ω b x := by
  have hNon (k : Space3) := zero_le_one.trans (hω k)
  simpa only [weight, min_eq_left (hω _), Finset.prod_const_one]
    using inverse_cube_le_spectator hNon hde b x

private theorem inverse_cube_le_free_weights {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4)
    (a : Modes d) (b : Modes e) (x : Modes n) (ha : ∀ i, a.1 i ≠ 0) (hb : ∀ i, b.1 i ≠ 0) :
    let ω := leg h 0
    1 / J ω (join b x) ^ 3 ≤ (1 / (min 1 (Real.sqrt h)) ^ (d + e)) *
      (cost 0 a * weight ω a x) * (cost 0 b * weight ω b x) := by
  let ω := leg h 0
  let c := min 1 (Real.sqrt h)
  have hc : 0 < c := lt_min zero_lt_one (Real.sqrt_pos.mpr hh)
  have hNon (k : Space3) : 0 ≤ ω k := by dsimp [ω, leg]; positivity
  have hLower {j : ℕ} (v : Modes j) (hv : ∀ i, v.1 i ≠ 0) :
      c ^ j * Real.sqrt (1 / J ω x ^ j) ≤ cost 0 v * weight ω v x := by
    rw [cost_weight_eq hNon, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    simp only [pow_zero, Finset.prod_const_one, one_mul]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _ = ∏ _ : Fin j, c := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc.le)
        (fun i _ => leg_weight_lower hh le_rfl (hv i))
  have hProd : c ^ (d + e) * (Real.sqrt (1 / J ω x ^ d) * Real.sqrt (1 / J ω x ^ e)) ≤
      (cost 0 a * weight ω a x) * (cost 0 b * weight ω b x) := by
    rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hLower a ha) (hLower b hb)
      (mul_nonneg (pow_nonneg hc.le _) (Real.sqrt_nonneg _))
      (mul_nonneg (cost_pos 0 a).le (Real.sqrt_nonneg _))
  calc
    _ ≤ Real.sqrt (1 / J ω x ^ d) * Real.sqrt (1 / J ω x ^ e) :=
      inverse_cube_le_spectator hNon hde b x
    _ ≤ ((cost 0 a * weight ω a x) * (cost 0 b * weight ω b x)) / c ^ (d + e) :=
      (le_div_iff₀ (pow_pos hc _)).2 ((mul_comm _ _).trans_le hProd)
    _ = _ := by change _ = (1 / c ^ (d + e)) * _ * _; ring

private def inverseCubeKernel (ω : Space3 → ℝ) (K : Modes d × Modes e → ℂ) :
    Removal.Kernel d e :=
  fun _ p => K p.1 * ((1 / secondEnergy ω p ^ 3 : ℝ) : ℂ)

private def NormalSummableAt (S : Sectors H) (G : Op H) (K : Modes d × Modes e → ℂ) : Prop :=
  ∀ v w : H.E,
    (∀ n, Integrable (entry K (S.wave (d + n) v) (S.wave (e + n) (G w)))
      (((dm d).prod (dm e)).prod (dm n))) ∧
    Summable (fun n => ‖∫ p, entry K (S.wave (d + n) v) (S.wave (e + n) (G w)) p
      ∂((dm d).prod (dm e)).prod (dm n)‖)

private theorem normal_inverse_cube_form (S : Sectors H) {ω : Space3 → ℝ} {G : ℕ → Op H}
    (hNon : ∀ k, 0 ≤ ω k) (hm : Measurable ω) (hw : InverseWaves S ω G)
    {K D : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e))) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hBound : ∀ n, ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      ‖K p.1‖ * (1 / secondEnergy ω p ^ 3) ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    (∃ T : Op H, ‖T‖ ≤ movingRemovalConstant d * movingRemovalConstant e *
        Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (G 3 w)) ∧
    NormalSummableAt S (G 3) K := by
  let M := inverseCubeKernel ω K
  have hMeas (n : ℕ) : AEStronglyMeasurable (M n) (((dm d).prod (dm e)).prod (dm n)) := by
    have hEnergy : Measurable (fun p : (Modes d × Modes e) × Modes n => secondEnergy ω p) :=
      ((J_meas hm (e+n)).comp (join_preserving e n).measurable).comp
        (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    exact hK.comp_fst.mul (measurable_const.div (hEnergy.pow_const 3)).complex_ofReal.aestronglyMeasurable
  have hDom (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    filter_upwards [hBound n] with p hp
    have hPos : 0 ≤ 1 / secondEnergy ω p ^ 3 :=
      div_nonneg zero_le_one (pow_nonneg (J_pos hNon (join p.1.2 p.2)).le _)
    simpa only [M, inverseCubeKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hPos] using hp
  have hAe (v w : H.E) (n : ℕ) :
      integrand S M v w n =ᵐ[((dm d).prod (dm e)).prod (dm n)]
        entry K (S.wave (d+n) v) (S.wave (e+n) (G 3 w)) := by
    filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 3 e n w)] with p hp
    simp only [integrand, M, inverseCubeKernel, entry, hp, one_div, Complex.ofReal_inv, secondEnergy]
    ring
  have hEq (v w : H.E) (n : ℕ) :
      term S M v w n =
        ∫ p, entry K (S.wave (d+n) v) (S.wave (e+n) (G 3 w)) p
          ∂((dm d).prod (dm e)).prod (dm n) :=
    integral_congr_ae (hAe v w n)
  obtain ⟨T, hT, hEntry⟩ := moving_normal_bounded_form S hNon hm hD hMeas hDom
  refine ⟨⟨T, hT, ?_⟩, ?_⟩
  · intro v w
    rw [hEntry, Removal.form, normal]
    exact tsum_congr (hEq v w)
  · intro v w
    let C := movingRemovalConstant d * movingRemovalConstant e *
      Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))
    have hC : 0 ≤ C := by dsimp only [C, movingRemovalConstant]; positivity
    have hTerm := moving_normal_term_bound S hNon hm hD hMeas hDom
    have hSum := (form_bound (M := M) S C hC (fun v w n => (hTerm v w n).2) v w).1
    exact ⟨fun n => (hTerm v w n).1.congr (hAe v w n),
      hSum.congr fun n => congrArg norm (hEq v w n)⟩

private theorem kernel_norm {L : Modes d × Modes e → ℂ}
    (hL : MemLp L 2 ((dm d).prod (dm e))) :
    Real.sqrt (∫ p, ‖L p‖ ^ 2 ∂(dm d).prod (dm e)) = ‖hL.toLp L‖ := by
  rw [Lp.norm_toLp, hL.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  norm_num [Real.rpow_natCast, ← Real.sqrt_eq_rpow]

private theorem higherNormal_energy_data (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4) :
    ∃ C ≥ (0 : ℝ), ∀ {K : Modes d × Modes e → ℂ}
      (hK : MemLp (costly 0 K) 2 ((dm d).prod (dm e))),
      (∃ T : Op H, ‖T‖ ≤ C * ‖hK.toLp _‖ ∧
        ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.fock h).energy 3 w)) ∧
      NormalSummableAt S (graphInverse (S.fock h).energy 3) K := by
  let E := (S.fock h).energy
  let ω := leg h 0
  let c := 1 / (min 1 (Real.sqrt h)) ^ (d + e)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hw : InverseWaves S ω (graphInverse E) := by
    apply Sectors.inverse_waves S (S.energyScale hh).nonnegative hh le_rfl
    intro m v w hg
    simpa only [leg, add_zero, freeTotal_time] using
      (S.energy_graph (hbar := h) (f := fun x => (((1+x)^(m:ℝ) : ℝ) : ℂ)) (by fun_prop) v w).mp hg
  have hNon (k : Space3) : 0 ≤ ω k := by dsimp [ω, leg]; positivity
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  refine ⟨movingRemovalConstant d * movingRemovalConstant e * c,
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc, ?_⟩
  intro K hK
  let D (p : Modes d × Modes e) : ℂ := (c : ℂ) * costly 0 K p
  have hBound (n : ℕ) : ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      ‖K p.1‖ * (1 / secondEnergy ω p ^ 3) ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    have ha := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm d) (ν := dm n)).ae (ae_nonzero_momenta d))
    have hb := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm e) (ν := dm n)).ae (ae_nonzero_momenta e))
    filter_upwards [ha, hb] with p hp hq
    refine (mul_le_mul_of_nonneg_left
      (inverse_cube_le_free_weights hh hde p.1.1 p.1.2 p.2 hp hq) (norm_nonneg _)).trans_eq ?_
    simp only [D, costly, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Real.norm_of_nonneg (cost_pos 0 _).le]
    dsimp only [c, ω]
    ring
  obtain ⟨⟨T, hT, hEntry⟩, hSum⟩ := normal_inverse_cube_form S hNon hm hw
    (kernel_measurable hK) (hK.const_mul (c : ℂ)) hBound
  refine ⟨⟨T, hT.trans_eq ?_, hEntry⟩, hSum⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow, integral_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, kernel_norm hK, mul_assoc]

/-- The order-zero active removal weight suffices for total degree at most
four after three inverse free-energy powers. -/
theorem labSplitHigherNormal_energy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4) :
    ∃ C ≥ (0 : ℝ), ∀ {K : Modes d × Modes e → ℂ}
      (hK : MemLp (costly 0 K) 2 ((dm d).prod (dm e))),
      ∃ T : Op H, ‖T‖ ≤ C * ‖hK.toLp _‖ ∧
        ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.fock h).energy 3 w) := by
  obtain ⟨C, hC, hData⟩ := higherNormal_energy_data S hh hde
  exact ⟨C, hC, fun hK => (hData hK).1⟩

/-- The free-energy regularized form has integrable spectator terms and an
absolutely convergent series. -/
theorem labSplitHigherNormal_energy_integrable_summable (S : Sectors H) {h : ℝ}
    (hh : 0 < h) (hde : d + e ≤ 4) {K : Modes d × Modes e → ℂ}
    (hK : MemLp (costly 0 K) 2 ((dm d).prod (dm e))) (v w : H.E) :
    (∀ n, Integrable (entry K (S.wave (d+n) v)
      (S.wave (e+n) (graphInverse (S.fock h).energy 3 w)))
      (((dm d).prod (dm e)).prod (dm n))) ∧
    Summable (fun n => ‖∫ p, entry K (S.wave (d+n) v)
      (S.wave (e+n) (graphInverse (S.fock h).energy 3 w)) p
      ∂((dm d).prod (dm e)).prod (dm n)‖) := by
  obtain ⟨_, _, hData⟩ := higherNormal_energy_data S hh hde
  exact (hData hK).2 v w

/-- Bare square integrability suffices after three inverse joint
energy and occupation powers. -/
theorem labSplitHigherNormal_jointEnergy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4) :
    ∃ C ≥ (0 : ℝ), ∀ {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e))),
      ∃ T : Op H, ‖T‖ ≤ C * ‖hK.toLp _‖ ∧
        ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy h 1) 3 w) := by
  let E := S.jointEnergy h 1
  let ω := leg h 1
  have hw : InverseWaves S ω (graphInverse E) := by
    apply Sectors.inverse_waves S (S.joint_nonnegative hh (by norm_num)) hh (by norm_num)
    intro m v w hg
    exact ((shellEnergy h 1).spectral_graph S (powerMeas m) v w).mp hg
  have hω (k : Space3) : 1 ≤ ω k := by
    dsimp [ω, leg]
    exact le_add_of_nonneg_left (mul_nonneg hh.le (norm_nonneg _))
  have hNon (k : Space3) := zero_le_one.trans (hω k)
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  refine ⟨movingRemovalConstant d * movingRemovalConstant e,
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro K hK
  have hBound (n : ℕ) : ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      ‖K p.1‖ * (1 / secondEnergy ω p ^ 3) ≤ ‖K p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 :=
    ae_of_all _ fun p =>
      (mul_le_mul_of_nonneg_left (inverse_cube_le_joint_weights hω hde p.1.1 p.1.2 p.2)
        (norm_nonneg _)).trans_eq (by ring)
  obtain ⟨⟨T, hT, hEntry⟩, _⟩ :=
    normal_inverse_cube_form S hNon hm hw hK.aestronglyMeasurable hK hBound
  rw [kernel_norm hK] at hT
  exact ⟨T, hT, hEntry⟩

end QG.Scalar.Fields
