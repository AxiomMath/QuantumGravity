import QG.Scalar.Fields.Transfers.MovingNormalBounded
import QG.Boson.Removal.GraphBounds
import QG.Boson.Scale

/-! Theorem 6 · Quadratic normal forms on maximal energy graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private J_meas J_pos secondEnergy regularized raw_inverse_ae kernel_measurable cost_pos
  from QG.Boson.Removal.GraphBounds
open private J_join leg_weight_lower cost_weight_eq from QG.Boson.Removal.Ratio
open private Sectors.inverse_waves from QG.Boson.Scale

set_option autoImplicit false

variable {H : Hilbert} {d e n : ℕ}

private theorem movingRemovalConstant_quadratic (hde : d + e = 2) :
    movingRemovalConstant d * movingRemovalConstant e ≤ 3 := by
  have hCases : (d = 0 ∧ e = 2) ∨ (d = 1 ∧ e = 1) ∨ (d = 2 ∧ e = 0) := by omega
  rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [movingRemovalConstant, Real.mul_self_sqrt]

private theorem inverse_energy_le_spectator {ω : Space3 → ℝ} (hNon : ∀ k, 0 ≤ ω k)
    (b : Modes e) (x : Modes n) : 1 / J ω (join b x) ≤ 1 / J ω x := by
  apply one_div_le_one_div_of_le (J_pos hNon x)
  rw [J_join]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hNon _)

private theorem spectator_factors {ω : Space3 → ℝ} (hNon : ∀ k, 0 ≤ ω k)
    (hde : d + e = 2) (x : Modes n) :
    Real.sqrt (1 / J ω x ^ d) * Real.sqrt (1 / J ω x ^ e) = 1 / J ω x := by
  have hx := J_pos hNon x
  rw [← Real.sqrt_mul (div_nonneg zero_le_one (pow_nonneg hx.le _)),
    div_mul_div_comm, one_mul, ← pow_add, hde,
    show 1 / J ω x ^ 2 = (1 / J ω x) ^ 2 by rw [div_pow, one_pow],
    Real.sqrt_sq (div_nonneg zero_le_one hx.le)]

private theorem inverse_energy_le_joint_weights {ω : Space3 → ℝ} (hω : ∀ k, 1 ≤ ω k)
    (hde : d + e = 2) (a : Modes d) (b : Modes e) (x : Modes n) :
    1 / J ω (join b x) ≤ weight ω a x * weight ω b x := by
  have hNon (k : Space3) := zero_le_one.trans (hω k)
  simpa only [weight, min_eq_left (hω _), Finset.prod_const_one, spectator_factors hNon hde x]
    using inverse_energy_le_spectator hNon b x

private theorem inverse_energy_le_removal_weights {h : ℝ} (hh : 0 < h) (hde : d + e = 2)
    (a : Modes d) (b : Modes e) (x : Modes n) (ha : ∀ i, a.1 i ≠ 0) (hb : ∀ i, b.1 i ≠ 0) :
    let ω := leg h 0
    1 / J ω (join b x) ≤ (1 / (min 1 (Real.sqrt h)) ^ 2) *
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
  have hProd : c ^ 2 * (1 / J ω x) ≤ (cost 0 a * weight ω a x) * (cost 0 b * weight ω b x) := by
    calc
      _ = (c ^ d * Real.sqrt (1 / J ω x ^ d)) * (c ^ e * Real.sqrt (1 / J ω x ^ e)) := by
        rw [mul_mul_mul_comm, ← pow_add, hde, spectator_factors hNon hde x]
      _ ≤ _ := mul_le_mul (hLower a ha) (hLower b hb)
        (mul_nonneg (pow_nonneg hc.le _) (Real.sqrt_nonneg _))
        (mul_nonneg (cost_pos 0 a).le (Real.sqrt_nonneg _))
  calc
    _ ≤ 1 / J ω x := inverse_energy_le_spectator hNon b x
    _ ≤ ((cost 0 a * weight ω a x) * (cost 0 b * weight ω b x)) / c ^ 2 :=
      (le_div_iff₀ (pow_pos hc 2)).2 ((mul_comm _ _).trans_le hProd)
    _ = _ := by change _ = (1 / c ^ 2) * _ * _; ring

private theorem normal_regularized_operator (S : Sectors H) {ω : Space3 → ℝ} {G : ℕ → Op H}
    (hNon : ∀ k, 0 ≤ ω k) (hm : Measurable ω) (hw : InverseWaves S ω G)
    (hde : d + e = 2) {K D : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e))) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hBound : ∀ n, ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      ‖K p.1‖ * (1 / secondEnergy ω p) ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    ∃ T : Op H, ‖T‖ ≤ 3 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (G 1 w) := by
  have hMeas (n : ℕ) : AEStronglyMeasurable (regularized ω K n) (((dm d).prod (dm e)).prod (dm n)) := by
    have hE : Measurable (fun p : (Modes d × Modes e) × Modes n => secondEnergy ω p) :=
      ((J_meas hm (e+n)).comp (join_preserving e n).measurable).comp
        (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    exact hK.comp_fst.mul (measurable_const.div hE).complex_ofReal.aestronglyMeasurable
  have hDom (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖regularized ω K n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    filter_upwards [hBound n] with p hp
    have hPos : 0 ≤ 1 / secondEnergy ω p := div_nonneg zero_le_one (J_pos hNon (join p.1.2 p.2)).le
    simpa only [regularized, norm_mul, Complex.norm_real, Real.norm_of_nonneg hPos] using hp
  obtain ⟨T, hT, hEntry⟩ := moving_normal_bounded_form
    (M := regularized ω K) (D := D) S hNon hm hD hMeas hDom
  refine ⟨T, hT.trans (mul_le_mul_of_nonneg_right (movingRemovalConstant_quadratic hde)
    (Real.sqrt_nonneg _)), ?_⟩
  intro v w
  rw [hEntry, Removal.form, normal]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    (raw_inverse_ae hw 1 e n w)] with p hp
  simp only [entry, regularized, hp, pow_one, one_div, Complex.ofReal_inv, secondEnergy]
  ring

/-- A quadratic Hilbert–Schmidt normal kernel defines a bounded operator
after one inverse joint energy and occupation power. -/
theorem labSplitNormal_jointEnergy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e = 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ‖T‖ ≤ 3 * Real.sqrt (∫ p, ‖K p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy h 1) 1 w) := by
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
  apply normal_regularized_operator S hNon hm hw hde hK.aestronglyMeasurable hK
  intro n
  refine ae_of_all _ fun p => ?_
  exact (mul_le_mul_of_nonneg_left (inverse_energy_le_joint_weights hω hde p.1.1 p.1.2 p.2)
    (norm_nonneg _)).trans_eq (by ring)

/-- For the physical energy without an occupation term, the two active
removal weights suffice at order zero, with a constant depending only on `h`. -/
theorem labSplitNormal_energy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e = 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp (costly 0 K) 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ‖T‖ ≤ (3 / (min 1 (Real.sqrt h)) ^ 2) *
        Real.sqrt (∫ p, ‖costly 0 K p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.fock h).energy 1 w) := by
  let E := (S.fock h).energy
  let ω := leg h 0
  let C := 1 / (min 1 (Real.sqrt h)) ^ 2
  let D (p : Modes d × Modes e) := (C : ℂ) * costly 0 K p
  have hC : 0 ≤ C := by unfold C; positivity
  have hw : InverseWaves S ω (graphInverse E) := by
    apply Sectors.inverse_waves S (S.energyScale hh).nonnegative hh le_rfl
    intro m v w hg
    simpa only [leg, add_zero, freeTotal_time] using
      (S.energy_graph (hbar := h) (f := fun x => (((1+x)^(m:ℝ) : ℝ) : ℂ)) (by fun_prop) v w).mp hg
  have hNon (k : Space3) : 0 ≤ ω k := by dsimp [ω, leg]; positivity
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  have hBound (n : ℕ) : ∀ᵐ p : (Modes d × Modes e) × Modes n ∂((dm d).prod (dm e)).prod (dm n),
      ‖K p.1‖ * (1 / secondEnergy ω p) ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    have ha := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm d) (ν := dm n)).ae (ae_nonzero_momenta d))
    have hb := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm e) (ν := dm n)).ae (ae_nonzero_momenta e))
    filter_upwards [ha, hb] with p hp hq
    refine (mul_le_mul_of_nonneg_left
      (inverse_energy_le_removal_weights hh hde p.1.1 p.1.2 p.2 hp hq) (norm_nonneg _)).trans_eq ?_
    simp only [D, costly, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, Real.norm_of_nonneg (cost_pos 0 _).le]
    dsimp only [C, ω]
    ring
  obtain ⟨T, hT, hEntry⟩ := normal_regularized_operator S hNon hm hw hde
    (kernel_measurable hK) (hK.const_mul (C : ℂ)) hBound
  refine ⟨T, hT.trans_eq ?_, hEntry⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, mul_pow, integral_const_mul,
    Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  dsimp only [C]
  ring

end QG.Scalar.Fields
