import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestWeighted

/-! Weighted mixed exit budgets with the sharp degree-five power. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

open private L2_norm_sq_integral from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow
open private norm_ordinaryMixedRestColumnLp_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestWeighted

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private theorem ordinaryMixedRestColumnLp_zero (A : CollisionData) (c : Constants)
    {P : Four} (hP : P ∈ futureCone) : ordinaryMixedRestColumnLp A c 0 P = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [mul_zero] using norm_ordinaryMixedRestColumnLp_le A c 0 hP
    (B := 0) le_rfl (fun u v => by simp [ordinaryMixedRestEntry, higherOrdinaryBlock])

/-- Exponential occupation weights are summable in the actual incident
Hilbert–Schmidt norms. The lowest ordinary crossing retains its sharp
z³ power, while every larger degree uses the reserved quarter-power loss. -/
theorem exists_ordinaryMixedRestColumnLp_weighted_sum (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ θ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) {P : Four}, P ∈ futureCone →
        let z := c.vertex * invariantMass P
        z ≤ 1 →
        let w (n : ℕ) := Real.exp (θ * ((n+2 : ℕ) : ℝ)) * ‖ordinaryMixedRestColumnLp A c n P‖
        Summable w ∧ (∑' n, w n) ≤ C * z^3 * (1 + Real.log (1/z))^15 := by
  obtain ⟨R, hR, hPos, hCap, hReserve⟩ := exists_ordinaryMixedRestColumnLp_degreeReserve cap hcap
  obtain ⟨K, hK, hSharp⟩ := exists_ordinaryMixedRestColumnLp_sharp 1
  refine ⟨R, hR, hPos, hCap, ?_⟩
  intro θ hθ
  let F (n : ℕ) := ordinaryDegreeBudget 1 θ univ (n+6)
  have hF (n : ℕ) : 0 ≤ F n := ordinaryDegreeBudget_nonneg zero_le_one θ univ _
  have hFs : Summable F :=
    (summable_nat_add_iff 6).2 (summable_ordinaryDegreeBudget zero_le_one θ univ)
  let C := Real.exp (θ*3) * K + ∑' n, F n
  refine ⟨C, add_nonneg (by positivity) (tsum_nonneg hF), ?_⟩
  intro A hA c P hP z hz₁ w
  have hz : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P hP)
  let ell := 1 + Real.log (1/z)
  have hℓ : 1 ≤ ell :=
    le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa using hz₁)))
  have hzero : w 0 = 0 := by simp only [w, ordinaryMixedRestColumnLp_zero A c hP, norm_zero, mul_zero]
  have hone : w 1 ≤ Real.exp (θ*3) * K * z^3 * ell^15 := by
    have hs := hSharp A c hP
    change ‖ordinaryMixedRestColumnLp A c 1 P‖ ≤ K * z^(1+2) * (max 1 ell)^((1+2)*(1+4)) at hs
    rw [max_eq_right hℓ] at hs
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg (θ*3))).trans_eq (by norm_num; ring)
  have htail (n : ℕ) : w (n+2) ≤ z^3 * F n := by
    have hentry := hReserve A hA c (n+2) hP
    have hd : 5 ≤ n+6 ∧ n+6 ∈ (univ : Set ℕ) := ⟨by omega, mem_univ _⟩
    change ‖ordinaryMixedRestColumnLp A c (n+2) P‖ ≤ ordinaryDegreeBudget z 0 univ (n+6) at hentry
    simp only [ordinaryDegreeBudget, ite_eq_left hd, zero_mul, Real.exp_zero, mul_one] at hentry
    have hpow : z ^ ((n+6 : ℕ)-2-1/4 : ℝ) ≤ z^3 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hz hz₁
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hexp : Real.exp (θ * ((n+2+2 : ℕ) : ℝ)) ≤ Real.exp (θ * ((n+6 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hθ
    calc
      _ ≤ Real.exp (θ * ((n+6 : ℕ) : ℝ)) * (Real.exp (-((n+6 : ℕ) : ℝ)^3) * z^3) :=
        mul_le_mul hexp (hentry.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)))
          (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by
        simp only [F, ordinaryDegreeBudget, ite_eq_left hd, Real.one_rpow, mul_one]
        ring
  have hPosW (n : ℕ) : 0 ≤ w n := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hsTail := (hFs.mul_left (z^3)).of_nonneg_of_le (fun n => hPosW (n+2)) htail
  have hs := (summable_nat_add_iff 2).1 hsTail
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hzero]
  have hsum := hsTail.tsum_le_tsum htail (hFs.mul_left (z^3))
  rw [tsum_mul_left] at hsum
  calc
    _ ≤ Real.exp (θ*3) * K * z^3 * ell^15 + z^3 * (∑' n, F n) := add_le_add hone hsum
    _ ≤ C * z^3 * ell^15 := by
      have htail' : 0 ≤ z^3 * (∑' n, F n) := mul_nonneg (pow_nonneg hz.le _) (tsum_nonneg hF)
      have hle : 1 ≤ ell^15 := one_le_pow₀ hℓ
      calc
        _ ≤ Real.exp (θ*3) * K * z^3 * ell^15 + (z^3 * (∑' n, F n)) * ell^15 := by
          exact add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle htail')
        _ = _ := by unfold C; ring

/-- Converting the chart square estimate to its actual Hilbert–Schmidt
norm gives the cubic small-mass cost, uniformly in the laboratory boost. -/
theorem exists_markedPhysicalRestColumnLp_cubic (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (A : CollisionData) (P : Four)
      (_hA : A.Rs ≤ 1/2) (_hP : P ∈ futureCone),
      let z := c.vertex * invariantMass P
      z < 1 → ‖markedPhysicalRestColumnLp A c P‖ ≤
        C * z^3 * (1+Real.log (1/z))^b := by
  obtain ⟨K, hK, b, hB⟩ := exists_lintegral_norm_markedPhysicalRestColumn_sq_bound c
  let L := ((Fintype.card Hel : ℝ) * Fintype.card (Spins 3)) *
    (9 * (phaseTwo univ).toReal^2) * ((solid univ).toReal / (2*Real.pi)^3)
  let C := Real.sqrt L * K / c.vertex^3
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) (pow_nonneg (vertex_pos c).le _)
  refine ⟨C, hC, b+1, ?_⟩
  intro A P hA hP z hz
  let m := invariantMass P
  let ell := 1+Real.log (1/z)
  let Z := K * m^3 * ell^b
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hz₀ : 0 < z := mul_pos (vertex_pos c) hm
  have hql : 0 ≤ Real.log (1/z) :=
    Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa using hz.le))
  have hℓ : 1 ≤ ell := le_add_of_nonneg_right hql
  have habs : |Real.log z| ≤ ell^2 := by
    have hl : Real.log z ≤ 0 := Real.log_nonpos hz₀.le hz.le
    rw [abs_of_nonpos hl]
    have hei : Real.log (1/z) = -Real.log z := Real.log_inv z ▸ by rw [one_div]
    dsimp only [ell]
    rw [hei]
    nlinarith only [hl, sq_nonneg (Real.log z)]
  let f := markedPhysicalRestColumnLp A c P
  have hn : ENNReal.ofReal (‖f‖^2) =
      ∫⁻ u, ENNReal.ofReal (‖markedPhysicalRestColumn A c hA hP hz u‖^2) ∂angularPhase := by
    rw [L2_norm_sq_integral, ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)) (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr_ae ((coe_markedPhysicalRestColumnLp A c hA hP hz).mono fun u hu => by
      change ENNReal.ofReal (‖markedPhysicalRestColumnLp A c P u‖^2) = _
      rw [hu])
  have he := hn.le.trans (hB A P hA hP hz)
  change ENNReal.ofReal (‖f‖^2) ≤
    (Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
      (9 * addedMarkSquareBound Z z) at he
  have hfinite : (Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
      (9 * addedMarkSquareBound Z z) ≠ ⊤ := by
    have hs : solid univ ≠ ⊤ := by unfold solid; exact measure_ne_top _ _
    unfold addedMarkSquareBound
    finiteness
  have h := ENNReal.toReal_mono hfinite he
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  have hL : 0 ≤ L := by unfold L; positivity
  have ht : ((Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
      (9 * addedMarkSquareBound Z z)).toReal = L * Z^2 * |Real.log z| := by
    unfold L addedMarkSquareBound
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (sq_nonneg Z), ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [ht] at h
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC (pow_nonneg hz₀.le _))
    (pow_nonneg (zero_le_one.trans hℓ) _))).mp (h.trans ?_)
  change L * Z^2 * |Real.log z| ≤ (C * z^3 * ell^(b+1))^2
  calc
    _ ≤ L * Z^2 * ell^2 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by
      dsimp only [Z, C, z]
      change L * (K * m^3 * ell^b)^2 * ell^2 =
        (Real.sqrt L * K / c.vertex^3 * (c.vertex*m)^3 * ell^(b+1))^2
      rw [pow_succ ell b]
      field_simp [(vertex_pos c).ne']
      ring_nf
      rw [Real.sq_sqrt hL]
      ring

end QG.Scalar.Scattering
