import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenPairSchur
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-! The mass-restricted pair block has a uniform upper-cell spectator bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-- The pair term on the active invariant masses allowed by a frozen tiny leg. -/
def upperFrozenPairKernel (A : CollisionData) (c : Constants) (full : Bool)
    (u : ℝ) : KernelRS 2 2 := fun p q i j =>
  if invariantMass (total p) ≤ 2 * c.mass * (1+u)^(-30 : ℤ) then
    pairKernel A c full p q i j
  else 0

theorem measurable_upperFrozenPairKernel (A : CollisionData) (c : Constants) (full : Bool)
    (u : ℝ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => upperFrozenPairKernel A c full u z.1 z.2 i j) := by
  have hm : Measurable (fun z : Shell 2 × Shell 2 => invariantMass (total z.1)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  exact (measurable_pairKernel A c full i j).ite (measurableSet_le hm measurable_const)
    measurable_const

private theorem upperFrozenPair_massBudget (c : Constants) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ u : ℝ in atTop,
      let D := 2 * c.mass * (1+u)^(-30 : ℤ)
      0 ≤ u ∧ D ∈ Ioc 0 d ∧
        u * (D * (1 + |Real.log D|)^6) ≤ Real.sqrt (2 * c.mass) := by
  let D (u : ℝ) := 2 * c.mass * (1+u)^(-30 : ℤ)
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hlim : Tendsto D atTop (𝓝 0) := by
    have hbase : Tendsto (fun u : ℝ => 1+u) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have hz : Tendsto (fun u : ℝ => (1+u)^(-30 : ℤ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, show (-(30 : ℝ)) = ((-30 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] using
        (tendsto_rpow_neg_atTop (y := 30) (by norm_num)).comp hbase
    simpa only [D, mul_zero] using hz.const_mul (2*c.mass)
  have hpos : ∀ᶠ u : ℝ in atTop, D u ∈ Ioi 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    change 0 < 2 * c.mass * (1+u)^(-30 : ℤ)
    positivity
  have hlim' : Tendsto D atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩
  have hsmall := ((tendsto_rpow_log_pow 6).comp hlim').eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hpos, hlim.eventually (Iio_mem_nhds hd),
    hlim.eventually (Iio_mem_nhds zero_lt_one), hsmall] with u hu hp hdu h1 hlog
  have hD : 0 < D u := hp
  have hD1 : D u ≤ 1 := h1.le
  have hlog' : (D u)^(1/4 : ℝ) * (1 + Real.log (1/D u))^6 ≤ 1 := hlog.le
  have hLd : D u * (1 + |Real.log (D u)|)^6 ≤ Real.sqrt (D u) := by
    calc
      _ = (D u)^(3/4 : ℝ) * ((D u)^(1/4 : ℝ) * (1 + Real.log (1/D u))^6) := by
        rw [← mul_assoc, ← Real.rpow_add hD, show (3/4 : ℝ) + 1/4 = 1 by norm_num, Real.rpow_one,
          abs_of_nonpos (Real.log_nonpos hD.le hD1), Real.log_div one_ne_zero hD.ne',
          Real.log_one, zero_sub]
      _ ≤ (D u)^(3/4 : ℝ) := mul_le_of_le_one_right (Real.rpow_nonneg hD.le _) hlog'
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hD hD1 (by norm_num)
  have hbase : 0 < 1+u := by positivity
  have hprice : (1+u) * Real.sqrt (D u) ≤ Real.sqrt (2*c.mass) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt (by positivity)]
    have hfrac : (1+u)^2 / (1+u)^30 ≤ 1 :=
      (div_le_one (pow_pos hbase 30)).mpr (pow_le_pow_right₀ (by linarith) (by decide))
    calc
      (1+u)^2 * D u = (2*c.mass) * ((1+u)^2 / (1+u)^30) := by
        dsimp only [D]
        rw [show (-30 : ℤ) = -(30 : ℤ) by rfl, zpow_neg, zpow_ofNat, div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hfrac
  refine ⟨hu, ⟨hD,hdu.le⟩, ?_⟩
  exact (mul_le_mul (show u ≤ 1+u by linarith) hLd (by positivity) hbase.le).trans hprice

set_option maxHeartbeats 1100000 in
/-- At large upper-cell endpoints the frozen pair block has a single
fixed-spectator bound for both prescriptions and every occupation. -/
theorem exists_upperFrozenPair_fixed_spectator_bound {c : Constants}
    {x : Realized c} (p : Packets x) (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ (full : Bool) (N : BlockLaw), N 2 2 = upperFrozenPairKernel A c full u →
        ∀ n (v w : x.H.E), boundedEnergy x (c.mass*u) v → boundedEnergy x (c.mass*u) w →
          ‖lifted p N 2 2 n v w‖ ≤ C * ((n+1 : ℕ) : ℝ) *
            ‖x.F.number.P {((2+n : ℕ) : ℝ)} v‖ * ‖x.F.number.P {((2+n : ℕ) : ℝ)} w‖ := by
  obtain ⟨d, hd, K, hK, hSchur⟩ := exists_pair_energy_normalized_small_mass_schur A c
  let R := (Fintype.card (Spins 2) : ℝ)^2 * pairSchurCartesianBound c 1 * K
  let C := R * (c.mass * Real.sqrt (2*c.mass))
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hR : 0 ≤ R := by unfold R; positivity [pairSchurCartesianBound_nonneg c zero_le_one]
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [upperFrozenPair_massBudget c hd] with u hu
  let D := 2 * c.mass * (1+u)^(-30 : ℤ)
  let S := K * (D * (1 + |Real.log D|)^6)
  let B := pairSchurCartesianBound c S
  have hu' : 0 ≤ u ∧ D ∈ Ioc 0 d ∧
      u * (D * (1 + |Real.log D|)^6) ≤ Real.sqrt (2*c.mass) := hu
  rcases hu' with ⟨hu₀, hD, hU⟩
  have hS : 0 ≤ S := by unfold S; positivity [hD.1]
  have hB : 0 ≤ B := pairSchurCartesianBound_nonneg c hS
  intro full N hN n v w hv hw
  let M := upperFrozenPairKernel A c full u
  have hm := measurable_upperFrozenPairKernel A c full u
  have hrow (i j : Spins 2) (P : Four) (hP : P ∈ futureCone) (a : Angle) :
      let J := pairEnergyNormalizedKernel M
      (∫⁻ b, ‖J (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal S ∧
      (∫⁻ b, ‖J (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal S := by
    by_cases hPD : invariantMass P ≤ 2*c.mass*(1+u)^(-30 : ℤ)
    · simpa only [M, upperFrozenPairKernel, pairEnergyNormalizedKernel, total_boostedRestPair P hP,
        ite_eq_left hPD] using hSchur D hD full i j P hP hPD a
    · simp only [M, upperFrozenPairKernel, pairEnergyNormalizedKernel, total_boostedRestPair P hP,
        ite_eq_right hPD, zero_div, enorm_zero, lintegral_zero]
      exact ⟨zero_le, zero_le⟩
  have hMarg (i j : Spins 2) :
      ShellWeightedMarginalAt p (pairEnergyNormalizedKernel M) (c.mass*u) i j B B :=
    pairWeightedMarginalAt_of_fibreSchur p _ i j hS
      (measurable_pairEnergyNormalizedKernel hm i j)
      (fun P hP _ a => hrow i j P hP a)
  have hfix := pair_energy_fixed_spectator_bound p M hm (mul_nonneg hc.le hu₀)
    (fun _ _ => B) (fun _ _ => B) hMarg N hN n v w hv hw
  rw [pairEnergySchurConstant_uniform hB] at hfix
  refine hfix.trans ?_
  have hC : (Fintype.card (Spins 2) : ℝ)^2 * B * (c.mass*u) ≤ C := by
    calc
      _ = R * (c.mass * (u * (D * (1 + |Real.log D|)^6))) := by
        dsimp only [B, S, R]
        rw [pairSchurCartesianBound_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hc.le) hR
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (norm_nonneg _))
    (norm_nonneg _)

end QG.Scalar.Scattering
