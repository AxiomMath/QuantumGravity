import QG.Scalar.Scattering.Clustering.ClusterJump
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

/-! Explicit lab-energy growth of all number entries of the full signed
collision graph, using the canonical pair, marks, and higher ordinary degrees. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private adjustedPairBlock_liftIntegrable originalMarkBlock_liftIntegrable
  from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks
open private base_core_zero_of_one_lt from QG.Scalar.Scattering.Clustering.ClusterJump
open private pairScale_le_totalEnergy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySchur
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem canonical_pair_scaled_rows (A : CollisionData) (c : Constants) (adjusted : Bool) :
    ∀ i j : Spins 2, ∃ S : ℝ, 0 ≤ S ∧ ∀ P ∈ futureCone, ∀ a : Angle,
      let l := min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))
      (∫⁻ b, ‖pairKernel A c adjusted (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo)
        ≤ ENNReal.ofReal (S * l) ∧
      (∫⁻ b, ‖pairKernel A c adjusted (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo)
        ≤ ENNReal.ofReal (S * l) := by
  obtain ⟨C, hC, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨S, hS, hnonscalar⟩ := pairKernel_nonscalar_schur_of_tree_scale A c hC
  intro i j
  by_cases hs : allScalar i ∧ allScalar j
  · exact scalar_pairKernel_fibre_rows_scale A c adjusted i j hs.1 hs.2
  exact ⟨S, hS, fun P hP => hnonscalar P hP (htree P hP) adjusted i j hs⟩

private theorem exists_canonical_pair_uniform_count_bound (p : Packets x) (A : CollisionData)
    (adjusted : Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D ≥ (0 : ℝ),
      CollisionLiftBoundAt p (pairOnlyBlock (pairKernel A c adjusted)) D (K * D) := by
  choose S hS hScaled using canonical_pair_scaled_rows A c adjusted
  let M := pairKernel A c adjusted
  let J := Real.sqrt (c.G / c.hbar)
  let B (i j : Spins 2) := S i j * J
  let C (i j : Spins 2) := pairSchurCartesianBound c (B i j)
  have hM := measurable_pairKernel A c adjusted
  have hB (i j : Spins 2) : 0 ≤ B i j := mul_nonneg (hS i j) (Real.sqrt_nonneg _)
  have hrows (i j : Spins 2) (P : Four) (hP : P ∈ futureCone) (a : Angle) :
      (∫⁻ b, ‖pairEnergyNormalizedKernel M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal (B i j) ∧
      (∫⁻ b, ‖pairEnergyNormalizedKernel M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal (B i j) := by
    let q := boostedRestPair P
    have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
    have hq (b : Angle) : total (q b) = P := total_boostedRestPair P hP b
    have hmeas : Measurable q := by
      have hh := measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
      simpa only [Function.comp_def, q] using hh
    have hr : Measurable (fun b => M (q a) (q b) i j) := by
      have hh := ((hM i j).comp (measurable_prodMk_left (x := q a))).comp hmeas
      simpa only [Function.comp_def] using hh
    have hc : Measurable (fun b => M (q b) (q a) i j) := by
      have hh := ((hM i j).comp (measurable_prodMk_right (y := q a))).comp hmeas
      simpa only [Function.comp_def] using hh
    obtain ⟨hrow,hcol⟩ := hScaled i j P hP a
    have hscale := pairScale_le_totalEnergy c P hP
    constructor
    · change (∫⁻ b, ‖M (q a) (q b) i j / ((total (q a)).1 : ℂ)‖ₑ ∂phaseTwo) ≤ _
      simp only [hq]
      exact lintegral_enorm_div_energy_le hr hE (hS i j) hscale hrow
    · change (∫⁻ b, ‖M (q b) (q a) i j / ((total (q b)).1 : ℂ)‖ₑ ∂phaseTwo) ≤ _
      simp only [hq]
      exact lintegral_enorm_div_energy_le hc hE (hS i j) hscale hcol
  let K := pairEnergySchurConstant C C
  have hK : 0 ≤ K := pairEnergySchurConstant_nonneg C C
  refine ⟨K, hK, fun D hD => ?_⟩
  have hDmax : max D 0 = D := max_eq_left hD
  have hMarg (i j : Spins 2) :
      ShellWeightedMarginalAt p (pairEnergyNormalizedKernel M) D i j (C i j) (C i j) :=
    pairWeightedMarginalAt_of_fibreSchur p _ i j (hB i j)
      (measurable_pairEnergyNormalizedKernel hM i j)
      (fun P hP _ a => hrows i j P hP a)
  have hfixed := pair_energy_fixed_spectator_bound p M hM hD C C hMarg
  simpa only [hDmax] using pairOnlyBlock_count_bound_at p M D hK
    (by simpa only [hDmax] using hfixed)

private theorem ordinaryDegreeBudget_exp_bound {U : ℝ} (hU : 0 ≤ U) (θ : ℝ) :
    (∑' d, ordinaryDegreeBudget U θ univ d) ≤
      (∑' d : ℕ, Real.exp (-(d : ℝ))) * Real.exp ((Real.log (max 1 U) + θ + 1)^2) := by
  let W := max 1 U
  let A := Real.log W + θ + 1
  have hW₁ : 1 ≤ W := le_max_left _ _
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  rw [← tsum_mul_right]
  refine (summable_ordinaryDegreeBudget hU θ univ).tsum_le_tsum (fun d => ?_)
    (Real.summable_exp_neg_nat.mul_right _)
  unfold ordinaryDegreeBudget
  split
  next hd =>
    have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd.1
    have he : 0 ≤ (d : ℝ)-2-1/4 := by linarith
    have hpow : U^((d : ℝ)-2-1/4) ≤ Real.exp (Real.log W * d) := by
      calc
        _ ≤ W^((d : ℝ)-2-1/4) := Real.rpow_le_rpow hU (le_max_right _ _) he
        _ ≤ W^(d : ℝ) := Real.rpow_le_rpow_of_exponent_le hW₁ (by linarith)
        _ = _ := Real.rpow_def_of_pos hW _
    calc
      _ ≤ Real.exp (-(d : ℝ)^3) * Real.exp (Real.log W * d) * Real.exp (θ*d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_monotone
        have hcube : (d : ℝ)^2 ≤ (d : ℝ)^3 := by
          nlinarith only [mul_nonneg (show 0 ≤ (d : ℝ)-1 by linarith) (sq_nonneg (d : ℝ))]
        have hsq := sq_nonneg (A-(d : ℝ))
        dsimp [A] at *
        nlinarith only [hcube, hsq, sq_nonneg (A : ℝ), sq_nonneg (d : ℝ)]
  next => positivity

private def collisionNumberEntryCost (c : Constants) (P L θ D : ℝ) : ℝ :=
  (P * D + L * D^2) * Real.exp θ + ∑' d, ordinaryDegreeBudget (c.vertex * D) θ univ d

private theorem collisionNumberEntryCost_nonneg (P L θ : ℝ) {D : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 ≤ collisionNumberEntryCost c P L θ D :=
  add_nonneg (by positivity)
    (tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hD) _ _))

private theorem collisionNumberEntryCost_growth (P L θ : ℝ) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) :
    ∃ C > (0 : ℝ), ∀ D ≥ (0 : ℝ),
      collisionNumberEntryCost c P L θ D ≤ C * Real.exp (C * (1+D)^2) := by
  let T := ∑' d : ℕ, Real.exp (-(d : ℝ))
  have hT : 0 ≤ T := tsum_nonneg (fun _ => Real.exp_nonneg _)
  let B := c.vertex + θ + 2
  have hV := (vertex_pos c).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let H := (P + L) * Real.exp θ + T
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let C := 1 + B^2 + H
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun D hD => ?_⟩
  have hHC : H ≤ C := by dsimp only [C]; linarith [sq_nonneg B]
  have hBC : B^2 ≤ C := by dsimp [C]; linarith
  have hOne : (1 : ℝ) ≤ C := by dsimp only [C]; linarith [sq_nonneg B]
  have hDpoly : (1 + D)^2 ≤ Real.exp (C * (1+D)^2) := by
    calc
      _ ≤ C * (1+D)^2 := le_mul_of_one_le_left (sq_nonneg _) hOne
      _ ≤ _ := by linarith [Real.add_one_le_exp (C * (1+D)^2)]
  have hA₀ : 0 ≤ Real.log (max 1 (c.vertex * D)) + θ + 1 := by
    have hh := Real.log_nonneg (le_max_left 1 (c.vertex * D))
    positivity
  have hLog : Real.log (max 1 (c.vertex * D)) ≤ 1 + c.vertex * D := by
    refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (le_max_left _ _))).trans ?_
    have hh : max 1 (c.vertex * D) ≤ 1 + c.vertex * D :=
      max_le (le_add_of_nonneg_right (mul_nonneg hV hD)) (le_add_of_nonneg_left zero_le_one)
    linarith
  have hA : Real.log (max 1 (c.vertex * D)) + θ + 1 ≤ B * (1+D) := by
    dsimp only [B]
    nlinarith only [hLog, hV, hD, hθ, mul_nonneg hθ hD]
  have hExp : Real.exp ((Real.log (max 1 (c.vertex * D)) + θ + 1)^2) ≤
      Real.exp (C * (1+D)^2) := by
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ hA₀ hA 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
  have hDP : P * D + L * D^2 ≤ (P+L) * (1+D)^2 := by
    rw [add_mul]
    gcongr <;> nlinarith
  calc
    _ ≤ (P+L) * (1+D)^2 * Real.exp θ +
        T * Real.exp ((Real.log (max 1 (c.vertex * D)) + θ + 1)^2) :=
      add_le_add (mul_le_mul_of_nonneg_right hDP (Real.exp_nonneg _))
        (ordinaryDegreeBudget_exp_bound (mul_nonneg hV hD) θ)
    _ ≤ (P+L) * Real.exp (C * (1+D)^2) * Real.exp θ +
        T * Real.exp (C * (1+D)^2) := by gcongr
    _ = H * Real.exp (C * (1+D)^2) := by dsimp only [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hHC (Real.exp_nonneg _)

/-- Every physical number matrix entry, including equal input and output
counts, at the original lab-energy band. -/
def FullCollisionNumberEntryBound (x : Realized c) (D θ C : ℝ) : Prop :=
  ∀ (n m : ℕ) (v u y : x.H.E),
    boundedEnergy x D v → boundedEnergy x D u →
    x.F.number.P {(n : ℝ)} v = v → x.F.number.P {(m : ℝ)} u = u →
    Graph x.K.operator v y →
    ‖⟪u,y⟫_ℂ‖ ≤ C * ((n : ℝ)+1) * Real.exp (-θ * |(n : ℝ)-m|) * ‖v‖ * ‖u‖

/-- The actual full signed form admits a linear incoming-count price and
any fixed nonnegative exponential rate in the number jump. All laboratory
energy bands share a single quadratic-exponential growth majorant. -/
theorem exists_fullCollisionNumberEntryBound (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hr : OrdinaryBandReserve p A) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ → ℝ, ∀ D ≥ (0 : ℝ),
      0 ≤ B D ∧ B D ≤ C * Real.exp (C * (1+D)^2) ∧
        FullCollisionNumberEntryBound x D θ (B D) := by
  obtain ⟨P, hP, hpair⟩ := exists_canonical_pair_uniform_count_bound p A true
  obtain ⟨L, hL, hmark⟩ := exists_radialMarks_core_bound p A h.ratio_eq h.mark_radius
  obtain ⟨C, hC, hgrow⟩ := collisionNumberEntryCost_growth (c := c) P L θ hP hL hθ
  refine ⟨C, hC, collisionNumberEntryCost c P L θ, fun D hD => ?_⟩
  refine ⟨collisionNumberEntryCost_nonneg P L θ hP hL hD, hgrow D hD, ?_⟩
  intro n m v u y hv hu hn hm hy
  have hNv : finiteCount x n v := by
    have hf := (radialNumber_singleton_support x n hv).2
    rwa [radialNumber_singleton x n, hn] at hf
  have hNu : finiteCount x m u := by
    have hf := (radialNumber_singleton_support x m hu).2
    rwa [radialNumber_singleton x m, hm] at hf
  let a : collisionCoreSubmodule x := ⟨v,n,D,hv,hNv⟩
  let b : collisionCoreSubmodule x := ⟨u,m,D,hu,hNu⟩
  have hNa := finiteCount_mono (le_max_left n m) hNv
  have hNb := finiteCount_mono (le_max_right n m) hNu
  rw [g.2.1 (max n m) D v u y hv hu hNa hNb hy, ← collisionCoreElement_eq p _ a b hNa hNb,
    prescribedBlock_true_collisionCoreElement_add p A h.ratio_eq h.mark_radius h.integrable_ordinary]
  let δ := |(n : ℝ)-m|
  let N := (n : ℝ)+1
  let K := P * D + L * D^2
  let T := ∑' d, ordinaryDegreeBudget (c.vertex * D) θ univ d
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hT : 0 ≤ T := tsum_nonneg
    (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hD) _ _)
  have hbase : ‖collisionCoreElement p (adjustedPairAndMarksBlock A c) a b‖ ≤
      K * Real.exp θ * N * Real.exp (-θ * δ) * ‖a‖ * ‖b‖ := by
    by_cases hd : δ ≤ 1
    · rw [adjustedPairAndMarksBlock, add_assoc,
        collisionCoreElement_add_blocks (adjustedPairBlock_liftIntegrable p A)
          (collisionLiftIntegrable_add (originalMarkBlock_liftIntegrable p A h.ratio_eq)
            (addedMarkBlock_lift_integrable p A h.mark_radius))]
      have hp := hpair D hD n a b hv hu hNv
      have hl := hmark D hD n a b hv hu hNv
      have hs : Real.sqrt N ≤ N := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
          _ = N := Real.rpow_one N
      have hedge : 1 ≤ Real.exp θ * Real.exp (-θ * δ) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hd)])
      calc
        _ ≤ P * D * N * ‖a‖ * ‖b‖ + L * D^2 * Real.sqrt N * ‖a‖ * ‖b‖ :=
          (norm_add_le _ _).trans (add_le_add hp hl)
        _ ≤ P * D * N * ‖a‖ * ‖b‖ + L * D^2 * N * ‖a‖ * ‖b‖ := by gcongr
        _ = (K * N) * 1 * ‖a‖ * ‖b‖ := by dsimp only [K]; ring
        _ ≤ (K * N) * (Real.exp θ * Real.exp (-θ * δ)) * ‖a‖ * ‖b‖ := by gcongr
        _ = _ := by ring
    · rw [base_core_zero_of_one_lt a b n m hn hm (lt_of_not_ge hd), norm_zero]
      positivity
  have hjump := radialJump_number p v u n m
  rw [hn, hm] at hjump
  have hord : RadialOrdinaryBound p A D a b := fun S k => hr S k D v u hD hv hu
  have ho := hjump.ordinary_weighted (p := p) (v := a) (w := b) hD hθ hord
  have hOrdCost : T * Real.exp (-θ * δ) * ‖a‖ * ‖b‖ ≤
      T * N * Real.exp (-θ * δ) * ‖a‖ * ‖b‖ := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hT hN)
        (Real.exp_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  change _ ≤ (K * Real.exp θ + T) * N * Real.exp (-θ * δ) * ‖a‖ * ‖b‖
  simp only [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hbase (ho.trans hOrdCost))

/-- Project the full signed collision graph into one exact output count
without an additional energy truncation or a loss in the estimate. -/
theorem FullCollisionNumberEntryBound.output_slice (g : GeneratorLaw p A true)
    {D θ C : ℝ} (hC : 0 ≤ C) (hb : FullCollisionNumberEntryBound x D θ C)
    (n m : ℕ) {v y : x.H.E} (hv : boundedEnergy x D v)
    (hn : x.F.number.P {(n : ℝ)} v = v) (hy : Graph x.K.operator v y) :
    ‖x.F.number.P {(m : ℝ)} y‖ ≤
      C * ((n : ℝ)+1) * Real.exp (-θ * |(n : ℝ)-m|) * ‖v‖ := by
  have hyD : boundedEnergy x D y := by
    have hg := generator_charge g (measurable_fst (measurableSet_Iic (a := D))) hy
    rw [← x.F.totalEnergy _ measurableSet_Iic] at hg
    change Graph x.K.operator (x.F.energy.P (Iic D) v) (x.F.energy.P (Iic D) y) at hg
    rw [show x.F.energy.P (Iic D) v = v from hv] at hg
    exact QG.Spectral.graphUnique hg hy
  let P := x.F.number.P {(m : ℝ)}
  let w := P y
  have hP : P * P = P := by
    dsimp only [P]
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  have hw : P w = w := DFunLike.congr_fun hP y
  have hwD : boundedEnergy x D w := by
    have he := (radialNumber_singleton_support x m hyD).1
    rwa [radialNumber_singleton] at he
  have h := hb n m v w y hv hwD hn hw hy
  have hAdj : P.adjoint = P := (x.F.number.symm _ (measurableSet_singleton (m : ℝ))).adjoint_eq
  have hinner : ⟪w,y⟫_ℂ = ⟪w,w⟫_ℂ := by
    calc
      _ = ⟪P w,y⟫_ℂ := by rw [hw]
      _ = ⟪w,P.adjoint y⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = _ := by rw [hAdj]
  rw [hinner, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
  rcases (norm_nonneg w).eq_or_lt with hz | hz
  · change ‖w‖ ≤ _
    rw [← hz]
    positivity
  · exact le_of_mul_le_mul_right h hz

/-- The estimates apply in particular to the original installed signed
realization used by the canonical upper-clocking group. -/
theorem exists_installed_fullCollisionNumberEntryBound (h : FullCollisionCoreBounds p A)
    (hr : OrdinaryBandReserve p A) (r : ℕ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ → ℝ, ∀ D ≥ (0 : ℝ),
      0 ≤ B D ∧ B D ≤ C * Real.exp (C * (1+D)^2) ∧
        FullCollisionNumberEntryBound h.fullSignedRealization D ((r : ℝ)+1) (B D) := by
  have hr' : OrdinaryBandReserve h.fullSignedPackets A := by
    with_unfolding_all exact hr
  exact exists_fullCollisionNumberEntryBound (installedBounds h)
    h.fullSignedRealization_generator hr' _ (by positivity)

end QG.Scalar.Scattering
