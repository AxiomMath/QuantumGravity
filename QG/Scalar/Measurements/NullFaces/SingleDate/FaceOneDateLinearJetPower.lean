import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWickQuadraticPower
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberMultiplier
import QG.Scalar.Laboratory.Resets.ResetNumber

/-! Dimension-independent integer number-graph prices for linear coordinate jets. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Oscillator QG.Spectral QG.Recognition
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private norm_kernel_sum norm_of_core_pairing mixedWeight mixed_inv_sq_bound weight_create_shift
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberCore
open private wickPower_dense from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWickQuadraticPower
open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

local notation "G" => core hh U
local notation "W" => weight hh U

private def linearCreate (hbar : ℝ) (a : Fin n → ℂ) : Module.End ℂ (CorePoly n) :=
  ∑ i, a i • create hbar i

private def linearRemove (hbar : ℝ) (a : Fin n → ℂ) : Module.End ℂ (CorePoly n) :=
  ∑ i, a i • annihilate hbar i

/-- The squared Euclidean mass of the coefficients on the remaining jet leg. -/
def oneDateLinearJetSq (a : Fin n → ℂ) : ℝ :=
  ∑ i, ‖a i‖^2

private theorem linearCreate_bound (a : Fin n → ℂ) (p : CorePoly n) :
    ‖G (linearCreate hbar a p)‖ ≤ Real.sqrt (oneDateLinearJetSq a) *
      ‖G (W (fun v => mixedWeight (Oscillator.level v)) p)‖ := by
  apply norm_of_core_pairing hh U _ (by positivity)
  intro q
  let l (i : Fin n) := G (W (fun v => (mixedWeight (Oscillator.level v))⁻¹) (annihilate hbar i q))
  let z := G (W (fun v => mixedWeight (Oscillator.level v)) p)
  have hpair (i : Fin n) : ⟪G q, G (create hbar i p)⟫_ℂ = ⟪l i, z⟫_ℂ := by
    rw [← core_annihilate_inner]
    dsimp only [l, z]
    rw [wick_weight_inner hh U, ← Module.End.mul_apply, ← weight_mul]
    have he (v : Occupation n) : (mixedWeight (Oscillator.level v))⁻¹ * mixedWeight (Oscillator.level v) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 + (Oscillator.level v : ℝ))).ne'
    simp only [he, weight_one, Module.End.one_apply]
  simp only [linearCreate, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    inner_sum, inner_smul_right, hpair]
  rw [mul_assoc]
  change ‖∑ i, a i • ⟪l i, z⟫_ℂ‖ ≤ _
  apply norm_kernel_sum _ _ (by positivity)
  calc
    _ ≤ ∑ i, ‖l i‖^2 * ‖z‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_pow]
      exact (mul_le_mul_of_nonneg_right (mixed_inv_sq_bound hh U q) (sq_nonneg ‖z‖)).trans_eq (mul_comm _ _)

private theorem linearCreate_power (s : ℕ) (a : Fin n → ℂ) (p : CorePoly n) :
    ‖G (W (powerWeight s) (linearCreate hbar a p))‖ ≤
      ((2 : ℝ)^(s+1) * Real.sqrt (oneDateLinearJetSq a)) * ‖G (W (powerWeight (s+1)) p)‖ := by
  let f (d : ℕ) : ℝ := (1 + (d : ℝ))^s
  let b (v : Occupation n) := f (Oscillator.level v + 1)
  have hShift :
      W (powerWeight s) (linearCreate hbar a p) = linearCreate hbar a (W b p) := by
    simp only [linearCreate, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact LinearMap.congr_fun (weight_create_shift hh U f i) p
  rw [hShift]
  refine (linearCreate_bound hh U a (W b p)).trans ?_
  have hW : ‖G (W (fun v => mixedWeight (Oscillator.level v)) (W b p))‖ ≤
      (2 : ℝ)^(s+1) * ‖G (W (powerWeight (s+1)) p)‖ := by
    rw [← Module.End.mul_apply, ← weight_mul]
    have hWeight (v : Occupation n) :
        |(1 : ℝ) * (mixedWeight (Oscillator.level v) * b v)| ≤ (2 : ℝ)^(s+1) * powerWeight (s+1) v := by
      dsimp only [b, f, mixedWeight]
      rw [one_mul, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one,
        show (1 + ((Oscillator.level v : ℝ) + 1)) = 2 + (Oscillator.level v : ℝ) by ring]
      let x := 2 + (Oscillator.level v : ℝ)
      have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (Oscillator.level v)]
      have hR : Real.sqrt x ≤ x := by
        have hz : 0 ≤ x := zero_le_one.trans hx
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) hz).mp
        rw [Real.sq_sqrt hz, pow_two]
        exact le_mul_of_one_le_right hz hx
      have hX : x ≤ 2 * (1 + (Oscillator.level v : ℝ)) := by
        dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (Oscillator.level v)]
      calc
        _ ≤ x ^ (s+1) := by
          rw [pow_succ, mul_comm (x^s)]
          exact mul_le_mul_of_nonneg_right hR (pow_nonneg (zero_le_one.trans hx) _)
        _ ≤ (2 * (1 + (Oscillator.level v : ℝ)))^(s+1) :=
          pow_le_pow_left₀ (zero_le_one.trans hx) hX _
        _ = _ := by rw [mul_pow, powerWeight]
    simpa only [abs_one, one_mul] using weight_norm_scaled_le hh U (s := 1)
      (t := (2 : ℝ)^(s+1)) (by positivity) hWeight p
  exact (mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg _)).trans_eq (by ring)

private theorem linearRemove_power (s : ℕ) (a : Fin n → ℂ) (p : CorePoly n) :
    ‖G (W (powerWeight s) (linearRemove hbar a p))‖ ≤
      Real.sqrt (oneDateLinearJetSq a) * ‖G (W (powerWeight (s+1)) p)‖ := by
  simp only [linearRemove, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply norm_kernel_sum _ _ (norm_nonneg _)
  change (∑ i, ‖G (W (fun v => (1 + (Oscillator.level v : ℝ))^s) (annihilate hbar i p))‖^2) ≤ _
  rw [wick_weighted_lowering_sq hh U (fun d : ℕ => (1 + (d : ℝ))^s) p, weight_form, weight_norm_sq]
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hv : ((Oscillator.level v - 1 : ℕ) : ℝ) ≤ (Oscillator.level v : ℝ) := by
    exact_mod_cast Nat.sub_le (Oscillator.level v) 1
  have hScale : (Oscillator.level v : ℝ) ≤ (1 + (Oscillator.level v : ℝ))^2 := by
    nlinarith [sq_nonneg (Oscillator.level v : ℝ)]
  let x : ℝ := 1 + ((Oscillator.level v - 1 : ℕ) : ℝ)
  let y : ℝ := 1 + (Oscillator.level v : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxy : x ≤ y := add_le_add_right hv _
  have hP : (x^s)^2 ≤ (y^s)^2 :=
    pow_le_pow_left₀ (pow_nonneg hx _) (pow_le_pow_left₀ hx hxy _) _
  change (Oscillator.level v : ℝ) * (x^s)^2 ≤ (y^(s+1))^2
  calc
    _ ≤ y^2 * (y^s)^2 := mul_le_mul hScale hP (sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [pow_succ y s, mul_pow, mul_comm]

private def linearJetPoly (hbar : ℝ) (a : Fin n → ℂ) : Module.End ℂ (CorePoly n) :=
  linearCreate hbar a + linearRemove hbar a

private theorem linearJet_powerCore (s : ℕ) (a : Fin n → ℂ) (p : CorePoly n) :
    ‖G (W (powerWeight s) (linearJetPoly hbar a p))‖ ≤
      (3 * (2 : ℝ)^s * Real.sqrt (oneDateLinearJetSq a)) * ‖G (W (powerWeight (s+1)) p)‖ := by
  simp only [linearJetPoly, LinearMap.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (linearCreate_power hh U s a p)
    (linearRemove_power hh U s a p)).trans ?_)
  have ht : (1 : ℝ) ≤ (2 : ℝ)^s := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
    (mul_nonneg (Real.sqrt_nonneg (oneDateLinearJetSq a)) (norm_nonneg (G (W (powerWeight (s+1)) p))))]

/-- Linear symbol in the same variance-one coordinates as the centered Wick symbol. -/
def oneDateLinearJetSymbol (hbar : ℝ) (a : Fin n → ℂ) (x : Coord n) : ℂ :=
  ∑ i, a i * ((scale hbar : ℂ)⁻¹ * (x i : ℂ))

include hh in
private theorem linearJet_realize (a : Fin n → ℂ) (p : CorePoly n) (x : Coord n) :
    realize hbar (linearJetPoly hbar a p) x =
      oneDateLinearJetSymbol hbar a x * realize hbar p x := by
  have hLadder (i : Fin n) :
      realize hbar (create hbar i p + annihilate hbar i p) x =
        ((scale hbar : ℂ)⁻¹ * (x i : ℂ)) * realize hbar p x := by
    have h := congrArg (fun z => realize hbar z x) (q_ladders hh i p)
    have hCanon := congrFun (canonical_realize hh (.inl i) p) x
    rw [← hCanon, canonical] at h
    rw [show (annihilate hbar i p + create hbar i p) =
      create hbar i p + annihilate hbar i p by exact add_comm _ _] at h
    change (x i : ℂ) * realize hbar p x =
      realize hbar ((scale hbar : ℂ) • (create hbar i p + annihilate hbar i p)) x at h
    rw [show realize hbar ((scale hbar : ℂ) • (create hbar i p + annihilate hbar i p)) x =
      (scale hbar : ℂ) * realize hbar (create hbar i p + annihilate hbar i p) x by
      simp [realize_apply, polyAt, MvPolynomial.smul_eq_C_mul] ; ring] at h
    rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ (scale_ne hh), one_mul]
  have hsum : linearJetPoly hbar a p = ∑ i, a i • (create hbar i p + annihilate hbar i p) := by
    simp only [linearJetPoly, linearCreate, linearRemove, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_add, Finset.sum_add_distrib]
  rw [hsum, oneDateLinearJetSymbol, Finset.sum_mul]
  simp only [realize_apply, polyAt, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change realize hbar (a i • (create hbar i p + annihilate hbar i p)) x =
    a i * ((scale hbar : ℂ)⁻¹ * (x i : ℂ)) * realize hbar p x
  rw [mul_assoc, ← hLadder i]
  simp [realize_apply, polyAt, MvPolynomial.smul_eq_C_mul] ; ring

private def linearJetBounded (s : ℕ) (a : Fin n → ℂ) : Op H :=
  ((G).comp ((W (powerWeight s)).comp (linearJetPoly hbar a))).extendOfNorm
    ((G).comp (W (powerWeight (s+1))))

private theorem linearJetBounded_core (s : ℕ) (a : Fin n → ℂ) (p : CorePoly n) :
    linearJetBounded hh U s a (G (W (powerWeight (s+1)) p)) =
      G (W (powerWeight s) (linearJetPoly hbar a p)) :=
  LinearMap.extendOfNorm_eq (wickPower_dense hh U (s+1)) ⟨_, linearJet_powerCore hh U s a⟩ p

/-- The linear multiplier loses one full integer number order, with a
price uniform in the number of coordinates. The output is identified
by its actual Lebesgue-almost-everywhere symbol. -/
theorem oneDateLinearJet_powerGraph (s : ℕ) (a : Fin n → ℂ) {v w : H.E}
    (hw : Graph (numberOp hh U (s+1)) v w) :
    ∃ y z, (∀ᵐ x ∂(volume : Measure (Coord n)), U y x = oneDateLinearJetSymbol hbar a x * U v x) ∧
      Graph (numberOp hh U s) y z ∧
      ‖z‖ ≤ (3 * (2 : ℝ)^s * Real.sqrt (oneDateLinearJetSq a)) * ‖w‖ := by
  let z := linearJetBounded hh U s a w
  let J := inversePower (number hh U) (s : ℝ)
  let y := J z
  have hI := (inversePowerAt (number_nonnegative hh U) (Nat.cast_nonneg s)).1
  have hBound : ‖linearJetBounded hh U s a‖ ≤
      3 * (2 : ℝ)^s * Real.sqrt (oneDateLinearJetSq a) :=
    LinearMap.opNorm_extendOfNorm_le (wickPower_dense hh U (s+1)) (by positivity)
      (linearJet_powerCore hh U s a)
  obtain ⟨vSeq, hvSeq, ht⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core hh U (s+1) v w).mp hw)
  choose p hp using hvSeq
  have hV : Tendsto (fun i => G (p i)) atTop (𝓝 v) :=
    ht.fst_nhds.congr fun i => (congrArg Prod.fst (hp i)).symm
  have hW : Tendsto (fun i => G (W (powerWeight (s+1)) (p i))) atTop (𝓝 w) :=
    ht.snd_nhds.congr fun i => (congrArg Prod.snd (hp i)).symm
  have hZ : Tendsto (fun i => G (W (powerWeight s) (linearJetPoly hbar a (p i)))) atTop (𝓝 z) :=
    (((linearJetBounded hh U s a).continuous.tendsto w).comp hW).congr
      (fun i => linearJetBounded_core hh U s a (p i))
  have hJ (i : ℕ) : J (G (W (powerWeight s) (linearJetPoly hbar a (p i)))) =
      G (linearJetPoly hbar a (p i)) := by
    simpa only [zero_smul, sub_zero] using
      (hI _ _).mp (numberOp_poly hh U s (linearJetPoly hbar a (p i)))
  have hY : Tendsto (fun i => G (linearJetPoly hbar a (p i))) atTop (𝓝 y) :=
    ((J.continuous.tendsto z).comp hZ).congr hJ
  refine ⟨y, z, ?_, graphMem.mpr ((numberOp_closed hh U s).mem_of_tendsto
    (hY.prodMk_nhds hZ) (Eventually.of_forall fun i =>
      graphMem.mp (numberOp_poly hh U s (linearJetPoly hbar a (p i))))),
    ((linearJetBounded hh U s a).le_opNorm w).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))⟩
  obtain ⟨A, hA, hvA⟩ := (tendstoInMeasure_of_tendsto_Lp ((U.continuous.tendsto v).comp hV)).exists_seq_tendsto_ae
  obtain ⟨D, hD, hyD⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((U.continuous.tendsto y).comp hY).comp hA.tendsto_atTop)).exists_seq_tendsto_ae
  have hPoly : ∀ᵐ x ∂(volume : Measure (Coord n)), ∀ i,
      U (G (linearJetPoly hbar a (p (A (D i))))) x =
      oneDateLinearJetSymbol hbar a x * U (G (p (A (D i)))) x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [core_rep hh U (linearJetPoly hbar a (p (A (D i)))), core_rep hh U (p (A (D i)))] with x hy hv
    rw [hy, hv, linearJet_realize hh]
  filter_upwards [hvA, hyD, hPoly] with x hx hy hP
  exact tendsto_nhds_unique hy
    (((hx.comp hD.tendsto_atTop).const_mul (oneDateLinearJetSymbol hbar a x)).congr (fun i => (hP i).symm))

end QG.Scalar.Laboratory
