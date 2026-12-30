import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightLimit
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialSmallMassCore

/-! The higher ordinary lift is bounded with the same occupation weight on
both sides. The spectators cancel from the ratio of the two weights. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotal_shifted_sector_norm_sum_le from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinarySum
open private norm_le_of_occupationCore_inner from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialSmallMassCore

variable {P : Four} {hP : P ∈ futureCone}
local notation "Fibre" => FixedTotalOccupationSum P hP

private theorem inner_fixedTotalWeightCut_swap (β : ℝ) (hβ : 0 ≤ β) (N : ℕ)
    (u v : Fibre) : ⟪u, fixedTotalWeightCut β hβ N v⟫_ℂ =
      ⟪fixedTotalWeightCut β hβ N u, v⟫_ℂ := by
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [fixedTotalWeightCut_apply, fixedTotalWeightCut_apply]
  split_ifs
  · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · rw [inner_zero_left, inner_zero_right]

private theorem norm_fixedTotalWeightCut_coord_le (β : ℝ) (hβ : 0 ≤ β) (N n : ℕ) (u : Fibre) :
    ‖fixedTotalWeightCut β hβ N u n‖ ≤ Real.exp (β*n) * ‖u n‖ := by
  rw [fixedTotalWeightCut_apply]
  split_ifs
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · rw [norm_zero]
    positivity

private theorem norm_fixedTotalWeightDecode_coord (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (u : Fibre) :
    ‖fixedTotalWeightDecode β hβ u n‖ = Real.exp (-β*n) * ‖u n‖ := by
  rw [fixedTotalWeightDecode_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

private theorem ordinaryDegreeBudget_weight (U β : ℝ) (S : Set ℕ) (d : ℕ) :
    ordinaryDegreeBudget U 0 S d * Real.exp (β*d) = ordinaryDegreeBudget U β S d := by
  unfold ordinaryDegreeBudget
  split <;> simp

private theorem sum_weighted_arity_majorant (N : ℕ) (u v : Fibre)
    (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) (hFs : Summable F) :
    (∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
      F (2+a+(2+b)) / ((2+a+(2+b) : ℕ)+1 : ℝ) * ‖u (a+n)‖ * ‖v (b+n)‖) ≤
        (∑' d, F d) * ‖u‖ * ‖v‖ := by
  let L := Finset.range (N+1)
  let C (x : ℕ × ℕ) : ℝ := F (x.1+x.2) / ((x.1+x.2 : ℕ)+1 : ℝ)
  let Q (a b : ℕ) : ℝ := C (2+a,2+b)
  let g (a b n : ℕ) : ℝ := ‖u (a+n)‖ * ‖v (b+n)‖
  have hC (x : ℕ × ℕ) : 0 ≤ C x := div_nonneg (hF _) (by positivity)
  obtain ⟨hCs, hCt⟩ := arity_tsum_of_degree F hF hFs
  calc
    _ ≤ ∑ n ∈ L, ∑ a ∈ L, ∑ b ∈ L, Q a b * g a b n := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hsub : Finset.range (N-n+1) ⊆ L := Finset.range_mono (by omega)
      simpa only [Q, C, g, mul_assoc] using
        ((Finset.sum_le_sum fun a (_ : a ∈ Finset.range (N-n+1)) =>
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun b _ _ => mul_nonneg (hC (2+a,2+b)) (by positivity))).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
            Finset.sum_nonneg fun b _ => mul_nonneg (hC (2+a,2+b)) (by positivity)))
    _ = ∑ a ∈ L, ∑ b ∈ L, ∑ n ∈ L, Q a b * g a b n := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ (∑ a ∈ L, ∑ b ∈ L, Q a b) * (‖u‖ * ‖v‖) := by
      simp only [Finset.sum_mul, ← Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (fixedTotal_shifted_sector_norm_sum_le u v a b L) (hC (2+a,2+b))
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      let e (z : ℕ × ℕ) := (2+z.1, 2+z.2)
      change Summable C at hCs
      change (∑' j, C j) = ∑' d, F d at hCt
      have hsum : (∑ a ∈ L, ∑ b ∈ L, Q a b) = ∑ j ∈ (L.product L).image e, C j := by
        rw [Finset.sum_image (f := C) (fun p _ q _ h => Prod.ext
          (Nat.add_left_cancel (congrArg Prod.fst h)) (Nat.add_left_cancel (congrArg Prod.snd h)))]
        exact (Finset.sum_product L L (fun z => C (e z))).symm
      rw [hsum, ← hCt]
      exact hCs.sum_le_tsum _ fun j _ => hC j

/-- On the physical screened occupation sum the exact ordinary operator is
bounded in every fixed exponential occupation weight, uniformly in a cutoff
on the output. The budget is evaluated at the prescribed lab-energy ceiling
and charges the exponential only to the changed legs. -/
theorem exists_fixedTotal_weighted_ordinary_operator (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants)
        {D : ℝ} (_hD : 0 ≤ D) {P : Four} (hP : P ∈ futureCone), P.1 ≤ D → ∀ S : Set ℕ,
        let H := fixedTotalOccupationSumHilbert P hP
        let Core := fixedTotalFiniteOccupations P hP
        (∀ N, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c S) P hP N) ∧
        ∃ T : Op H, IsSelfAdjoint T ∧
          (∀ u v : Core, ⟪v.val, T u.val⟫_ℂ =
            fixedTotalOccupationCoreElement (higherOrdinaryBlock A c S) u v) ∧
          ∀ (β : ℝ) (hβ : 0 ≤ β) (N : ℕ),
            ‖(fixedTotalWeightCut β hβ N).comp (T.comp (fixedTotalWeightDecode β hβ))‖ ≤
              ∑' d, ordinaryDegreeBudget (c.vertex*D) β S d := by
  obtain ⟨R₁,hR₁,hp₁,hcap₁,hOrd⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  obtain ⟨R₂,hR₂,hp₂,hcap₂,hArity⟩ := exists_fixedTotalHigherOrdinary_arity_reserve cap hcap
  let R (d : ℕ) := min (R₁ d) (R₂ d)
  refine ⟨R, fun i j hij => min_le_min (hR₁ hij) (hR₂ hij), fun d => lt_min (hp₁ d) (hp₂ d),
    fun d => (min_le_left _ _).trans (hcap₁ d), ?_⟩
  intro A hA c D hD P hP hPD S H Core
  have hA₁ (d : ℕ) : A.R d ≤ R₁ d := (hA d).trans (min_le_left _ _)
  have hA₂ (d : ℕ) : A.R d ≤ R₂ d := (hA d).trans (min_le_right _ _)
  obtain ⟨hI, _, T, hTsa, _, hT⟩ := hOrd A hA₁ c hD hP hPD S
  refine ⟨hI, T, hTsa, hT, ?_⟩
  intro β hβ N
  let W := fixedTotalWeightCut (P := P) (hP := hP) β hβ N
  let J := fixedTotalWeightDecode (P := P) (hP := hP) β hβ
  let M := higherOrdinaryBlock A c S
  let F := ordinaryDegreeBudget (c.vertex*D) β S
  let V := W.comp (T.comp J)
  have hU : 0 ≤ c.vertex*D := mul_nonneg (vertex_pos c).le hD
  have hF := ordinaryDegreeBudget_nonneg hU β S
  have hFs := summable_ordinaryDegreeBudget hU β S
  have hB : 0 ≤ ∑' d, F d := tsum_nonneg hF
  have hrow (u v : H.E) (a b n : ℕ) :
      ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave (J u))
        (fixedTotalOccupationSumWave (W v))‖ ≤
        F (2+a+(2+b)) / ((2+a+(2+b) : ℕ)+1 : ℝ) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
    let d := 2+a+(2+b)
    let F₀ := ordinaryDegreeBudget (c.vertex*D) 0 S
    have hrow := (hArity A hA₂ c a b n hD hP hPD (J u) (W v) S).2
    change ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave (J u))
      (fixedTotalOccupationSumWave (W v))‖ ≤ F₀ d / ((d : ℝ)+1) * ‖J u (a+n)‖ * ‖W v (b+n)‖ at hrow
    have hC : 0 ≤ F₀ d / ((d : ℝ)+1) := div_nonneg
      (ordinaryDegreeBudget_nonneg hU 0 S _) (by positivity)
    have he : -β * ((a+n : ℕ) : ℝ) + β * ((b+n : ℕ) : ℝ) ≤ β * d := by
      push_cast
      dsimp only [d]
      push_cast
      nlinarith only [mul_nonneg hβ (Nat.cast_nonneg a), mul_nonneg hβ (show (0 : ℝ) ≤ 4 by norm_num)]
    refine hrow.trans ?_
    rw [norm_fixedTotalWeightDecode_coord]
    calc
      _ ≤ F₀ d / ((d : ℝ)+1) * (Real.exp (-β*(a+n : ℕ)) * ‖u (a+n)‖) *
          (Real.exp (β*(b+n : ℕ)) * ‖v (b+n)‖) :=
        mul_le_mul_of_nonneg_left (norm_fixedTotalWeightCut_coord_le β hβ N _ v)
          (mul_nonneg hC (by positivity))
      _ = F₀ d * Real.exp (-β * ((a+n : ℕ) : ℝ) + β * ((b+n : ℕ) : ℝ)) /
          ((d : ℝ)+1) * ‖u (a+n)‖ * ‖v (b+n)‖ := by rw [Real.exp_add]; ring
      _ ≤ F₀ d * Real.exp (β*d) / ((d : ℝ)+1) * ‖u (a+n)‖ * ‖v (b+n)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_monotone he)
          (ordinaryDegreeBudget_nonneg hU 0 S _)
      _ = _ := by rw [show F₀ d * Real.exp (β*d) = F d from ordinaryDegreeBudget_weight _ _ _ _]
  have hpair (u v : Core) : ‖⟪v.val, V u.val⟫_ℂ‖ ≤ (∑' d, F d) * ‖u.val‖ * ‖v.val‖ := by
    have hJ : J u.val ∈ Core := by
      obtain ⟨n, hn⟩ := u.property
      refine ⟨n, fun m hm => ?_⟩
      change fixedTotalWeightDecode β hβ u.val m = 0
      rw [fixedTotalWeightDecode_apply, hn m hm, smul_zero]
    have hW : W v.val ∈ Core := by
      refine ⟨N, fun m hm => ?_⟩
      change fixedTotalWeightCut β hβ N v.val m = 0
      rw [fixedTotalWeightCut_apply, ite_eq_right (Nat.not_le_of_lt hm)]
    let u' : Core := ⟨J u.val, hJ⟩
    let v' : Core := ⟨W v.val, hW⟩
    have he : ⟪v.val, V u.val⟫_ℂ = ⟪v'.val, T u'.val⟫_ℂ :=
      inner_fixedTotalWeightCut_swap β hβ N _ _
    rw [he, hT]
    unfold fixedTotalOccupationCoreElement fixedTotalLiftElement
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _))).trans ?_
    let N' := max u'.property.choose v'.property.choose
    calc
      _ ≤ ∑ n ∈ Finset.range (N'+1), ∑ a ∈ Finset.range (N'-n+1), ∑ b ∈ Finset.range (N'-n+1),
          F (2+a+(2+b)) / ((2+a+(2+b) : ℕ)+1 : ℝ) * ‖u.val (a+n)‖ * ‖v.val (b+n)‖ :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hrow u.val v.val a b n
      _ ≤ _ := sum_weighted_arity_majorant N' u.val v.val F hF hFs
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  let E := {u : H.E | ‖V u‖ ≤ (∑' d, F d) * ‖u‖}
  have hclosed : IsClosed E := isClosed_le V.continuous.norm (continuous_const.mul continuous_norm)
  exact closure_minimal (fun v hv => norm_le_of_occupationCore_inner (V v)
    (mul_nonneg hB (norm_nonneg v)) (fun w => hpair ⟨v,hv⟩ w)) hclosed
      (dense_fixedTotalFiniteOccupations P hP u)

end QG.Scalar.Scattering
