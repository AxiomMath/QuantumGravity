import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryArity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore
import Mathlib.Analysis.Normed.Operator.Extend

/-! Summability and bounded realization of the higher ordinary Wick form. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

private theorem fixedTotal_shifted_sector_norm_sum_le {P : Four} {hP : P ∈ futureCone}
    (u v : FixedTotalOccupationSum P hP) (a b : ℕ) (s : Finset ℕ) :
    (∑ n ∈ s, ‖u (a+n)‖ * ‖v (b+n)‖) ≤ ‖u‖ * ‖v‖ := by
  have hnorm (w : FixedTotalOccupationSum P hP) (k : ℕ) :
      (∑ n ∈ s, ‖w (k+n)‖ ^ 2) ≤ ‖w‖ ^ 2 := by
    have hw : HasSum (fun n => ‖w n‖ ^ 2) (‖w‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
    rw [← hw.tsum_eq, ← Finset.sum_image (f := fun n : ℕ => ‖w n‖ ^ 2)
      (g := fun n => k+n) (fun _ _ _ _ h => Nat.add_left_cancel h)]
    exact hw.summable.sum_le_tsum _ fun _ _ => sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc
    _ ≤ (∑ n ∈ s, ‖u (a+n)‖ ^ 2) * ∑ n ∈ s, ‖v (b+n)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul (hnorm u a) (hnorm v b) (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

private theorem sum_fixedTotal_arity_le {P : Four} {hP : P ∈ futureCone}
    (M : BlockLaw) (N : ℕ) (u v : FixedTotalOccupationSum P hP)
    (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) (hFs : Summable F)
    (h : ∀ a b n, ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v)‖ ≤ F (2+a+(2+b)) / ((2+a+(2+b) : ℕ)+1 : ℝ) *
        ‖u (a+n)‖ * ‖v (b+n)‖) :
    (∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
      ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖) ≤
        (∑' d, F d) * ‖u‖ * ‖v‖ := by
  let L := Finset.range (N+1)
  let C (x : ℕ × ℕ) : ℝ := F (x.1+x.2) / ((x.1+x.2 : ℕ)+1 : ℝ)
  let Q (a b : ℕ) : ℝ := C (2+a,2+b)
  let g (a b n : ℕ) : ℝ := ‖u (a+n)‖ * ‖v (b+n)‖
  have hC (x : ℕ × ℕ) : 0 ≤ C x := div_nonneg (hF _) (by positivity)
  have hentry (a b n : ℕ) : ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v)‖ ≤ Q a b * g a b n := by
    simpa only [Q, C, g, mul_assoc] using h a b n
  obtain ⟨hCs, hCt⟩ := arity_tsum_of_degree F hF hFs
  calc
    _ ≤ ∑ n ∈ L, ∑ a ∈ L, ∑ b ∈ L, Q a b * g a b n := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hsub : Finset.range (N-n+1) ⊆ L := Finset.range_mono (by omega)
      apply (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b n).trans
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun b _ _ => mul_nonneg (hC (2+a,2+b)) (by unfold g; positivity)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (hC (2+a,2+b)) (by unfold g; positivity)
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

private theorem exists_fixedTotalBounded_of_core_bound (M : BlockLaw) (hs : SymmetricBlocks M)
    {P : Four} (hP : P ∈ futureCone) (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u v : fixedTotalFiniteOccupations P hP,
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖u‖ * ‖v‖) :
    let H := fixedTotalOccupationSumHilbert P hP
    let D := fixedTotalFiniteOccupations P hP
    ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧ ∀ u v : D,
      ⟪(v : H.E), B u⟫_ℂ = fixedTotalOccupationCoreElement M u v := by
  intro H D
  have hd := dense_fixedTotalFiniteOccupations P hP
  have hd' : DenseRange (D.subtype : D → H.E) := hd.denseRange_val
  let F := fixedTotalOccupationCoreForm M hs hI
  have hF (u : D) : ∃ C', ∀ v, ‖F u v‖ ≤ C' * ‖v‖ := ⟨C * ‖u‖, hb u⟩
  let T := rieszCoreOperator hd' F hF
  let L : D →ₗ[ℂ] H.E := T.toFun
  have hl (u : D) : ‖L u‖ ≤ C * ‖u‖ :=
    rieszCoreOperator_norm_le hd' F hF u _ (mul_nonneg hC (norm_nonneg _)) (hb u)
  let B : Op H := L.extendOfNorm D.subtype
  have hB (u : D) : B u = L u := LinearMap.extendOfNorm_eq hd' ⟨C, hl⟩ u
  have hpair (u v : D) : ⟪(v : H.E), B u⟫_ℂ = fixedTotalOccupationCoreElement M u v := by
    rw [hB]
    exact rieszCoreOperator_inner hd' F hF u v
  refine ⟨B, ?_, B.opNorm_le_bound hC (LinearMap.norm_extendOfNorm_apply_le hd' C hl), hpair⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply DFunLike.coe_injective
  apply Continuous.ext_on hd B.adjoint.continuous B.continuous
  intro u hu
  let u' : D := ⟨u,hu⟩
  apply hd'.eq_of_inner_right ℂ
  intro v
  change ⟪(v : H.E), B.adjoint (u' : H.E)⟫_ℂ = ⟪(v : H.E), B (u' : H.E)⟫_ℂ
  rw [B.adjoint_inner_right, hB v, hB u']
  have hsym := fixedTotalOccupationCoreOperator_symmetric M hs hI hF
  exact hsym v u'

/-- At each physical total, the uniform degree reserve controls the
absolute sum over finite Wick cutoffs and gives a bounded self-adjoint
ordinary operator on the full screened occupation sum. -/
theorem exists_fixedTotalHigherOrdinary_bounded (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants)
        {D : ℝ} (_hD : 0 ≤ D) {P : Four} (hP : P ∈ futureCone), P.1 ≤ D →
        ∀ S : Set ℕ,
        let H := fixedTotalOccupationSumHilbert P hP
        let Core := fixedTotalFiniteOccupations P hP
        let M := higherOrdinaryBlock A c S
        let C := ∑' d, ordinaryDegreeBudget (c.vertex*D) 0 S d
        (∀ N, FixedTotalCompressionIntegrable M P hP N) ∧
          (∀ N (u v : FixedTotalOccupationSum P hP),
            (∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
              ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖)
                ≤ C * ‖u‖ * ‖v‖) ∧
          ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧ ∀ u v : Core,
            ⟪(v : H.E), B u⟫_ℂ = fixedTotalOccupationCoreElement M u v := by
  obtain ⟨R, hR, hp, hcapR, hArity⟩ := exists_fixedTotalHigherOrdinary_arity_reserve cap hcap
  refine ⟨R, hR, hp, hcapR, ?_⟩
  intro A hA c D hD P hP hPD S H Core M C
  let F := ordinaryDegreeBudget (c.vertex*D) 0 S
  have hU := mul_nonneg (vertex_pos c).le hD
  have hF := ordinaryDegreeBudget_nonneg hU 0 S
  have hFs := summable_ordinaryDegreeBudget hU 0 S
  have hI (N : ℕ) : FixedTotalCompressionIntegrable M P hP N := by
    intro n _ a _ b _ u v
    exact (hArity A hA c a b n hD hP hPD u v S).1
  have hsum (N : ℕ) (u v : FixedTotalOccupationSum P hP) :
      (∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
        ‖fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u)
          (fixedTotalOccupationSumWave v)‖) ≤ C * ‖u‖ * ‖v‖ :=
    sum_fixedTotal_arity_le M N u v F hF hFs fun a b n => (hArity A hA c a b n hD hP hPD u v S).2
  refine ⟨hI, hsum, exists_fixedTotalBounded_of_core_bound M (symmetric_higherOrdinaryBlock A c S)
    hP hI (tsum_nonneg hF) ?_⟩
  intro u v
  unfold fixedTotalOccupationCoreElement fixedTotalLiftElement
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _))).trans ?_
  exact hsum _ u.val v.val

end QG.Scalar.Scattering
