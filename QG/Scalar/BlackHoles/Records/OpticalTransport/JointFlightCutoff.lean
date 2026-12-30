import QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
import QG.Scalar.BlackHoles.Records.Memory.Flagged

/-! Joint count compression for simultaneous field and whole-guide rotations. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {H K M : Hilbert}

private theorem disjointProjections_sum {ι : Type*} (P : ι → Op H)
    (hP : ∀ i, IsStarProjection (P i)) (hd : Pairwise fun i j => P i * P j = 0)
    (s : Finset ι) : IsStarProjection (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi]
    apply (hP i).add hs
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => hd (fun he => hi (he ▸ hj))

private theorem norm_sum_sq {ι : Type*} (v : ι → H.E) (s : Finset ι)
    (hv : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ i ∈ s, ∑ j ∈ s, ⟪v j, v i⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => hv hj]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem norm_disjoint_compression_sum {ι : Type*} (s : Finset ι)
    (P B : ι → Op H) (hP : ∀ i, IsStarProjection (P i))
    (hd : Pairwise fun i j => P i * P j = 0) {b : ℝ} (hb : 0 ≤ b)
    (hB : ∀ i ∈ s, ‖B i‖ ≤ b) :
    ‖∑ i ∈ s, P i * B i * P i‖ ≤ b := by
  have horth (v : ι → H.E) : Pairwise fun i j => ⟪P i (v i), P j (v j)⟫_ℂ = 0 := by
    intro i j hij
    rw [← ContinuousLinearMap.adjoint_inner_right, (hP i).isSelfAdjoint.adjoint_eq]
    change ⟪v i, (P i * P j) (v j)⟫_ℂ = 0
    simp [hd hij]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  simp only [sum_apply, mul_apply_eq_comp]
  rw [norm_sum_sq _ _ (horth _)]
  calc
    _ ≤ ∑ i ∈ s, (b * ‖P i x‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (norm_nonneg _)
      calc
        _ ≤ ‖B i (P i x)‖ := by
          simpa using ((P i).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((hP i).norm_le _) (norm_nonneg _))
        _ ≤ b * ‖P i x‖ := ((B i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB i hi) (norm_nonneg _))
    _ = b ^ 2 * ‖(∑ i ∈ s, P i) x‖ ^ 2 := by
      rw [sum_apply, norm_sum_sq _ _ (horth fun _ => x), Finset.mul_sum]
      simp only [mul_pow]
    _ ≤ (b * ‖x‖) ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa using ((∑ i ∈ s, P i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((disjointProjections_sum P hP hd s).norm_le _) (norm_nonneg _))

private def jointCountSector (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (p : ℕ × ℕ) : Op M := J.left.pull (P p.1) * J.right.pull (Q p.2)

private theorem jointCountSector_star (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i)) (p : ℕ × ℕ) :
    IsStarProjection (jointCountSector J P Q p) := by
  have h₁ := split_left_projection J (hP p.1)
  have h₂ := split_left_projection (swapLegs J) (hQ p.2)
  exact h₁.mul h₂ (split_commute J (P p.1) (Q p.2))

private theorem jointCountSector_disjoint (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (hp : Pairwise fun i j => P i * P j = 0) (hq : Pairwise fun i j => Q i * Q j = 0) :
    Pairwise fun p q => jointCountSector J P Q p * jointCountSector J P Q q = 0 := by
  intro p q hpq
  apply onTotal (pairTotal J)
  rintro ⟨v,w⟩
  simp only [jointCountSector, mul_apply_eq_comp, J.first, J.second, zero_apply]
  by_cases h : p.1 = q.1
  · have hn : p.2 ≠ q.2 := fun hh => hpq (Prod.ext h hh)
    rw [show Q p.2 (Q q.2 w) = 0 from DFunLike.congr_fun (hq hn) w]
    exact map_zero ((pairWith (swapLegs J)) (P p.1 (P q.1 v)))
  · rw [show P p.1 (P q.1 v) = 0 from DFunLike.congr_fun (hp h) v]
    exact map_zero (pairWith J (Q p.2 (Q q.2 w)))

private def jointCountPairs (cap : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (cap + 1)).product (Finset.range (cap + 1))).filter
    (fun p => p.1 + p.2 ≤ cap)

private theorem mem_jointCountPairs (cap : ℕ) (p : ℕ × ℕ) :
    p ∈ jointCountPairs cap ↔ p.1 + p.2 ≤ cap := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h⟩

/-- Projection onto the common cutoff on the field aperture count and the
whole guide count, leaving all spectator factors unrestricted. -/
def jointCountProjection (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K) (cap : ℕ) : Op M :=
  ∑ p ∈ jointCountPairs cap, jointCountSector J P Q p

theorem jointCountProjection_star (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (hp : Pairwise fun i j => P i * P j = 0) (hq : Pairwise fun i j => Q i * Q j = 0) (cap : ℕ) :
    IsStarProjection (jointCountProjection J P Q cap) :=
  disjointProjections_sum (jointCountSector J P Q) (jointCountSector_star J P Q hP hQ)
    (jointCountSector_disjoint J P Q hp hq) _

theorem jointCountProjection_apply (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (cap n m : ℕ) (v : H.E) (w : K.E) (hv : ∀ i, P i v = if i = n then v else 0)
    (hw : ∀ j, Q j w = if j = m then w else 0) :
    jointCountProjection J P Q cap (J.pair v w) = if n + m ≤ cap then J.pair v w else 0 := by
  have hsector (p : ℕ × ℕ) : jointCountSector J P Q p (J.pair v w) =
      if p = (n,m) then J.pair v w else 0 := by
    rcases p with ⟨i,j⟩
    simp only [jointCountSector, mul_apply_eq_comp, J.second, J.first, hv, hw, Prod.mk.injEq]
    by_cases hi : i = n <;> by_cases hj : j = m <;>
      simp [hi, hj, show J.pair 0 w = 0 from map_zero (pairWith J w),
        show J.pair v 0 = 0 from map_zero (pairWith (swapLegs J) v),
        show J.pair 0 0 = 0 from map_zero (pairWith J 0)]
  rw [jointCountProjection, sum_apply]
  simp [hsector, Finset.sum_ite_eq', mem_jointCountPairs]

/-- Sum of the two lifted generators on the joint count support. `Q m`
measures `m` quanta in the whole attached stock or guide. -/
def jointCountGenerator (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (F : ℕ → Op H) (G : ℕ → Op K) (cap : ℕ) : Op M :=
  ∑ p ∈ jointCountPairs cap, jointCountSector J P Q p *
    (J.left.pull (F p.1) + J.right.pull (G p.2)) * jointCountSector J P Q p

/-- The combined norm costs `cap` times the larger one-body speed. Each
field and whole-guide sector pays only for its own occupation. -/
theorem jointCountGenerator_norm (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (hp : Pairwise fun i j => P i * P j = 0) (hq : Pairwise fun i j => Q i * Q j = 0)
    (F : ℕ → Op H) (G : ℕ → Op K) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hF : ∀ n, ‖F n‖ ≤ n * f) (hG : ∀ n, ‖G n‖ ≤ n * g) (cap : ℕ) :
    ‖jointCountGenerator J P Q F G cap‖ ≤ cap * max f g := by
  apply norm_disjoint_compression_sum _ _ _ (jointCountSector_star J P Q hP hQ)
    (jointCountSector_disjoint J P Q hp hq) (mul_nonneg (Nat.cast_nonneg _) (hf.trans (le_max_left _ _)))
  intro p hp
  have hc : (p.1 : ℝ) + p.2 ≤ cap := by
    exact_mod_cast (mem_jointCountPairs cap p).mp hp
  calc
    _ ≤ ‖F p.1‖ + ‖G p.2‖ := (norm_add_le _ _).trans
      (add_le_add (pullNorm J.left.toOperation _) (pullNorm J.right.toOperation _))
    _ ≤ p.1 * f + p.2 * g := add_le_add (hF _) (hG _)
    _ ≤ (p.1 + p.2 : ℝ) * max f g := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    _ ≤ cap * max f g := mul_le_mul_of_nonneg_right hc (hg.trans (le_max_right _ _))

/-- The compression of skew generators on the two factors is skew on the
whole relative laboratory, with zero extension outside the joint cutoff. -/
theorem jointCountGenerator_skew (J : Split H K M) (P : ℕ → Op H) (Q : ℕ → Op K)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (F : ℕ → Op H) (G : ℕ → Op K) (hF : ∀ n, (F n).adjoint = -F n)
    (hG : ∀ n, (G n).adjoint = -G n) (cap : ℕ) :
    (jointCountGenerator J P Q F G cap).adjoint = -jointCountGenerator J P Q F G cap := by
  change star (jointCountGenerator J P Q F G cap) = _
  rw [jointCountGenerator, star_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hp := (jointCountSector_star J P Q hP hQ p).isSelfAdjoint.star_eq
  rw [star_mul, star_mul, hp, star_add]
  simp only [ContinuousLinearMap.star_eq_adjoint, ← pullAdjoint, hF, hG, map_neg, ← neg_add,
    mul_neg, neg_mul, mul_assoc]

open private occupations occupationTotal countProjection countProjection_apply countProjection_nonneg
  mem_occupations occupationColumns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

variable {ι : Type} [Fintype ι]

/-- Exact count sector of the installed field aperture, including the entire
unrestricted field remainder in each of its columns. -/
def apertureCountSector (A : ScalarModel.Columns H (ι → ℕ)) (k : ℕ) : Op H :=
  ∑ n ∈ (occupations k).filter (fun m => occupationTotal m = k), countProjection A n

theorem apertureCountSector_apply (A : ScalarModel.Columns H (ι → ℕ)) (k : ℕ) (n : ι → ℕ)
    (v : A.rem.E) : apertureCountSector A k (A.V n v) = if k = ∑ i, n i then A.V n v else 0 := by
  have hm : n ∈ (occupations k).filter (fun m => occupationTotal m = k) ↔ k = ∑ i, n i := by
    rw [Finset.mem_filter, mem_occupations, and_iff_right_of_imp (fun h => h.le), eq_comm]
    rfl
  simp only [apertureCountSector, sum_apply, countProjection_apply, Finset.sum_ite_eq', hm]

theorem apertureCountSector_star (A : ScalarModel.Columns H (ι → ℕ)) (k : ℕ) :
    IsStarProjection (apertureCountSector A k) := by
  refine ⟨?_, IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun n _ => countProjection_nonneg A n)⟩
  apply onTotal (occupationColumns_total A)
  rintro ⟨n,v⟩
  simp only [mul_apply_eq_comp, apertureCountSector_apply, apply_ite, map_zero]
  split <;> simp_all

theorem apertureCountSector_disjoint (A : ScalarModel.Columns H (ι → ℕ)) :
    Pairwise fun i j => apertureCountSector A i * apertureCountSector A j = 0 := by
  intro i j hij
  apply onTotal (occupationColumns_total A)
  rintro ⟨n,v⟩
  simp only [mul_apply_eq_comp, apertureCountSector_apply, apply_ite, map_zero,
    zero_apply]
  split
  · have : i ≠ ∑ k, n k := fun h => hij (h.trans ‹j = ∑ k, n k›.symm)
    simp [this]
  · rfl

private theorem countSpectrum_empty (S : Spectrum K) : S.P ∅ = 0 := by
  ext v
  have h := S.mass v ∅ .empty
  simp only [MeasureTheory.Measure.real, MeasureTheory.measure_empty, ENNReal.toReal_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)

theorem wholeCountSector_star (S : Spectrum K) (n : ℕ) : IsStarProjection (S.P {(n : ℝ)}) := by
  refine ⟨?_, S.symm _ (measurableSet_singleton _)⟩
  change S.P {(n : ℝ)} * S.P {(n : ℝ)} = S.P {(n : ℝ)}
  rw [← S.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), Set.inter_self]

theorem wholeCountSector_disjoint (S : Spectrum K) :
    Pairwise fun i j : ℕ => S.P {(i : ℝ)} * S.P {(j : ℝ)} = 0 := by
  intro i j h
  have hc : (i : ℝ) ≠ j := by exact_mod_cast h
  rw [← S.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    (Set.disjoint_singleton.mpr hc).inter_eq, countSpectrum_empty]

/-- Specialize the joint estimate to an installed aperture and the stock's
whole-guide number spectrum. The guide generator premise is per whole
number sector, so directions orthogonal to the instantaneous axis count. -/
theorem apertureGuideCountGenerator_norm (J : Split H K M) (A : ScalarModel.Columns H (ι → ℕ))
    (S : Op (Register ι)) (N : Spectrum K) (G : ℕ → Op K) {g : ℝ} (hg : 0 ≤ g)
    (hG : ∀ n, ‖G n‖ ≤ n * g) (cap : ℕ) :
    ‖jointCountGenerator J (apertureCountSector A) (fun n => N.P {(n : ℝ)})
      (fun n => cappedOccupationLift A n S) G cap‖ ≤ cap * max ‖S‖ g :=
  jointCountGenerator_norm J _ _ (apertureCountSector_star A) (wholeCountSector_star N)
    (apertureCountSector_disjoint A) (wholeCountSector_disjoint N) _ _ (norm_nonneg _) hg
    (fun n => cappedOccupationLift_norm A n S) hG cap

end QG.Scalar.Records
