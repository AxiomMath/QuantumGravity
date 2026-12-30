import QG.Boson.Primitive

/-! On sufficiently soft labels, removing finitely many outer shells
leaves the contracted cubic exactly unchanged. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Boson.WhiteSymbol

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 768

/-- Increase the first shell while keeping the partition and all
infrared leg masks fixed. -/
def cutTail (cut : ShearCut) (N : ℕ) : ShearCut := { cut with first := cut.first + N }

private def term (cut : ShearCut) (k : Shell 3) (j : ℕ) : ℝ :=
  let r := (2 : ℝ) ^ (j + cut.first)
  cut.rho (r * Real.sqrt (∑ i, ‖k i‖ ^ 2)) *
    ∏ i, cut.mu (r * Real.sqrt (Real.log (2 + r)) * ‖k i‖)

/-- The exact leg mask kills the outer terms on a small enough ball in
any single momentum coordinate. -/
theorem cutTail_weight_eq (cut : ShearCut) (N : ℕ) :
    ∃ ε > (0 : ℝ), ∀ (k : Shell 3) (i : Fin 3), ‖k i‖ ≤ ε →
      (cutTail cut N).weight k = cut.weight k := by
  let M := (2 : ℝ) ^ (N + cut.first)
  let H := M * Real.sqrt (Real.log (2 + M))
  have hM : 0 < M := by positivity
  have hH : 0 < H := mul_pos hM (Real.sqrt_pos.2 (Real.log_pos (by linarith)))
  refine ⟨H⁻¹, inv_pos.mpr hH, fun k i hk => ?_⟩
  have hz (j : ℕ) (hj : j < N) : term cut k j = 0 := by
    let R := (2 : ℝ) ^ (j + cut.first)
    have hR : 0 < R := by positivity
    have hRM : R ≤ M := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlog : Real.log (2 + R) ≤ Real.log (2 + M) :=
      Real.log_le_log (by positivity) (by linarith)
    have he : R * Real.sqrt (Real.log (2 + R)) ≤ H :=
      mul_le_mul hRM (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) hM.le
    have hs : R * Real.sqrt (Real.log (2 + R)) * ‖k i‖ ≤ 1 := calc
      _ ≤ H * ‖k i‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ ≤ H * H⁻¹ := mul_le_mul_of_nonneg_left hk hH.le
      _ = 1 := mul_inv_cancel₀ hH.ne'
    change cut.rho _ * (∏ l, cut.mu (R * Real.sqrt (Real.log (2 + R)) * ‖k l‖)) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (cut.step.2.1 _ hs), mul_zero]
  have hEq (j : ℕ) : term (cutTail cut N) k j = term cut k (j + N) := by
    simp only [term, cutTail, Nat.add_assoc, Nat.add_comm N cut.first]
  have hS : Summable (term cut k) := by
    by_cases hzero : (∑ i : Fin 3, ‖k i‖ ^ 2) = 0
    · have hρ : cut.rho 0 = 0 := by
        by_contra h
        have ht := cut.support (subset_tsupport cut.rho (Function.mem_support.mpr h))
        have he : (1 / 2 : ℝ) < 0 := ht.1
        norm_num at he
      have he : term cut k = 0 := by
        funext j
        simp [term, hzero, hρ]
      rw [he]
      exact summable_zero
    have hpos := Real.sqrt_pos.2 ((Finset.sum_nonneg (fun i _ => sq_nonneg ‖k i‖)).lt_of_ne' hzero)
    let r := Real.sqrt (∑ i : Fin 3, ‖k i‖ ^ 2)
    have hd : Summable (fun j : ℕ => cut.rho ((2 : ℝ) ^ (j + cut.first) * r)) := by
      let f : ℕ → ℤ := fun j => ((j + cut.first : ℕ) : ℤ)
      have hf : Function.Injective f := fun _ _ h => Nat.add_right_cancel (Int.ofNat.inj h)
      have he : ((fun j : ℤ => cut.rho ((2 : ℝ) ^ j * r)) ∘ f) =
          (fun j : ℕ => cut.rho ((2 : ℝ) ^ (j + cut.first) * r)) := by
        funext j
        simp only [Function.comp_apply, f, zpow_natCast]
      rw [← he]
      exact (cut.partition r hpos).summable.comp_injective hf
    have hmu (v : ℝ) : 0 ≤ cut.mu v ∧ cut.mu v ≤ 1 := by
      have hl := cut.step.2.1 (min v 1) (min_le_right _ _)
      have hu := cut.step.2.2 (max v 2) (le_max_right _ _)
      exact ⟨hl ▸ cut.step.1 (min_le_left v 1), hu ▸ cut.step.1 (le_max_left v 2)⟩
    apply hd.of_nonneg_of_le
    · intro j
      exact mul_nonneg (cut.positive _) (Finset.prod_nonneg fun l _ => (hmu _).1)
    · intro j
      exact mul_le_of_le_one_right (cut.positive _) (Finset.prod_le_one₀ (fun l _ => (hmu _).1)
        (fun l _ => (hmu _).2))
  change (∑' j, term (cutTail cut N) k j) = ∑' j, term cut k j
  simp_rw [hEq]
  have hsum : (∑ j ∈ Finset.range N, term cut k j) = 0 :=
    Finset.sum_eq_zero fun j hj => hz j (Finset.mem_range.mp hj)
  simpa only [hsum, zero_add] using hS.sum_add_tsum_nat_add N


private theorem cubicKernel_congr_legs (c : Constants) {f g : Amp} (k : Shell 3)
    (h : ∀ i, f (k i) = g (k i)) : cubicKernel c f k = cubicKernel c g k := by
  have hw (i : Fin 3) : waveTensor f (k i) = waveTensor g (k i) := by
    funext x
    simp only [waveTensor, h]
  simp only [cubicKernel, h, hw]

private theorem cut_difference_add_soft {c : Constants} (E F : Shear c) {ε : ℝ}
    (hcut : ∀ (k : Shell 3) (i : Fin 3), ‖k i‖ ≤ ε → F.cut.weight k = E.cut.weight k)
    (v : realFrameSpace) {f : Amp} (hf : Amplitude f)
    (hsoft : ∀ᵐ k ∂volume, ε < ‖k‖ → f k = 0) :
    primitive c E.cut (white c.hbar (frameRep v + f)) -
      primitive c F.cut (white c.hbar (frameRep v + f)) =
    primitive c E.cut (white c.hbar (frameRep v)) -
      primitive c F.cut (white c.hbar (frameRep v)) := by
  let u₁ := white c.hbar (frameRep v + f)
  let u₀ := white c.hbar (frameRep v)
  have h₁ := amplitude_add (frameRep_real v).1 hf
  have h₀ := (frameRep_real v).1
  unfold primitive
  rw [← Complex.sub_re, ← Complex.sub_re,
    ← integral_sub (E.integrable _ h₁) (F.integrable _ h₁),
    ← integral_sub (E.integrable _ h₀) (F.integrable _ h₀)]
  apply congrArg Complex.re
  apply integral_congr_ae
  have hs (i : Fin 3) : ∀ᵐ p ∂(volume : Measure (Space3 × Space3)),
      ε < ‖planeTriple p i‖ → f (planeTriple p i) = 0 := (plane_leg_quasiMeasurePreserving i).ae hsoft
  filter_upwards [ae_all_iff.mpr hs] with p hp
  change ((E.cut.weight (planeTriple p) : ℂ) * cubicKernel c u₁ (planeTriple p) -
      (F.cut.weight (planeTriple p) : ℂ) * cubicKernel c u₁ (planeTriple p)) =
    ((E.cut.weight (planeTriple p) : ℂ) * cubicKernel c u₀ (planeTriple p) -
      (F.cut.weight (planeTriple p) : ℂ) * cubicKernel c u₀ (planeTriple p))
  by_cases h : ∃ i : Fin 3, ‖planeTriple p i‖ ≤ ε
  · obtain ⟨i, hi⟩ := h
    rw [hcut _ i hi, sub_self, sub_self]
  · push Not at h
    have he (i : Fin 3) : u₁ (planeTriple p i) = u₀ (planeTriple p i) := by
      funext j
      simp only [u₁, u₀, white, Pi.add_apply, hp i (h i), Pi.zero_apply, add_zero]
    rw [cubicKernel_congr_legs c (planeTriple p) he]

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem trilinear_eq_of_diag_translated (A B : RealTrilinear E)
    (hA : ∀ u v w, A u v w = A u w v) (hB : ∀ u v w, B u v w = B u w v)
    (expandA : ∀ q d, A (q+d) (q+d) (q+d) =
      A q q q + 3 * A d q q + 3 * A d d q + A d d d)
    (expandB : ∀ q d, B (q+d) (q+d) (q+d) =
      B q q q + 3 * B d q q + 3 * B d d q + B d d d)
    (u : E)
    (hplus : ∀ q, A (q+u) (q+u) (q+u) - B (q+u) (q+u) (q+u) = A q q q - B q q q)
    (hminus : ∀ q, A (q-u) (q-u) (q-u) - B (q-u) (q-u) (q-u) = A q q q - B q q q)
    (v w : E) : A u v w = B u v w := by
  have hself : A u u u = B u u u := by
    have h := hplus 0
    simpa only [zero_add, map_zero, sub_self, sub_eq_zero] using h
  have hquad (q : E) : A u q q = B u q q := by
    have hp := hplus q
    have hm := hminus q
    rw [expandA, expandB] at hp
    rw [sub_eq_add_neg q u, expandA, expandB] at hm
    simp only [map_neg, neg_apply, neg_neg] at hm
    linarith only [hp, hm, hself]
  have h := hquad (v + w)
  simp only [map_add, add_apply] at h
  rw [hA u w v, hB u w v] at h
  linarith only [h, hquad v, hquad w]

end Algebra

/-- Any two shears from these cuts have identical trilinear contractions
on a sufficiently soft real first leg. -/
theorem cutTail_trilinear_eq {c : Constants} (E F : Shear c) (N : ℕ)
    (hF : F.cut = cutTail E.cut N) :
    ∃ ε > (0 : ℝ), ∀ u v w : realFrameSpace,
      (∀ᵐ k ∂volume, ε < ‖k‖ → frameRep u k = 0) → E.A u v w = F.A u v w := by
  obtain ⟨ε, hε, hcut⟩ := cutTail_weight_eq E.cut N
  refine ⟨ε, hε, fun u v w hu => ?_⟩
  have hw₀ : ∀ (k : Shell 3) (i : Fin 3), ‖k i‖ ≤ ε → F.cut.weight k = E.cut.weight k := by
    rw [hF]
    exact hcut
  have hdiag (v : realFrameSpace) :
      E.A (v + u) (v + u) (v + u) - F.A (v + u) (v + u) (v + u) =
        E.A v v v - F.A v v v := by
    rw [← E.diagonal, ← F.diagonal, ← E.diagonal, ← F.diagonal]
    have ee : frameRep (v + u : realFrameSpace) =ᵐ[volume] frameRep v + frameRep u :=
      frameRep_add v u
    have e := white_congr c.hbar ee
    rw [primitive_congr c E.cut e, primitive_congr c F.cut e]
    exact cut_difference_add_soft E F hw₀ v (frameRep_real u).1 hu
  have hneg (v : realFrameSpace) :
      E.A (v - u) (v - u) (v - u) - F.A (v - u) (v - u) (v - u) =
        E.A v v v - F.A v v v := by
    rw [← E.diagonal, ← F.diagonal, ← E.diagonal, ← F.diagonal]
    have e := white_congr c.hbar (frameRep_sub v u)
    rw [primitive_congr c E.cut e, primitive_congr c F.cut e,
      sub_eq_add_neg (frameRep v) (frameRep u)]
    exact cut_difference_add_soft E F hw₀ v (amplitude_neg (frameRep_real u).1)
      (hu.mono fun k hk h => by simp only [Pi.neg_apply, hk h, neg_zero])
  exact trilinear_eq_of_diag_translated E.A F.A E.swap₂ F.swap₂ E.expand F.expand u hdiag hneg v w

end QG.Scalar.Geometry
