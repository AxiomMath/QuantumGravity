import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedGibbs
import QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeOperator

/-! Spectral trace identities on the original, potentially infinite, corner. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open RelativeVariational
open private row_head_tail complete_log_series from QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeCanonical
open private correction_cancel from QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeSeries
open private spectralIntegrand operatorTest_le_spectralIntegrand integral_spectralIntegrand
  from QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeOperator

variable {H : Hilbert}

private theorem asFrameProbability (r : State H) (F : FullFrame r) (j : F.index) :
    oneDateOccupationProbability r F.basis j = F.weight j := by
  have h := Complex.hasSum_re (F.read_spectral (outer (F.basis j) (F.basis j)))
  have hRow (i : F.index) :
      ((F.weight i : ℂ) * ⟪F.basis i, outer (F.basis j) (F.basis j) (F.basis i)⟫_ℂ).re =
        if i = j then F.weight j else 0 := by
    by_cases hi : i = j
    · subst i
      rw [outer, diagonalSquares, inner_self_eq_norm_sq_to_K, F.basis.orthonormal.1]
      norm_num
    · have hOrth := F.basis.orthonormal.2 (Ne.symm hi)
      simp only [outer, diagonalSquares, hOrth, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Complex.ofReal_zero, mul_zero, Complex.zero_re, ite_eq_right hi]
  simp_rw [hRow] at h
  exact h.tsum_eq.symm.trans (tsum_ite_eq j (fun _ => F.weight j))

/-- Every diagonalization of a normal corner state gives its full entropy
sum, with equality also when that sum is infinite. -/
theorem frameVonNeumann_eq_diagonal {ρ r : State H} (hr : Diagonalizes ρ r) :
    vonNeumann ρ = ∑' i, ENNReal.ofReal (entropyWeight (wt r i)) := by
  obtain ⟨F⟩ := fullFrame_exists r hr.2
  apply le_antisymm
  · have h := oneDateOccupation_vonNeumann_le ρ F.basis
    have hprob (j : F.index) : oneDateOccupationProbability ρ F.basis j = F.weight j := by
      unfold oneDateOccupationProbability
      rw [hr.1]
      exact asFrameProbability r F j
    simp_rw [hprob] at h
    refine h.trans_eq ?_
    rw [tsum_ennreal_embedding F.active _ (fun j hj => by simp [F.weight_zero j hj, entropyWeight])]
    simp only [F.weight_active]
    let e : Active r ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    exact (tsum_ennreal_embedding e (fun i => ENNReal.ofReal (entropyWeight (wt r i))) (fun i hi => by
      have hv : r.vec i = 0 := by by_contra hn; exact hi ⟨⟨i, hn⟩, rfl⟩
      simp [wt, hv, entropyWeight])).symm
  · exact le_iSup_of_le ⟨r, hr⟩ le_rfl

private theorem columnMass_againstUnit (ρ s : State H) (j : Active s) :
    HasSum (fun i => crossWeight ρ s i j)
      (ρ.read (outer (unitColumn s j) (unitColumn s j))).re := by
  have h := Complex.hasSum_re (readSum ρ (outer (unitColumn s j) (unitColumn s j)))
  simpa only [outer, diagonalSquares, Complex.ofReal_re, crossWeight_right_active] using h

private theorem crossWeight_nonneg (ρ s : State H) (i j : ℕ) :
    0 ≤ crossWeight ρ s i j :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem wt_le_one (ρ : State H) (i : ℕ) : wt ρ i ≤ 1 :=
  (ρ.trace_one.summable.le_tsum i (fun j _ => sq_nonneg ‖ρ.vec j‖)).trans_eq ρ.trace_one.tsum_eq

/-- At each comparison diagonalizer the unconditioned log cost depends on
the tested state only through its readings. -/
theorem frameCrossLog_eq_of_sameState {ρ r : State H} (h : SameState ρ r) (s : State H) :
    (∑' i, ∑' j, ENNReal.ofReal (-crossWeight ρ s i j * Real.log (wt s j))) =
    ∑' i, ∑' j, ENNReal.ofReal (-crossWeight r s i j * Real.log (wt s j)) := by
  rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun i j =>
    ENNReal.ofReal (-crossWeight r s i j * Real.log (wt s j)))]
  apply tsum_congr
  intro j
  by_cases hj : s.vec j = 0
  · simp [crossWeight, hj]
  · let k : Active s := ⟨j, hj⟩
    have hlog := neg_nonneg.mpr (Real.log_nonpos (sq_nonneg ‖s.vec j‖) (wt_le_one s j))
    have row (σ : State H) :
        HasSum (fun i => -crossWeight σ s i j * Real.log (wt s j))
          ((σ.read (outer (unitColumn s k) (unitColumn s k))).re * (-Real.log (wt s j))) := by
      simpa only [neg_mul, mul_neg] using
        (columnMass_againstUnit σ s k).mul_right (-Real.log (wt s j))
    have hnn (σ : State H) (i : ℕ) :
        0 ≤ -crossWeight σ s i j * Real.log (wt s j) := by
      rw [neg_mul, ← mul_neg]
      exact mul_nonneg (crossWeight_nonneg σ s i j) hlog
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn ρ) (row ρ).summable,
      ← ENNReal.ofReal_tsum_of_nonneg (hnn r) (row r).summable,
      (row ρ).tsum_eq, (row r).tsum_eq, h]

private theorem contained_iff_zeroReads (r s : State H) (G : FullFrame s) :
    contained r s ↔ ∀ j ∉ Set.range G.active, oneDateOccupationProbability r G.basis j = 0 := by
  have hRead (j : G.index) :
      HasSum (fun i => ‖⟪G.basis j, r.vec i⟫_ℂ‖ ^ 2) (oneDateOccupationProbability r G.basis j) := by
    have h := Complex.hasSum_re (readSum r (outer (G.basis j) (G.basis j)))
    simpa only [oneDateOccupationProbability, outer, diagonalSquares, Complex.ofReal_re] using h
  constructor
  · intro h j hj
    refine (hRead j).unique ?_
    apply hasSum_zero.congr_fun
    intro i
    obtain ⟨hs, hm⟩ := row_head_tail (r := r) G i
    rw [h i, add_eq_left] at hm
    have hp := hs.le_tsum j (fun _ _ => by split <;> positivity)
    rw [hm, ite_eq_right hj] at hp
    exact le_antisymm hp (sq_nonneg _)
  · intro h i
    obtain ⟨_, hm⟩ := row_head_tail (r := r) G i
    have hzero (j : G.index) :
        (if j ∈ Set.range G.active then 0 else ‖⟪G.basis j, r.vec i⟫_ℂ‖ ^ 2) = 0 := by
      split
      · rfl
      · rename_i hj
        have hp := (hRead j).summable.le_tsum i (fun _ _ => sq_nonneg _)
        rw [(hRead j).tsum_eq, h j hj] at hp
        exact le_antisymm hp (sq_nonneg _)
    simpa only [hzero, tsum_zero, add_zero] using hm

private theorem contained_congr_left {ρ r : State H} (h : SameState ρ r)
    {s : State H} (G : FullFrame s) :
    contained ρ s ↔ contained r s := by
  rw [contained_iff_zeroReads ρ s G, contained_iff_zeroReads r s G]
  have hRead (T : Op H) : ρ.read T = r.read T := h T
  simp only [oneDateOccupationProbability, hRead]

private theorem crossLog_diag_plus_entropy {r s : State H} (F : FullFrame r) (G : FullFrame s)
    (h : contained r s) :
    diagonalRelative r s + (∑' i, ENNReal.ofReal (entropyWeight (wt r i))) =
      ∑' i, ∑' j, ENNReal.ofReal (-crossWeight r s i j * Real.log (wt s j)) := by
  let a (k : ℕ × ℕ) := crossWeight r s k.1 k.2 * (-Real.log (wt r k.1))
  let b (k : ℕ × ℕ) := crossWeight r s k.1 k.2 * (-Real.log (wt s k.2))
  let d (k : ℕ × ℕ) := crossWeight r s k.1 k.2 * (Real.log (wt r k.1) - Real.log (wt s k.2))
  let P := ∑' k, ENNReal.ofReal (d k)
  let N := ∑' k, ENNReal.ofReal (-d k)
  have ha (k : ℕ × ℕ) : 0 ≤ a k :=
    mul_nonneg (crossWeight_nonneg r s k.1 k.2)
      (neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) (wt_le_one r k.1)))
  have hb (k : ℕ × ℕ) : 0 ≤ b k :=
    mul_nonneg (crossWeight_nonneg r s k.1 k.2)
      (neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) (wt_le_one s k.2)))
  have hd (k : ℕ × ℕ) : d k = b k - a k := by dsimp [a, b, d]; ring
  have hBalance (k : ℕ × ℕ) :
      ENNReal.ofReal (d k) + ENNReal.ofReal (a k) =
        ENNReal.ofReal (-d k) + ENNReal.ofReal (b k) := by
    rcases le_total 0 (d k) with hpos | hneg
    · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hpos), zero_add, ← ENNReal.ofReal_add hpos (ha k)]
      rw [hd, sub_add_cancel]
    · rw [ENNReal.ofReal_eq_zero.mpr hneg, zero_add,
        ← ENNReal.ofReal_add (neg_nonneg.mpr hneg) (hb k)]
      rw [hd, neg_sub, sub_add_cancel]
  have hs := (contained_iff_frame_support F G).mp h
  have hcorrect := tsum_congr (L := SummationFilter.unconditional (F.index × G.index))
    fun k => correction_cancel (F.weight_nonneg k.1) (G.weight_nonneg k.2)
      (overlap_nonneg F G k.1 k.2) (hs k.1 k.2)
  simp only [ENNReal.tsum_add, overlap_weight_sum_left, overlap_weight_sum_right] at hcorrect
  have hPN : diagonalRelative r s + N = P := by
    have hPositive := complete_log_series F G hs ENNReal.ofReal ENNReal.ofReal_zero
    have hNegative := complete_log_series F G hs (fun x => ENNReal.ofReal (-x)) (by simp)
    rw [hPositive, hNegative] at hcorrect
    rw [diagonalRelative_complete F G]
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hcorrect
  have hN : N ≠ ⊤ := by
    have hlimit := ENNReal.tsum_le_tsum fun k : F.index × G.index =>
      negative_log_le_mass (F.weight_nonneg k.1) (G.weight_nonneg k.2)
        (overlap_nonneg F G k.1 k.2) (hs k.1 k.2)
    rw [complete_log_series F G hs (fun x => ENNReal.ofReal (-x)) (by simp),
      overlap_weight_sum_right] at hlimit
    exact (hlimit.trans_lt ENNReal.one_lt_top).ne
  have hSum := tsum_congr (L := SummationFilter.unconditional (ℕ × ℕ)) hBalance
  simp only [ENNReal.tsum_add] at hSum
  change P + (∑' k, ENNReal.ofReal (a k)) = N + (∑' k, ENNReal.ofReal (b k)) at hSum
  rw [← hPN, add_right_comm, add_comm _ N, ENNReal.add_right_inj hN] at hSum
  have hA : (∑' k, ENNReal.ofReal (a k)) = ∑' i, ENNReal.ofReal (entropyWeight (wt r i)) := by
    rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro i
    have hrow : Summable (crossWeight r s i) := by
      let e : Active s ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
      have hzero (j : ℕ) (hj : j ∉ Set.range e) : crossWeight r s i j = 0 := by
        have hz : s.vec j = 0 := by by_contra hj'; exact hj ⟨⟨j, hj'⟩, rfl⟩
        simp [crossWeight, hz]
      have hb := (basisSquares G.basis (r.vec i)).summable.comp_injective G.active.injective
      have hs : Summable (fun j : Active s => crossWeight r s i (e j)) :=
        hb.congr fun j => by
          simp only [Function.comp_apply, G.active_apply]
          exact (crossWeight_right_active r s i j).symm
      exact ((e.injective.hasSum_iff hzero).mp hs.hasSum).summable
    have hmul := hrow.mul_right (-Real.log (wt r i))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => ha (i, j)) hmul]
    change ENNReal.ofReal (∑' j, crossWeight r s i j * (-Real.log (wt r i))) = _
    rw [hrow.tsum_mul_right, h i]
    congr 1
    simp [entropyWeight, neg_mul, mul_neg]
  exact (congrArg (diagonalRelative r s + ·) hA.symm).trans <| hSum.trans (by
    rw [ENNReal.tsum_prod']
    simp only [b, mul_neg, neg_mul])

/-- The canonical variational assumption of bounded tests identifies
relative information on any diagonalizing pair, including infinite values. -/
theorem frameRelative_eq_diagonal {ρ σ r s : State H}
    (hr : Diagonalizes ρ r) (hs : Diagonalizes σ s) :
    relative ρ σ = diagonalRelative r s := by
  let F := canonicalFrame (⟨r, hr⟩ : {a // Diagonalizes ρ a})
  let G := canonicalFrame (⟨s, hs⟩ : {b // Diagonalizes σ b})
  apply le_antisymm
  · apply relative_le_of_optimal_tests
    intro a b A B I J n
    let Z := optimalTest A B I J n
    have hread (T : Op H) (x : ℝ) : operatorTest ρ σ T x = operatorTest r s T x := by
      unfold operatorTest
      rw [hr.1 T, hs.1 T, hr.1 (T * T.adjoint), hs.1 (T.adjoint * T)]
    change (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest ρ σ (Z x) x)) ≤ _
    simp only [hread]
    calc
      _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ∑' k, spectralIntegrand F G k x :=
        lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx =>
          operatorTest_le_spectralIntegrand F G (Z x) hx)
      _ = diagonalRelative r s := integral_spectralIntegrand F G
  · exact le_iSup_of_le (⟨r, hr⟩ : {a // Diagonalizes ρ a})
      (le_iSup (fun b : {b // Diagonalizes σ b} => diagonalRelative r b.val) ⟨s, hs⟩)

private theorem relative_add_entropy_eq_crossAt (ρ : State H) {σ s : State H}
    (hs : Diagonalizes σ s) :
    relative ρ σ + vonNeumann ρ =
      if contained ρ s then
        ∑' i, ∑' j, ENNReal.ofReal (-crossWeight ρ s i j * Real.log (wt s j)) else ⊤ := by
  obtain ⟨r, hr⟩ := oneDateState_diagonalizes ρ
  let F := canonicalFrame (⟨r, hr⟩ : {a // Diagonalizes ρ a})
  let G := canonicalFrame (⟨s, hs⟩ : {b // Diagonalizes σ b})
  rw [frameRelative_eq_diagonal hr hs, frameVonNeumann_eq_diagonal hr]
  by_cases h : contained ρ s
  · rw [ite_eq_left h, crossLog_diag_plus_entropy F G ((contained_congr_left hr.1 G).mp h),
      ← frameCrossLog_eq_of_sameState hr.1 s]
  · have hn : ¬contained r s := fun hc => h ((contained_congr_left hr.1 G).mpr hc)
    simp only [diagonalRelative, ite_eq_right hn, ite_eq_right h]
    exact top_unique le_self_add

/-- A single diagonalization of the reference gives the cross entropy
of the given state with its original support convention. -/
theorem frameCrossEntropy_eq_diagonal (ρ : State H) {σ s : State H}
    (hs : Diagonalizes σ s) :
    crossEntropy ρ σ = if contained ρ s then
      ∑' i, ∑' j, ENNReal.ofReal (-crossWeight ρ s i j * Real.log (wt s j)) else ⊤ := by
  have : Nonempty {t // Diagonalizes σ t} := ⟨⟨s, hs⟩⟩
  unfold crossEntropy
  simp_rw [← relative_add_entropy_eq_crossAt ρ (Subtype.property _)]
  rw [iSup_const, relative_add_entropy_eq_crossAt ρ hs]

/-- The full relative information and von Neumann entropy sum to the
cross cost, with the given states and the canonical support convention. -/
theorem frameRelative_add_entropy_eq_cross (ρ σ : State H) :
    relative ρ σ + vonNeumann ρ = crossEntropy ρ σ := by
  obtain ⟨s, hs⟩ := oneDateState_diagonalizes σ
  exact (relative_add_entropy_eq_crossAt ρ hs).trans (frameCrossEntropy_eq_diagonal ρ hs).symm

/-- Finite cross cost gives subtraction in real entropy units on the
original carrier. -/
theorem frameRelative_toReal_eq_cross_sub_entropy (ρ σ : State H)
    (hFin : crossEntropy ρ σ < ⊤) :
    (relative ρ σ).toReal = (crossEntropy ρ σ).toReal - entropy ρ := by
  rw [← frameRelative_add_entropy_eq_cross ρ σ] at hFin ⊢
  rw [entropy, ENNReal.toReal_add (ENNReal.add_lt_top.mp hFin).1.ne
      (ENNReal.add_lt_top.mp hFin).2.ne, add_sub_cancel_right]

private theorem crossLogColumn_eq (ρ s : State H) (j : Active s) :
    (∑' i, ENNReal.ofReal (-crossWeight ρ s i j * Real.log (wt s j))) =
      ENNReal.ofReal ((ρ.read (outer (unitColumn s j) (unitColumn s j))).re *
        (-Real.log (wt s j))) := by
  have hlog := neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) (wt_le_one s j))
  have h := (columnMass_againstUnit ρ s j).mul_right (-Real.log (wt s j))
  simp_rw [mul_neg, ← neg_mul] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by
    rw [neg_mul, ← mul_neg]
    exact mul_nonneg (crossWeight_nonneg ρ s i j) hlog) h.summable]
  simpa only [mul_neg, ← neg_mul] using congrArg ENNReal.ofReal h.tsum_eq

private theorem frameCrossLog_finiteMix {ι : Type*} [Fintype ι]
    (ρ s : State H) (entry : ι → State H) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hRead : ∀ T, ρ.read T = ∑ i, (p i : ℂ) * (entry i).read T) :
    (∑' i, ∑' j, ENNReal.ofReal (-crossWeight ρ s i j * Real.log (wt s j))) =
      ∑ k, ENNReal.ofReal (p k) *
        ∑' i, ∑' j, ENNReal.ofReal (-crossWeight (entry k) s i j * Real.log (wt s j)) := by
  let f (τ : State H) (i j : ℕ) := ENNReal.ofReal (-crossWeight τ s i j * Real.log (wt s j))
  change (∑' i, ∑' j, f ρ i j) = ∑ k, ENNReal.ofReal (p k) * ∑' i, ∑' j, f (entry k) i j
  simp_rw [ENNReal.tsum_comm (f := f _)]
  calc
    _ = ∑' j, ∑ k, ENNReal.ofReal (p k) * ∑' i, f (entry k) i j := by
      apply tsum_congr
      intro j
      by_cases hj : s.vec j = 0
      · simp [f, crossWeight, hj]
      · let j₀ : Active s := ⟨j, hj⟩
        let T := outer (unitColumn s j₀) (unitColumn s j₀)
        have hb (τ : State H) : (∑' i, f τ i j) =
            ENNReal.ofReal ((τ.read T).re * (-Real.log (wt s j))) := crossLogColumn_eq τ s j₀
        have hpos (τ : State H) : 0 ≤ (τ.read T).re :=
          (columnMass_againstUnit τ s j₀).nonneg (fun i => crossWeight_nonneg τ s i j)
        have hlog : 0 ≤ -Real.log (wt s j) :=
          neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) (wt_le_one s j))
        simp_rw [hb, hRead T, Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_mul, mul_assoc]
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hp k) (mul_nonneg (hpos _) hlog))]
        exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hp k)
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left

/-- A weighted mixture's cross cost is the exact weighted sum of the
entry costs when all the positive-weight entries lie in the reference
support. The result retains the infinite values. -/
theorem frameCrossEntropy_finiteMix {ι : Type*} [Fintype ι]
    (ρ σ : State H) (entry : ι → State H) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hRead : ∀ T, ρ.read T = ∑ i, (p i : ℂ) * (entry i).read T)
    {s : State H} (hs : Diagonalizes σ s)
    (hEntries : ∀ i, 0 < p i → contained (entry i) s) :
    crossEntropy ρ σ = ∑ i, ENNReal.ofReal (p i) * crossEntropy (entry i) σ := by
  let G := canonicalFrame (⟨s, hs⟩ : {b // Diagonalizes σ b})
  have hm : contained ρ s := by
    apply (contained_iff_zeroReads ρ s G).mpr
    intro j hj
    unfold oneDateOccupationProbability
    rw [hRead, Complex.re_sum]
    apply Finset.sum_eq_zero
    intro i _
    rcases (hp i).eq_or_lt with hz | hpos
    · rw [← hz, Complex.ofReal_zero, zero_mul, Complex.zero_re]
    · have he := (contained_iff_zeroReads (entry i) s G).mp (hEntries i hpos) j hj
      unfold oneDateOccupationProbability at he
      rw [Complex.re_ofReal_mul, he, mul_zero]
  rw [frameCrossEntropy_eq_diagonal ρ hs, ite_eq_left hm, frameCrossLog_finiteMix ρ s entry p hp hRead]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with hz | hpos
  · rw [← hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · rw [frameCrossEntropy_eq_diagonal (entry i) hs, ite_eq_left (hEntries i hpos)]

end QG.Scalar.Laboratory
