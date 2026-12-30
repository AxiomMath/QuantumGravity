import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChart
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPole
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg

/-! Pointwise bounds for the two soft marked contractions. -/

noncomputable section

open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

private theorem softMark_cross_floor (c : Constants) {P Q : Set (Shell 2)}
    (hard : Hard (permutedShellSet P) (permutedShellSet Q)) :
    ∃ m > (0 : ℝ), ∀ (q : Shell 2) (p : Space3),
      c.hbar • softMarkInput true q p ∈ permutedShellSet P →
      c.hbar • q ∈ permutedShellSet Q → m ≤ ‖p‖ := by
  have hDisjoint : Disjoint (permutedShellSet P) (permutedShellSet Q) := by
    refine Set.disjoint_left.mpr fun k hP hQ => ?_
    exact (hard_no_shared_leg le_rfl le_rfl hard hP hQ rfl 0 0) rfl
  obtain ⟨η,hη,hsep⟩ := Metric.exists_pos_forall_lt_edist hard.1 hard.2.1.isClosed hDisjoint
  refine ⟨(η : ℝ) / c.hbar, div_pos (by exact_mod_cast hη) c.quantum, ?_⟩
  intro q p hp hq
  let σ := Equiv.swap (0 : Fin 2) 1
  let q' := (c.hbar • q) ∘ σ
  have hq' : q' ∈ permutedShellSet Q := by
    obtain ⟨τ,hτ⟩ := hq
    have he : q' ∘ (τ.trans σ.symm) = (c.hbar • q) ∘ τ := by
      funext i
      simp only [q',Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact ⟨τ.trans σ.symm,he.symm ▸ hτ⟩
  have hdist : (η : ℝ) < dist (c.hbar • softMarkInput true q p) q' := by
    have h := hsep _ hp _ hq'
    rw [edist_nndist, ENNReal.coe_lt_coe] at h
    exact_mod_cast h
  have hq'₀ : q' 0 = c.hbar • q 1 := by simp [q',σ]
  have hq'₁ : q' 1 = c.hbar • q 0 := by simp [q',σ]
  have hdiff : c.hbar • softMarkInput true q p - q' = c.hbar • (![p,-p] : Shell 2) := by
    funext i
    fin_cases i
    · change c.hbar • (p + q 1) - q' 0 = c.hbar • p
      rw [hq'₀, ← smul_sub, add_sub_cancel_right]
    · change c.hbar • (q 0 - p) - q' 1 = c.hbar • (-p)
      rw [hq'₁, ← smul_sub]
      congr 1
      abel
  have hNorm : ‖(![p,-p] : Shell 2)‖ ≤ ‖p‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun i => ?_
    fin_cases i
    · exact le_rfl
    · exact (norm_neg p).le
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg c.quantum.le] at hdist
  exact ((div_lt_iff₀ c.quantum).2 (by
    rw [mul_comm]
    exact hdist.trans_le (mul_le_mul_of_nonneg_left hNorm c.quantum.le))).le

private theorem softMark_annulus_unscale (c : Constants) {δ R : ℝ} {k : Shell 2}
    (h : ∀ i, ‖(c.hbar • k) i‖ ∈ Icc (c.hbar * δ) (c.hbar * R)) :
    ∀ i, ‖k i‖ ∈ Icc δ R := by
  intro i
  simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.quantum.le, mem_Icc,
    mul_le_mul_iff_right₀ c.quantum] using h i

private theorem softMarkArrow_norm (X : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (j : ℕ) (a : ℝ) (z : Space3 × Space3) :
    ‖X.value c D j a z‖ =
      ‖X.vertex.value c (lateShear c).cut D j a X.x X.y X.d
        (if X.reverse then z.swap else z)‖ := by
  simp only [SoftMarkArrow.value]
  split <;> simp

private theorem softMarkArrow_port (X : SoftMarkArrow) {δ R m : ℝ} {leaf : Bool}
    {z : Space3 × Space3} (hm : 0 < m)
    (h₁ : ‖z.1‖ ∈ Icc (min δ m) (2*R)) (h₂ : ‖z.2‖ ∈ Icc (min δ m) (2*R))
    (h₃ : ‖z.1 + z.2‖ ∈ Icc (min δ m) (2*R))
    (hHard : leaf = true → δ ≤ ‖z.1‖ ∧ δ ≤ ‖z.2‖) :
    FastTreePort δ R m leaf X.x X.y (if X.reverse then z.swap else z) := by
  have makePort (u : Space3 × Space3)
      (h₁ : ‖u.1‖ ∈ Icc (min δ m) (2*R)) (h₂ : ‖u.2‖ ∈ Icc (min δ m) (2*R))
      (h₃ : ‖u.1 + u.2‖ ∈ Icc (min δ m) (2*R))
      (hHard : leaf = true → δ ≤ ‖u.1‖ ∧ δ ≤ ‖u.2‖) : FastTreePort δ R m leaf X.x X.y u :=
    ⟨hm, by simpa only [rareReturn_splitLeastLeg, le_min_iff] using ⟨h₁.1,h₂.1,h₃.1⟩,
      by simpa only [rareReturn_splitGreatestLeg, max_le_iff] using ⟨h₁.2,h₂.2,h₃.2⟩,
      fun h _ => (hHard h).1,fun h _ => (hHard h).2⟩
  by_cases h : X.reverse
  · rw [ite_eq_left h]
    exact makePort z.swap h₂ h₁ (by simpa only [Prod.fst_swap, Prod.snd_swap, add_comm z.2 z.1]
      using h₃) (fun h => (hHard h).symm)
  · rw [ite_eq_right h]
    exact makePort z h₁ h₂ h₃ hHard

private theorem softMark_leaf_cost (q : Shell 2) :
    fastTreeCost true ‖q 0 + q 1‖ ^ 2 ≤ 2 * softMarkPole 0 q := by
  let m := ‖q 0 + q 1‖
  have hs : ((Real.sqrt m)⁻¹)^2 = m⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (norm_nonneg _)]
  change (1 + (Real.sqrt m)⁻¹)^2 ≤ 2 * (1 + ‖q 0 + q 1 + 0‖⁻¹)
  rw [add_zero]
  change (1 + (Real.sqrt m)⁻¹)^2 ≤ 2 * (1 + m⁻¹)
  nlinarith only [hs, sq_nonneg (1 - (Real.sqrt m)⁻¹)]

/-- One bound for all choices of arrows and all finite colour prefixes. -/
theorem softMark_bound (c : Constants) (D : RareGapCut) {P Q : Set (Shell 2)}
    (hard : Hard P Q) :
    ∃ B ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ (cross : Bool) (X Y : SoftMarkArrow)
      (j : ℕ) (a : ℝ) (q : Shell 2) (p : Space3),
      q 0 + q 1 ≠ 0 →
      c.hbar • softMarkInput cross q p ∈ permutedShellSet P →
      c.hbar • q ∈ permutedShellSet Q →
      ‖p‖ ≤ R ∧ ‖softMarkProduct cross X Y c D j a q p‖ ≤ B * softMarkPole 0 q := by
  have hard' := hard_permutedShellSet hard
  obtain ⟨δ,hδ,R,hR,hP,hQ⟩ := fastCubic_annulus c hard'
  obtain ⟨m,hm,hCross⟩ := softMark_cross_floor c hard'
  obtain ⟨C,hC,hPort⟩ := FastTreeVertex.port c (lateShear c).cut D hδ hR
  let B := max (2 * C^2) ((C * fastTreeCost false m)^2)
  refine ⟨B,(by positivity : 0 ≤ 2 * C^2).trans (le_max_left _ _),
    2*R,mul_pos two_pos hR, ?_⟩
  intro cross X Y j a q p hsum hp hq
  have hIn := softMark_annulus_unscale c (hP _ hp)
  have hOut := softMark_annulus_unscale c (hQ _ hq)
  have hPole : 1 ≤ softMarkPole 0 q := by
    unfold softMarkPole
    exact le_add_of_nonneg_right (by positivity)
  have arrowPrice (U : SoftMarkArrow) {z : Space3 × Space3} {b : ℝ} {leaf : Bool}
      (hb : 0 < b) (h₁ : ‖z.1‖ ∈ Icc (min δ b) (2*R))
      (h₂ : ‖z.2‖ ∈ Icc (min δ b) (2*R))
      (h₃ : ‖z.1 + z.2‖ ∈ Icc (min δ b) (2*R))
      (hHard : leaf = true → δ ≤ ‖z.1‖ ∧ δ ≤ ‖z.2‖) :
      ‖U.value c D j a z‖ ≤ C * fastTreeCost leaf b := by
    rw [softMarkArrow_norm]
    exact hPort U.vertex j a (softMarkArrow_port U hb h₁ h₂ h₃ hHard) U.d
  have external {x : Space3} {b : ℝ} (hx : ‖x‖ ∈ Icc δ R) :
      ‖x‖ ∈ Icc (min δ b) (2*R) :=
    ⟨(min_le_left _ _).trans hx.1, hx.2.trans (by linarith)⟩
  cases cross with
  | false =>
    have h₁ : ‖p‖ ∈ Icc δ R := hIn 0
    have h₂ : ‖q 0 + q 1 - p‖ ∈ Icc δ R := hIn 1
    have hTotal : ‖q 0 + q 1‖ ∈ Icc (min δ ‖q 0 + q 1‖) (2*R) :=
      ⟨min_le_right _ _, (norm_add_le _ _).trans (by linarith [(hOut 0).2,(hOut 1).2])⟩
    have hpTotal : p + (q 0 + q 1 - p) = q 0 + q 1 := by abel
    have hm' : 0 < ‖q 0 + q 1‖ := norm_pos_iff.mpr hsum
    have hx : ‖X.value c D j a (softMarkPair false false q p)‖ ≤
        C * fastTreeCost true ‖q 0 + q 1‖ :=
      arrowPrice (z := (p,q 0 + q 1 - p)) X hm' (external h₁) (external h₂)
        (by simpa only [Prod.fst, Prod.snd, hpTotal] using hTotal)
        (fun _ => ⟨h₁.1,h₂.1⟩)
    have hy : ‖Y.value c D j a (softMarkPair false true q p)‖ ≤
        C * fastTreeCost true ‖q 0 + q 1‖ :=
      arrowPrice (z := (q 0,q 1)) Y hm' (external (hOut 0)) (external (hOut 1)) hTotal
        (fun _ => ⟨(hOut 0).1,(hOut 1).1⟩)
    refine ⟨(external (b := ‖q 0 + q 1‖) h₁).2, ?_⟩
    rw [softMarkProduct, norm_mul]
    calc
      _ ≤ (C * fastTreeCost true ‖q 0 + q 1‖)^2 := by
        rw [pow_two]
        exact mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hC (fastTreeCost_nonneg _ hm'))
      _ ≤ (2 * C^2) * softMarkPole 0 q := by
        rw [mul_pow, mul_comm 2, mul_assoc]
        exact mul_le_mul_of_nonneg_left (softMark_leaf_cost q) (sq_nonneg C)
      _ ≤ B * softMarkPole 0 q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hPole)
  | true =>
    have h₁ : ‖p + q 1‖ ∈ Icc δ R := hIn 0
    have h₂ : ‖q 0 - p‖ ∈ Icc δ R := hIn 1
    have hpBound : ‖p‖ ≤ 2*R := by
      have hdiff : p = (p + q 1) - q 1 := (add_sub_cancel_right p (q 1)).symm
      nth_rw 1 [hdiff]
      exact (norm_sub_le _ _).trans (by linarith [h₁.2,(hOut 1).2])
    have hpBand : ‖p‖ ∈ Icc (min δ m) (2*R) :=
      ⟨(min_le_right _ _).trans (hCross q p hp hq),hpBound⟩
    have hpParent : p + (q 0 - p) = q 0 := by abel
    have hx : ‖X.value c D j a (softMarkPair true false q p)‖ ≤ C * fastTreeCost false m :=
      arrowPrice (z := (p,q 1)) X hm hpBand (external (hOut 1)) (external h₁)
        (fun h => Bool.noConfusion h)
    have hy : ‖Y.value c D j a (softMarkPair true true q p)‖ ≤ C * fastTreeCost false m :=
      arrowPrice (z := (p,q 0 - p)) Y hm hpBand (external h₂)
        (by simpa only [Prod.fst, Prod.snd, hpParent] using (external (b := m) (hOut 0)))
        (fun h => Bool.noConfusion h)
    refine ⟨hpBound, ?_⟩
    rw [softMarkProduct, norm_mul]
    calc
      _ ≤ (C * fastTreeCost false m)^2 := by
        rw [pow_two]
        exact mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hC (fastTreeCost_nonneg _ hm))
      _ ≤ B := le_max_right _ _
      _ ≤ B * softMarkPole 0 q :=
        le_mul_of_one_le_right ((sq_nonneg _).trans (le_max_right _ _)) hPole

end QG.Scalar.Scattering
