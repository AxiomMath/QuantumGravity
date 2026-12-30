import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeights
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Removal of weight cutoffs and strong convergence after losing weight. -/

noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}
local notation "Fibre" => FixedTotalOccupationSum P hP

open private lp_two_norm_sq occupationDiagonal occupationDiagonal_apply
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeights

theorem norm_fixedTotalWeightDecode_apply_le (α : ℝ) (hα : 0 ≤ α) (u : Fibre) :
    ‖fixedTotalWeightDecode α hα u‖ ≤ ‖u‖ := by
  have hnorm : ‖fixedTotalWeightDecode (P := P) (hP := hP) α hα‖ ≤ 1 := by
    unfold fixedTotalWeightDecode occupationDiagonal
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((fixedTotalWeightDecode α hα).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)).trans_eq (one_mul _))

theorem fixedTotalWeightDecode_add (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (u : Fibre) :
    fixedTotalWeightDecode α hα (fixedTotalWeightDecode β hβ u) =
      fixedTotalWeightDecode (α+β) (add_nonneg hα hβ) u := by
  ext n
  rw [fixedTotalWeightDecode_apply, fixedTotalWeightDecode_apply, fixedTotalWeightDecode_apply,
    smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

theorem fixedTotalWeightDecode_injective (α : ℝ) (hα : 0 ≤ α) :
    Function.Injective (fixedTotalWeightDecode (P := P) (hP := hP) α hα) := by
  intro u v h
  ext n
  have he := congrArg (fun w : Fibre => w n) h
  rw [fixedTotalWeightDecode_apply, fixedTotalWeightDecode_apply] at he
  exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))) he

/-- A uniform bound on the weighted count truncations gives a genuine vector
in the exponentially weighted physical occupation sum. -/
theorem exists_fixedTotalWeightEncode_of_cut_bound (α : ℝ) (hα : 0 ≤ α)
    (u : Fibre) {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ N, ‖fixedTotalWeightCut α hα N u‖ ≤ B) :
    ∃ v : Fibre, fixedTotalWeightDecode α hα v = u ∧ ‖v‖ ≤ B := by
  let g (n : ℕ) := (Real.exp (α*n) : ℂ) • u n
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, ‖g n‖^2 ≤ B^2 := by
    have heq (n : ℕ) (hn : n ∈ Finset.range N) :
        g n = fixedTotalWeightCut α hα N u n := by
      rw [fixedTotalWeightCut_apply, ite_eq_left (Finset.mem_range.mp hn).le]
    calc
      _ = ∑ n ∈ Finset.range N, ‖fixedTotalWeightCut α hα N u n‖^2 :=
        Finset.sum_congr rfl fun n hn => congrArg (fun v => ‖v‖^2) (heq n hn)
      _ ≤ ‖fixedTotalWeightCut α hα N u‖^2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.sum_rpow_le_norm_rpow
          (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fixedTotalWeightCut α hα N u) (Finset.range N)
      _ ≤ _ := by gcongr; exact hcut N
  have hg : Memℓp g 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_range_le (fun _ => sq_nonneg _) hsum
  let v : Fibre := ⟨g, hg⟩
  refine ⟨v, ?_, ?_⟩
  · ext n
    rw [fixedTotalWeightDecode_apply]
    change (Real.exp (-α*n) : ℂ) • ((Real.exp (α*n) : ℂ) • u n) = u n
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show -α * (n : ℝ) + α*n = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hB
    rw [lp_two_norm_sq]
    exact Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hsum

/-- Encode the range of a linear map without an occupation cutoff, once
every output weight cutoff satisfies the same operator bound. -/
theorem exists_fixedTotalWeightEncode_clm_of_cut_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (α : ℝ) (hα : 0 ≤ α)
    (T : E →L[ℂ] Fibre) {B : ℝ} (hB : 0 ≤ B)
    (hcut : ∀ N, ‖(fixedTotalWeightCut α hα N).comp T‖ ≤ B) :
    ∃ V : E →L[ℂ] Fibre, (fixedTotalWeightDecode α hα).comp V = T ∧ ‖V‖ ≤ B := by
  classical
  choose g hg hgB using fun u : E =>
    exists_fixedTotalWeightEncode_of_cut_bound α hα (T u) (mul_nonneg hB (norm_nonneg u))
      (fun N => (((fixedTotalWeightCut α hα N).comp T).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hcut N) (norm_nonneg u)))
  let J := fixedTotalWeightDecode (P := P) (hP := hP) α hα
  have hinj := fixedTotalWeightDecode_injective (P := P) (hP := hP) α hα
  have hdecode (u : E) : J (g u) = T u := hg u
  let L : E →ₗ[ℂ] Fibre :=
    { toFun := g
      map_add' := fun u v => by
        apply hinj
        change J (g (u+v)) = J (g u+g v)
        simp only [map_add, hdecode]
      map_smul' := fun a u => by
        apply hinj
        change J (g (a • u)) = J (a • g u)
        simp only [map_smul, hdecode] }
  refine ⟨L.mkContinuous B hgB, ?_, LinearMap.mkContinuous_norm_le _ hB _⟩
  exact ContinuousLinearMap.ext hdecode

private theorem norm_fixedTotalWeightDecode_sub_cut_decode_le {γ δ : ℝ}
    (hδ : 0 ≤ δ) (hδγ : δ ≤ γ) (N : ℕ) (u : Fibre) :
    ‖fixedTotalWeightDecode δ hδ u -
      fixedTotalWeightCut (γ-δ) (sub_nonneg.mpr hδγ) N
        (fixedTotalWeightDecode γ (hδ.trans hδγ) u)‖ ≤ Real.exp (-δ*N) * ‖u‖ := by
  let a (n : ℕ) : ℂ := if n ≤ N then 0 else (Real.exp (-δ*n) : ℂ)
  have ha (n : ℕ) : ‖a n‖ ≤ Real.exp (-δ*N) := by
    dsimp only [a]
    split_ifs with hn
    · rw [norm_zero]
      positivity
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_monotone (mul_le_mul_of_nonpos_left (by exact_mod_cast (lt_of_not_ge hn).le)
        (neg_nonpos.mpr hδ))
  let T : Fibre →L[ℂ] Fibre := occupationDiagonal a (Real.exp_nonneg _) ha
  have heq :
      fixedTotalWeightDecode δ hδ u -
        fixedTotalWeightCut (γ-δ) (sub_nonneg.mpr hδγ) N
          (fixedTotalWeightDecode γ (hδ.trans hδγ) u) = T u := by
    ext n
    change fixedTotalWeightDecode δ hδ u n -
      fixedTotalWeightCut (γ-δ) (sub_nonneg.mpr hδγ) N
        (fixedTotalWeightDecode γ (hδ.trans hδγ) u) n = T u n
    rw [fixedTotalWeightCut_apply, fixedTotalWeightDecode_apply, fixedTotalWeightDecode_apply]
    change _ = occupationDiagonal a (Real.exp_nonneg _) ha u n
    rw [occupationDiagonal_apply]
    dsimp only [a]
    split_ifs
    · rw [zero_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
        show (γ-δ) * (n : ℝ) + -γ*n = -δ*n by ring, sub_self]
    · rw [sub_zero]
  rw [heq]
  have hnorm : ‖T‖ ≤ Real.exp (-δ*N) := by
    unfold T occupationDiagonal
    exact LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _
  exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))

/-- Uniform boundedness at the higher weight and strong convergence in the
physical sum imply strong convergence at every strictly smaller weight. -/
theorem tendsto_fixedTotalWeightDecode_of_tendsto {ι : Type*} {l : Filter ι}
    {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ ≤ γ) {v : ι → Fibre} {w : Fibre}
    {B : ℝ} (hv : ∀ᶠ i in l, ‖v i‖ ≤ B)
    (h : Tendsto (fun i => fixedTotalWeightDecode γ (hδ.le.trans hδγ) (v i)) l
      (𝓝 (fixedTotalWeightDecode γ (hδ.le.trans hδγ) w))) :
    Tendsto (fun i => fixedTotalWeightDecode δ hδ.le (v i)) l
      (𝓝 (fixedTotalWeightDecode δ hδ.le w)) := by
  let K := B + ‖w‖
  have hdecay : Tendsto (fun N : ℕ => Real.exp (-δ*N) * K) atTop (𝓝 0) := by
    have hto : Tendsto (fun N : ℕ => -δ * (N : ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).mpr tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp hto).mul_const K
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds (half_pos hε)))
  let W : Fibre →L[ℂ] Fibre := fixedTotalWeightCut (γ-δ) (sub_nonneg.mpr hδγ) N
  have ht := (W.continuous.tendsto _).comp h
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε), hv] with i hi hiv
  rw [dist_eq_norm, ← map_sub]
  let u := v i - w
  let z := fixedTotalWeightDecode δ hδ.le u
  let p := W (fixedTotalWeightDecode γ (hδ.le.trans hδγ) u)
  change ‖z‖ < ε
  have hsplit : ‖z‖ ≤ ‖z-p‖ + ‖p‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-p) p
  have hp : ‖p‖ < ε/2 := by
    simpa only [Function.comp_def, dist_eq_norm, ← map_sub, p, u] using hi
  have hz : ‖z-p‖ < ε/2 := by
    refine (norm_fixedTotalWeightDecode_sub_cut_decode_le hδ.le hδγ N u).trans_lt ?_
    have hu : ‖u‖ ≤ K := (norm_sub_le _ _).trans (add_le_add_left hiv _)
    exact (mul_le_mul_of_nonneg_left hu (Real.exp_nonneg _)).trans_lt (hN N le_rfl)
  linarith

end QG.Scalar.Scattering
