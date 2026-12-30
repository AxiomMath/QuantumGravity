import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightNearBand
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightScaleEvolution
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalCompressedPerturbation

/-! Weighted propagation and count removal for the full cut generators,
including the ordinary bounded perturbation. -/

noncomputable section
open Filter NormedSpace Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}
local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP

open private eq_sum_single_of_fixedTotal_support from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightNearBand
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

/-- The literal occupation cut, acting on the screened physical sum. -/
def fixedTotalOccupationCut (N : ℕ) : Op H := fixedTotalWeightCut 0 le_rfl N

theorem fixedTotalOccupationCut_apply (N m : ℕ) (u : Fibre) :
    fixedTotalOccupationCut N u m = if m ≤ N then u m else 0 := by
  change fixedTotalWeightCut (P := P) (hP := hP) 0 le_rfl N u m = _
  rw [fixedTotalWeightCut_apply (P := P) (hP := hP), zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]

theorem norm_fixedTotalOccupationCut_le (N : ℕ) :
    ‖fixedTotalOccupationCut (P := P) (hP := hP) N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [fixedTotalOccupationCut, zero_mul, Real.exp_zero] using
    norm_fixedTotalWeightCut_apply_le 0 le_rfl N u

theorem fixedTotalOccupationCut_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (fixedTotalOccupationCut (P := P) (hP := hP) N) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  exact (inner_fixedTotalWeightCut_swap 0 le_rfl N u v).symm

theorem tendsto_fixedTotalOccupationCut (u : Fibre) :
    Tendsto (fun N => fixedTotalOccupationCut N u) atTop (𝓝 u) := by
  have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u).tendsto_sum_nat
  have hsucc : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_add_atTop_nat 1
  have he (N : ℕ) : fixedTotalOccupationCut N u = ∑ n ∈ Finset.range (N+1), lp.single 2 n (u n) := by
    rw [eq_sum_single_of_fixedTotal_support (fixedTotalOccupationCut N u) N
      (fun m hm => by rw [fixedTotalOccupationCut_apply, ite_eq_right (Nat.not_le_of_lt hm)])]
    exact Finset.sum_congr rfl fun n hn => by
      rw [fixedTotalOccupationCut_apply, ite_eq_left (show n ≤ N by have := Finset.mem_range.mp hn; omega)]
  simpa only [Function.comp_def, he] using h.comp hsucc

private theorem weightCut_comp_occupationCut (β : ℝ) (hβ : 0 ≤ β) (M N : ℕ) :
    (fixedTotalWeightCut (P := P) (hP := hP) β hβ M).comp (fixedTotalOccupationCut N) =
      fixedTotalWeightCut β hβ (min M N) := by
  apply ContinuousLinearMap.ext
  intro u
  ext n
  change fixedTotalWeightCut β hβ M (fixedTotalOccupationCut N u) n =
    fixedTotalWeightCut β hβ (min M N) u n
  simp only [fixedTotalWeightCut_apply, le_min_iff]
  rw [fixedTotalOccupationCut_apply N n u]
  by_cases hM : n ≤ M <;> by_cases hN : n ≤ N <;> simp [hM, hN]

private theorem weightDecode_occupationCut (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (u : Fibre) :
    fixedTotalOccupationCut N (fixedTotalWeightDecode a ha u) =
      fixedTotalWeightDecode a ha (fixedTotalOccupationCut N u) := by
  ext n
  rw [fixedTotalOccupationCut_apply, fixedTotalWeightDecode_apply, fixedTotalWeightDecode_apply,
    fixedTotalOccupationCut_apply]
  by_cases hn : n ≤ N <;> simp [hn]

private theorem norm_weighted_ordinary_compression {a b L : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (T : Op H) (hL : 0 ≤ L) (N M : ℕ)
    (hT : ∀ M, ‖(fixedTotalWeightCut b hb M).comp
      (T.comp (fixedTotalWeightDecode b hb))‖ ≤ L) :
    ‖(fixedTotalWeightCut b hb M).comp (((fixedTotalOccupationCut N).comp
      (T.comp (fixedTotalOccupationCut N))).comp (fixedTotalWeightDecode a (hb.trans hba)))‖ ≤ L := by
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro u
  let x := fixedTotalWeightDecode (a-b) (sub_nonneg.mpr hba) u
  have hdecode : fixedTotalWeightDecode b hb x = fixedTotalWeightDecode a (hb.trans hba) u := by
    dsimp only [x]
    simp only [fixedTotalWeightDecode_add, show b+(a-b) = a by ring]
  have hcut : ‖fixedTotalOccupationCut N x‖ ≤ ‖u‖ := by
    exact ((fixedTotalOccupationCut N).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (norm_fixedTotalOccupationCut_le N) (norm_nonneg _)).trans
        ((one_mul _).le.trans (norm_fixedTotalWeightDecode_apply_le _ _ _)))
  change ‖fixedTotalWeightCut b hb M (fixedTotalOccupationCut N
    (T (fixedTotalOccupationCut N (fixedTotalWeightDecode a (hb.trans hba) u))))‖ ≤ L*‖u‖
  rw [← hdecode, weightDecode_occupationCut, ← ContinuousLinearMap.comp_apply (fixedTotalWeightCut b hb M),
    weightCut_comp_occupationCut]
  let F := (fixedTotalWeightCut b hb (min M N)).comp (T.comp (fixedTotalWeightDecode b hb))
  change ‖F (fixedTotalOccupationCut N x)‖ ≤ _
  exact (F.le_of_opNorm_le (hT _) _).trans (mul_le_mul_of_nonneg_left hcut hL)

private theorem compressed_ordinary_tendsto (T : Op H) (v : Fibre) :
    Tendsto (fun N => fixedTotalOccupationCut N (T (fixedTotalOccupationCut N v)))
      atTop (𝓝 (T v)) := by
  exact tendsto_apply_of_uniform_bound (fun N => norm_fixedTotalOccupationCut_le N)
    (T.continuous.tendsto _ |>.comp (tendsto_fixedTotalOccupationCut v))
    (tendsto_fixedTotalOccupationCut (T v))

private theorem compressed_ordinary_isSelfAdjoint (T : Op H) (hT : IsSelfAdjoint T) (N : ℕ) :
    IsSelfAdjoint ((fixedTotalOccupationCut N).comp (T.comp (fixedTotalOccupationCut N))) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  let C := fixedTotalOccupationCut (P := P) (hP := hP) N
  have hC := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (fixedTotalOccupationCut_isSelfAdjoint (P := P) (hP := hP) N)
  change ⟪C (T (C u)), v⟫_ℂ = ⟪u, C (T (C v))⟫_ℂ
  exact (hC _ _).trans
    (((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) _ _).trans (hC _ _))

/-- The one-step part and the separately bounded ordinary part propagate
from weight (a) to weight (b) uniformly in cutoff. The limits are the
orbits of the realized bounded perturbation, in the smaller weight. -/
theorem exists_fixedTotal_weighted_perturbed_evolution {a b L : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (A : FiniteCount.Action H)
    (hcore : ∀ n (u : Fibre), u ∈ A.core n ↔ ∀ m > n, u m = 0)
    (hcut : ∀ N (u : Fibre), A.compression N u ∈ A.core N)
    (K : Op H) (hK : IsSelfAdjoint K) (hL : 0 ≤ L)
    (hord : ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ a → ∀ M,
      ‖(fixedTotalWeightCut β hβ M).comp (K.comp (fixedTotalWeightDecode β hβ))‖ ≤ L)
    (s : ℝ) (hs : |s| * (3*A.C*Real.exp a*(2*(a-b)+1) + (a-b)*L) * Real.exp 1 ≤ (a-b)/4)
    (u : Fibre) :
    let G : BoundedInteraction.Group H := ⟨A.unitaryGroup, A.unitaryGroup_add, A.unitaryGroup_continuous⟩
    let T (N : ℕ) := A.compression N + (fixedTotalOccupationCut N).comp (K.comp (fixedTotalOccupationCut N))
    let x := fixedTotalWeightDecode a (hb.trans hba.le) u
    ∃ (v : ℕ → Fibre) (w : Fibre),
      (∀ N, fixedTotalWeightDecode b hb (v N) = exp (s • (Complex.I • T N)) x ∧ ‖v N‖ ≤ 2*‖u‖) ∧
      fixedTotalWeightDecode b hb w = (G.perturb K hK).U s x ∧
      ‖w‖ ≤ 2*‖u‖ ∧ Tendsto v atTop (𝓝 w) := by
  intro G T x
  let γ := (a+b)/2
  have hbγ : b < γ := by dsimp only [γ]; linarith
  have hγa : γ < a := by dsimp only [γ]; linarith
  have hγ : 0 ≤ γ := hb.trans hbγ.le
  let C := 3*A.C*Real.exp a*(2*(a-b)+1) + (a-b)*L
  have hC : 0 ≤ C := by dsimp only [C]; positivity [A.C_pos, sub_pos.mpr hba]
  have hscale (N : ℕ) (p q : ℝ) (hqγ : γ ≤ q) (hqp : q < p) (hpa : p ≤ a) :
      ∃ V : Op H, ∀ hp : 0 ≤ p, ∀ hq : 0 ≤ q,
        (fixedTotalWeightDecode q hq).comp V = (T N).comp (fixedTotalWeightDecode p hp) ∧
        ‖V‖ ≤ C/(p-q) := by
    have hq := hγ.trans hqγ
    have hp := hq.trans hqp.le
    have hgap : 0 < p-q := sub_pos.mpr hqp
    have hgap' : p-q ≤ a-b := sub_le_sub hpa (hbγ.le.trans hqγ)
    have hcutnorm (M : ℕ) : ‖(fixedTotalWeightCut q hq M).comp
        ((T N).comp (fixedTotalWeightDecode p hp))‖ ≤ C/(p-q) := by
      change ‖(fixedTotalWeightCut q hq M).comp
        ((A.compression N + _).comp (fixedTotalWeightDecode p hp))‖ ≤ _
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      refine (norm_add_le _ _).trans ((add_le_add
        (norm_fixedTotal_weighted_oneStep_compression hq hqp A hcore hcut N M)
        (norm_weighted_ordinary_compression hq hqp.le K hL N M (hord q hq (hqp.le.trans hpa)))).trans ?_)
      apply (le_div_iff₀ hgap).mpr
      have hnear : Real.exp q ≤ Real.exp a := Real.exp_monotone (hqp.le.trans hpa)
      have hfactor : (2+(p-q)⁻¹)*(p-q) ≤ 2*(a-b)+1 := by
        rw [add_mul, inv_mul_cancel₀ hgap.ne']
        linarith only [hgap']
      calc
        _ = 3*A.C * (Real.exp q * ((2+(p-q)⁻¹)*(p-q))) + L*(p-q) := by ring
        _ ≤ _ := add_le_add
          ((mul_le_mul_of_nonneg_left
            (mul_le_mul hnear hfactor (by positivity) (Real.exp_nonneg _))
            (by positivity [A.C_pos])).trans_eq (by ring))
          ((mul_le_mul_of_nonneg_left hgap' hL).trans_eq (mul_comm _ _))
    obtain ⟨V,hV,hVn⟩ := exists_fixedTotalWeightEncode_clm_of_cut_bound q hq
      ((T N).comp (fixedTotalWeightDecode p hp)) (div_nonneg hC hgap.le) hcutnorm
    exact ⟨V, fun _ _ => ⟨hV,hVn⟩⟩
  have hsγ : |s| * C * Real.exp 1 / (a-γ) ≤ 1/2 := by
    apply (div_le_iff₀ (sub_pos.mpr hγa)).mpr
    exact hs.trans_eq (by dsimp only [γ]; ring)
  have hexp (N : ℕ) : ∃ V : Op H,
      (fixedTotalWeightDecode γ hγ).comp V = (exp (s • (Complex.I • T N))).comp
        (fixedTotalWeightDecode a (hb.trans hba.le)) ∧ ‖V‖ ≤ 2 := by
    obtain ⟨V, hV, hVn⟩ := exists_fixedTotal_weighted_exp_of_inverse_gap (T N) hγ hγa hC (hscale N) s hsγ
    refine ⟨V, hV.trans ?_, hVn⟩
    have he : ((s : ℂ)*Complex.I) • T N = s • (Complex.I • T N) := by
      rw [← smul_smul]
      exact Complex.coe_smul s _
    rw [he]
  choose V hV hVn using hexp
  let y (N : ℕ) := exp (s • (Complex.I • T N)) x
  let z := (G.perturb K hK).U s x
  have hstrong : Tendsto y atTop (𝓝 z) := by
    let B (N : ℕ) := (fixedTotalOccupationCut N).comp (K.comp (fixedTotalOccupationCut N))
    have hBN (N : ℕ) : ‖B N‖₊ ≤ ‖K‖₊ := by
      change ‖B N‖ ≤ ‖K‖
      let R := fixedTotalOccupationCut (P := P) (hP := hP) N
      calc
        _ ≤ ‖R‖ * ‖K.comp R‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖R‖ * (‖K‖ * ‖R‖) := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ 1 * (‖K‖ * 1) := by
          gcongr <;> exact norm_fixedTotalOccupationCut_le N
        _ = _ := by ring
    exact finiteCount_perturbed_exponent_tendsto A B K
      (fun N => compressed_ordinary_isSelfAdjoint K hK N) hK hBN (compressed_ordinary_tendsto K) s x
  have hVy (N : ℕ) : fixedTotalWeightDecode γ hγ (V N u) = y N :=
    DFunLike.congr_fun (hV N) u
  have hyB (N : ℕ) : ‖V N u‖ ≤ 2*‖u‖ := (V N).le_of_opNorm_le (hVn N) u
  have hzCut (M : ℕ) : ‖fixedTotalWeightCut γ hγ M z‖ ≤ 2*‖u‖ := by
    have hzNorm := (((fixedTotalWeightCut γ hγ M).continuous.tendsto z).comp hstrong).norm
    apply le_of_tendsto hzNorm
    filter_upwards with N
    change ‖fixedTotalWeightCut γ hγ M (y N)‖ ≤ _
    rw [← hVy N]
    have hcutDecode (w : Fibre) : fixedTotalWeightCut γ hγ M (fixedTotalWeightDecode γ hγ w) =
        fixedTotalOccupationCut M w := by
      ext n
      rw [fixedTotalWeightCut_apply, fixedTotalWeightDecode_apply, fixedTotalOccupationCut_apply]
      split_ifs
      · rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
          show γ * (n : ℝ) + -γ*n = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
      · rfl
    rw [hcutDecode]
    exact (((fixedTotalOccupationCut M).le_opNorm (V N u)).trans
      ((mul_le_mul_of_nonneg_right (norm_fixedTotalOccupationCut_le M) (norm_nonneg _)).trans_eq
        (one_mul _))).trans (hyB N)
  obtain ⟨w, hw, hwB⟩ := exists_fixedTotalWeightEncode_of_cut_bound γ hγ z (by positivity) hzCut
  let δ := γ-b
  have hδ : 0 < δ := sub_pos.mpr hbγ
  have hδγ : δ ≤ γ := sub_le_self _ hb
  have hvw : Tendsto (fun N => fixedTotalWeightDecode γ hγ (V N u)) atTop
      (𝓝 (fixedTotalWeightDecode γ hγ w)) := by simpa only [hVy, hw] using hstrong
  have hvw' := tendsto_fixedTotalWeightDecode_of_tendsto hδ hδγ (Eventually.of_forall hyB) hvw
  have hdec (q : Fibre) : fixedTotalWeightDecode b hb (fixedTotalWeightDecode δ hδ.le q) =
      fixedTotalWeightDecode γ hγ q := by
    rw [fixedTotalWeightDecode_add]
    simp only [show b+δ = γ by dsimp only [δ]; ring]
  refine ⟨fun N => fixedTotalWeightDecode δ hδ.le (V N u), fixedTotalWeightDecode δ hδ.le w,
    fun N => ⟨(hdec _).trans (hVy N), (norm_fixedTotalWeightDecode_apply_le _ _ _).trans (hyB N)⟩,
    (hdec _).trans hw, (norm_fixedTotalWeightDecode_apply_le _ _ _).trans hwB, hvw'⟩

end QG.Scalar.Scattering
