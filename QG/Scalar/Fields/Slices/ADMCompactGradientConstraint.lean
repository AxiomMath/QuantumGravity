import QG.Scalar.Fields.Slices.ADMCompactExtension
import QG.Scalar.Fields.Slices.ADMTransportEnergy
import QG.Scalar.Fields.Slices.ADMTimeReflection
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! Signed uniqueness of the gradient defect for compactly supported shifts. -/

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (d4_space)

private theorem compactShift_bounds {V : Four → Axis → ℝ} {S : Set Four}
    (hS : IsCompact S) (hV : ∀ k, ContDiff ℝ ∞ (fun q => V q k))
    (hzero : ∀ q ∉ S, V q = 0) :
    ∃ L M : ℝ, 0 < L ∧ 0 ≤ M ∧
      (∀ q, ‖(WithLp.toLp 2 (V q) : Space3)‖ ≤ L) ∧
      (∀ q (i j : Axis), |d4 (fun r => V r j) i.succ q| ≤ M) := by
  let W (q : Four) : Space3 := WithLp.toLp 2 (V q)
  have hW : Continuous W :=
    (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp (continuous_pi fun j => (hV j).continuous)
  have hWc : HasCompactSupport W := HasCompactSupport.intro hS fun q hq => by simp [W, hzero q hq]
  let H (q : Four) (i j : Axis) := d4 (fun r => V r j) i.succ q
  have hH : Continuous H := continuous_pi fun i => continuous_pi fun j =>
    ((hV j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hHc : HasCompactSupport H := HasCompactSupport.intro hS fun q hq => by
    have hg : ∀ᶠ r in 𝓝 q, r ∉ S := hS.isClosed.isOpen_compl.mem_nhds hq
    funext i j
    have he : (fun r => V r j) =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) :=
      hg.mono fun r hr => congrFun (hzero r hr) j
    change fderiv ℝ (fun r => V r j) q (unit4 i.succ) = 0
    rw [he.fderiv_eq, fderiv_const_apply, zero_apply]
  obtain ⟨L, hL⟩ := hWc.exists_bound_of_continuous hW
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous hH
  refine ⟨max 1 L, M, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (norm_nonneg (H 0)).trans (hM 0), fun q => (hL q).trans (le_max_right _ _), ?_⟩
  intro q i j
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (H q i) j).trans ((norm_le_pi_norm (H q) i).trans (hM q))

private theorem gradientDefect_zero_forward {V : Four → Axis → ℝ} {D : Axis → Function4}
    {a b L M : ℝ} (hV : ∀ j, ContDiff ℝ 1 (fun q => V q j))
    (hD : ∀ j, ContDiff ℝ 1 (D j)) (hL : 0 < L) (hM : 0 ≤ M)
    (hspeed : ∀ q, ‖(WithLp.toLp 2 (V q) : Space3)‖ ≤ L)
    (hderiv : ∀ q (i j : Axis), |d4 (fun r => V r j) i.succ q| ≤ M)
    (hzero : ∀ z j, D j (a,z) = 0)
    (hEq : ∀ q : Four, q.1 ∈ Icc a b → ∀ j,
      admNormalD V (D j) q = ∑ k, d4 (fun r => V r k) j.succ q * D k q)
    {p : Four} (hp : p.1 ∈ Icc a b) : ∀ j, D j p = 0 := by
  let E : Function4 := fun q => ∑ j, D j q ^ 2
  let F (k : Axis) : Function4 := fun q => -(V q k) * E q
  let T : Space3 →L[ℝ] Space3 := L⁻¹ • ContinuousLinearMap.id ℝ Space3
  have hE : ContDiff ℝ 1 E := ContDiff.sum fun j _ => (hD j).pow 2
  have hF (k : Axis) : ContDiff ℝ 1 (F k) := (hV k).neg.mul hE
  have hEn (q : Four) : 0 ≤ E q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT (u : Space3) : ‖T u‖ = L⁻¹ * ‖u‖ := by
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  have hVnorm (q : Four) : ‖T (WithLp.toLp 2 (V q))‖ ≤ 1 := by
    rw [hT, ← inv_mul_cancel₀ hL.ne']
    exact mul_le_mul_of_nonneg_left (hspeed q) (inv_nonneg.mpr hL.le)
  have hbulk (q : Four) (hq : q.1 ∈ Icc a b) :
      d4 E 0 q + ∑ k, d4 (F k) k.succ q ≤ (12 * M) * E q := by
    rw [show d4 E 0 q + ∑ k, d4 (F k) k.succ q = ∑ i, ∑ j, admGradientDefectCoupling V D q i j from
      admGradientDefect_energy (fun j => (hV j).differentiable one_ne_zero q)
        (fun j => (hD j).differentiable one_ne_zero q) (hEq q hq)]
    calc
      _ ≤ ∑ i, ∑ j, (4 * M) / 2 * (D i q ^ 2 + D j q ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact (le_abs_self _).trans (admGradientDefect_coupling_bound D hM (hderiv q) i j)
      _ = (4 * M) / 2 * ((∑ i : Axis, ∑ _j : Axis, D i q ^ 2) +
          (∑ _i : Axis, ∑ j : Axis, D j q ^ 2)) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        change 4 * M / 2 * (3 * E q + 3 * E q) = _
        ring
  have hflux (z : Space3) (q : Four) :
      ⟪z, T 0⟫_ℝ * E q - (∑ k, ⟪z, T (axis k)⟫_ℝ * F k q) ≤ ‖z‖ * E q := by
    let v : Space3 := WithLp.toLp 2 (V q)
    have he : ∑ k, ⟪z, T (axis k)⟫_ℝ * V q k = ⟪z, T v⟫_ℝ := by
      have hs := congrArg (fun u : Space3 => ⟪z, T u⟫_ℝ) (QG.Geometry.axis_sum v)
      simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right, mul_comm] using hs
    have hsum : -(∑ k, ⟪z, T (axis k)⟫_ℝ * F k q) = ⟪z, T v⟫_ℝ * E q := by
      rw [← Finset.sum_neg_distrib, ← he, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by unfold F; ring
    simp only [map_zero, inner_zero_right, zero_mul, zero_sub, hsum]
    apply mul_le_mul_of_nonneg_right _ (hEn q)
    exact (real_inner_le_norm z (T v)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hVnorm q) (norm_nonneg z))
  have he := wave_energy_vanishes_in_ellipsoid T (0 : Space3) p.2
    (C := 12 * M) (δ := 1) (κ := L⁻¹) (hp.1.trans hp.2) zero_lt_one (inv_pos.mpr hL)
    (fun u => (hT u).ge) hE hF (fun t _ x => hEn (t,x))
    (fun x _ => by simp [E, hzero])
    (fun t ht x _ => by
      simpa only [d4_space ((hF _).differentiable one_ne_zero (t,x))] using
        hbulk (t,x) (Ico_subset_Icc_self ht))
    (fun t _ x _ => hflux _ (t,x)) p.1 hp p.2 (by
      simp only [waveEllipsoidOffset, sub_self, smul_zero, add_zero, map_zero, norm_zero]
      linarith [hp.2])
  intro j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (D k p))).mp
    he j (Finset.mem_univ j))

private theorem reflectADML_d4_time {f : Function4} {q : Four}
    (hf : DifferentiableAt ℝ f (reflectADML q)) :
    d4 (f ∘ reflectADML) 0 q = -d4 f 0 (reflectADML q) := by
  rw [d4, fderiv_comp q hf reflectADML.differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, show reflectADML (unit4 0) = -unit4 0 by simp [unit4],
    map_neg, d4]

private theorem reflectADML_d4_space {f : Function4} {q : Four}
    (hf : DifferentiableAt ℝ f (reflectADML q)) (j : Axis) :
    d4 (f ∘ reflectADML) j.succ q = d4 f j.succ (reflectADML q) := by
  rw [d4, fderiv_comp q hf reflectADML.differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, show reflectADML (unit4 j.succ) = unit4 j.succ by simp [unit4], d4]

/-- A C¹ defect solving the homogeneous shift-transport equation on a closed slab
vanishes from zero initial or terminal data when the smooth shift has compact support. -/
theorem admGradientDefect_zero_of_compactShift {V : Four → Axis → ℝ} {D : Axis → Function4}
    {S : Set Four} {lo a b hi : ℝ} (retarded : Bool)
    (hS : IsCompact S) (hV : ∀ j, ContDiff ℝ ∞ (fun q => V q j)) (hVzero : ∀ q ∉ S, V q = 0)
    (hla : lo < a) (hbh : b < hi) (hD : ∀ j, ContDiffOn ℝ 1 (D j) (Ioo lo hi ×ˢ univ))
    (hzero : ∀ z j, D j ((if retarded then a else b),z) = 0)
    (hEq : ∀ q : Four, q.1 ∈ Icc a b → ∀ j,
      admNormalD V (D j) q = ∑ k, d4 (fun r => V r k) j.succ q * D k q)
    {p : Four} (hp : p.1 ∈ Icc a b) : ∀ j, D j p = 0 := by
  obtain ⟨L, M, hL, hM, hspeed, hderiv⟩ := compactShift_bounds hS hV hVzero
  have hV₁ (j : Axis) : ContDiff ℝ 1 (fun q => V q j) := (hV j).of_le (by simp)
  have hab := hp.1.trans hp.2
  obtain ⟨θ, hθ, hθrange, hθid⟩ := exists_smooth_strip_parameter hla hab hbh
  let R (q : Four) : Four := (θ q.1, q.2)
  let U (j : Axis) := D j ∘ R
  have hR : ContDiff ℝ 1 R :=
    ((hθ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).prodMk contDiff_snd
  have hRrange : MapsTo R univ (Ioo lo hi ×ˢ (univ : Set Space3)) :=
    fun q _ => ⟨hθrange q.1, mem_univ _⟩
  have hU (j : Axis) : ContDiff ℝ 1 (U j) :=
    contDiffOn_univ.mp ((hD j).comp hR.contDiffOn hRrange)
  have hUgerm {q : Four} (hq : q.1 ∈ Icc a b) (j : Axis) : U j =ᶠ[𝓝 q] D j := by
    have hg := (hθid q.1 hq).comp_tendsto (continuous_fst.continuousAt (x := q))
    exact hg.mono fun z hz => congrArg (D j) (Prod.ext hz rfl)
  have hUeq {q : Four} (hq : q.1 ∈ Icc a b) (j : Axis) : U j q = D j q :=
    (hUgerm hq j).self_of_nhds
  have hUtransport (q : Four) (hq : q.1 ∈ Icc a b) (j : Axis) :
      admNormalD V (U j) q = ∑ k, d4 (fun r => V r k) j.succ q * U k q := by
    unfold admNormalD at hEq ⊢
    simpa only [d4, (hUgerm hq j).fderiv_eq (𝕜 := ℝ), hUeq hq] using hEq q hq j
  intro j
  rw [← hUeq hp j]
  cases retarded with
  | true =>
    exact gradientDefect_zero_forward hV₁ hU hL hM hspeed hderiv
      (fun z k => (hUeq (q := (a,z)) ⟨le_rfl, hab⟩ k).trans (hzero z k)) hUtransport hp j
  | false =>
    let V' (q : Four) (k : Axis) := -V (reflectADML q) k
    let U' (k : Axis) := U k ∘ reflectADML
    have hV' (k : Axis) : ContDiff ℝ 1 (fun q => V' q k) := (hV₁ k).neg.comp reflectADML.contDiff
    have hU' (k : Axis) : ContDiff ℝ 1 (U' k) := (hU k).comp reflectADML.contDiff
    have hspeed' (q : Four) : ‖(WithLp.toLp 2 (V' q) : Space3)‖ ≤ L := by
      change ‖-(WithLp.toLp 2 (V (reflectADML q)) : Space3)‖ ≤ L
      simpa only [norm_neg] using hspeed (reflectADML q)
    have hspaceV (q : Four) (i k : Axis) :
        d4 (fun r => V' r k) i.succ q = -d4 (fun r => V r k) i.succ (reflectADML q) := by
      have he := reflectADML_d4_space ((hV₁ k).differentiable one_ne_zero (reflectADML q)) i
      rw [← he]
      unfold d4 V'
      rw [fderiv_fun_neg, neg_apply]
      rfl
    have hderiv' (q : Four) (i k : Axis) : |d4 (fun r => V' r k) i.succ q| ≤ M := by
      rw [hspaceV, abs_neg]
      exact hderiv (reflectADML q) i k
    have hzero' (z : Space3) (k : Axis) : U' k (-b,z) = 0 := by
      simpa only [U', Function.comp_apply, reflectADML_apply, neg_neg] using
        (hUeq (q := (b,z)) ⟨hab,le_rfl⟩ k).trans (hzero z k)
    have htransport' (q : Four) (hq : q.1 ∈ Icc (-b) (-a)) (k : Axis) :
        admNormalD V' (U' k) q = ∑ i, d4 (fun r => V' r i) k.succ q * U' i q := by
      have hqr : (reflectADML q).1 ∈ Icc a b := by
        change a ≤ -q.1 ∧ -q.1 ≤ b
        exact ⟨by simpa only [neg_neg] using neg_le_neg hq.2,
          by simpa only [neg_neg] using neg_le_neg hq.1⟩
      have hd := (hU k).differentiable one_ne_zero (reflectADML q)
      have he := congrArg Neg.neg (hUtransport (reflectADML q) hqr k)
      simp only [admNormalD, neg_sub] at he
      simp only [hspaceV]
      simp only [admNormalD, U', V', reflectADML_d4_time hd, reflectADML_d4_space hd,
        Function.comp_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
      linarith only [he]
    have hp' : (reflectADML p).1 ∈ Icc (-b) (-a) := ⟨neg_le_neg hp.2, neg_le_neg hp.1⟩
    have he := gradientDefect_zero_forward hV' hU' hL hM hspeed' hderiv' hzero' htransport' hp' j
    simpa only [U', Function.comp_apply, reflectADML_apply, neg_neg, Prod.eta] using he

/-- The compact ADM extension preserves the signed gradient constraint across the slab. -/
theorem ADMCompactExtension.gradientDefect_zero {G : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {K : Set Four} (A : ADMCompactExtension G N V K)
    {D : Axis → Function4} {lo a b hi : ℝ} (retarded : Bool) (hla : lo < a) (hbh : b < hi)
    (hD : ∀ j, ContDiffOn ℝ 1 (D j) (Ioo lo hi ×ˢ univ))
    (hzero : ∀ z j, D j ((if retarded then a else b),z) = 0)
    (hEq : ∀ q : Four, q.1 ∈ Icc a b → ∀ j,
      admNormalD A.shift (D j) q = ∑ k, d4 (fun r => A.shift r k) j.succ q * D k q)
    {p : Four} (hp : p.1 ∈ Icc a b) : ∀ j, D j p = 0 :=
  admGradientDefect_zero_of_compactShift retarded A.compact A.shift_smooth
    (fun q hq => (A.outside q hq).2.2) hla hbh hD hzero hEq hp

end QG.Scalar.Fields
