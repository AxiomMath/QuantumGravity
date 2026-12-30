import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContrast

/-! Cartesian jets of the cone-cut soft tensor on nominal rest axes. -/

noncomputable section
open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (transverse project_rank_one)

open private lateTree_compact_jet lateTree_comp_bound lateTree_enlarge from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private LateOrdinaryRealBound lateOrdinary_real_mul lateOrdinary_inv lateOrdinary_comp_norm
  from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet

private abbrev SoftPoint := ℝ × Space3 × Space3
private abbrev SoftData := ℝ × SoftPoint

/-- The cone-cut nominal soft tensor in the common rest frame. -/
def lateSoftCone (c : Constants) (η : ℝ) (i j : Axis) (z : ℝ × Space3 × Space3) : ℝ :=
  step ((1 - ⟪z.2.1,z.2.2⟫_ℝ^2)/η) * softSum c (z.1,0) z.2.1 z.2.2 i j

private def lateSoftGap (z : SoftPoint) : ℝ := 1 - ⟪z.2.1,z.2.2⟫_ℝ^2

private def lateSoftTransverse (n l : Space3) : Space3 := n - ⟪l,n⟫_ℝ • l

private def lateSoftTensor (n l : Space3) (i j : Axis) : ℝ :=
  let v := lateSoftTransverse n l
  v i * v j - ‖v‖^2 / 2 * (kr i j - l i * l j)

private theorem lateSoft_Tsoft_smul (s : ℝ) (n l : Space3) (hn : ‖n‖ = 1) (hl : ‖l‖ = 1)
    (i j : Axis) :
    Tsoft (nullVec (s • n)) l i j =
      (|s| - s * ⟪n,l⟫_ℝ)⁻¹ * (s^2 * lateSoftTensor n l i j) := by
  have hl₀ : l ≠ 0 := norm_pos_iff.mp (by rw [hl]; exact zero_lt_one)
  have ht : transverse l (s • n) = s • lateSoftTransverse n l := by
    simp only [transverse, lateSoftTransverse, hl, one_pow, div_one,
      real_inner_smul_right, smul_sub, smul_smul]
  have hP : Project l i j = kr i j - l i * l j := by
    simp only [Project, Matrix.of_apply, hl, one_pow, div_one]
  have hNum : TTproject l (Matrix.of fun a b => (s • n) a * (s • n) b) i j =
      s^2 * lateSoftTensor n l i j := by
    rw [project_rank_one l (s • n) hl₀, ht, hP, lateSoftTensor]
    simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [Tsoft, nullVec, Matrix.smul_apply, smul_eq_mul, norm_smul, hn, mul_one,
    Real.norm_eq_abs, real_inner_smul_left, hNum]

private theorem lateSoft_sum_rest (c : Constants) {m : ℝ} (hm : 0 < m)
    (n l : Space3) (hn : ‖n‖ = 1) (hl : ‖l‖ = 1) (i j : Axis)
    (hGap : 0 < 1 - ⟪n,l⟫_ℝ^2) :
    softSum c (m,0) n l i j = (c.vertex*m/2) * lateSoftTensor n l i j / (1 - ⟪n,l⟫_ℝ^2) := by
  let s := m/2
  let d := ⟪n,l⟫_ℝ
  have hs : 0 < s := half_pos hm
  have hd₁ : 1-d ≠ 0 := by
    intro h
    have hd : d = 1 := by linarith only [h]
    change 0 < 1-d^2 at hGap
    simp only [hd, one_pow, sub_self, lt_irrefl] at hGap
  have hd₂ : 1+d ≠ 0 := by
    intro h
    have hd : d = -1 := by linarith only [h]
    change 0 < 1-d^2 at hGap
    norm_num [hd] at hGap
  have hp : s - s*d ≠ 0 := by
    rw [show s - s*d = s*(1-d) by ring]
    exact mul_ne_zero hs.ne' hd₁
  have hq : s - (-s)*d ≠ 0 := by
    rw [show s - (-s)*d = s*(1+d) by ring]
    exact mul_ne_zero hs.ne' hd₂
  rw [softSum, invariantMass_at_rest hm, Fin.sum_univ_two]
  simp only [boostTo_at_rest hm, opposite, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_div]
  change (c.vertex/2) * (Tsoft (nullVec (s • n)) l i j +
      Tsoft (nullVec ((-s) • n)) l i j) = _
  rw [lateSoft_Tsoft_smul s n l hn hl i j, lateSoft_Tsoft_smul (-s) n l hn hl i j,
    abs_of_pos hs, abs_of_neg (neg_lt_zero.mpr hs), neg_neg]
  change (c.vertex/2) * ((s-s*d)⁻¹ * (s^2 * lateSoftTensor n l i j) +
      (s-(-s)*d)⁻¹ * ((-s)^2 * lateSoftTensor n l i j)) =
    (c.vertex*m/2) * lateSoftTensor n l i j / (1-d^2)
  change 0 < 1-d^2 at hGap
  field_simp [hp, hq, hGap.ne', hs.ne', hd₁, hd₂]
  dsimp only [s]
  ring

private theorem lateSoft_gap_smooth : ContDiff ℝ 1 lateSoftGap :=
  contDiff_const.sub (((contDiff_snd.fst : ContDiff ℝ 1 (fun z : SoftPoint => z.2.1)).inner ℝ
    contDiff_snd.snd).pow 2)

private theorem lateSoft_tensor_smooth (i j : Axis) :
    ContDiff ℝ 1 (fun z : SoftPoint => lateSoftTensor z.2.1 z.2.2 i j) := by
  have hn : ContDiff ℝ 1 (fun z : SoftPoint => z.2.1) := contDiff_snd.fst
  have hl : ContDiff ℝ 1 (fun z : SoftPoint => z.2.2) := contDiff_snd.snd
  have hv : ContDiff ℝ 1 (fun z : SoftPoint => lateSoftTransverse z.2.1 z.2.2) :=
    hn.sub ((hl.inner ℝ hn).smul hl)
  have coord (a : Axis) : ContDiff ℝ 1 (fun v : Space3 => v a) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) a).contDiff
  unfold lateSoftTensor
  exact ((coord i).comp hv |>.mul ((coord j).comp hv)).sub
    (((hv.norm_sq ℝ).div_const 2).mul
      (contDiff_const.sub (((coord i).comp hl).mul ((coord j).comp hl))))

private theorem lateSoft_step_fderiv_bound :
    ∃ D ≥ (0 : ℝ), ∀ x, ‖fderiv ℝ step x‖ ≤ D := by
  obtain ⟨D, hD, h⟩ := lateTree_compact_jet (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    isOpen_univ (subset_univ _) (step_smooth 1).contDiffOn
  refine ⟨D, hD, fun x => ?_⟩
  by_cases hx : x ∈ Icc (1 : ℝ) 2
  · exact (h x hx).2
  by_cases hx₁ : x < 1
  · have he : step =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx₁] with y hy
      exact step_zero y hy.le
    rwa [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]
  · have hx₂ : 2 < x := lt_of_not_ge fun hy => hx ⟨le_of_not_gt hx₁, hy⟩
    have he : step =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx₂] with y hy
      exact step_one y hy.le
    rwa [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]

private def LateSoftDomain (δ : ℝ) (x : SoftData) : Prop :=
  ‖x‖ ≤ 1 ∧ δ ≤ x.1 ∧ δ ≤ lateSoftGap x.2

private theorem lateSoft_compact_bound {f : SoftData → ℝ} (hf : ContDiff ℝ 1 f) :
    LateOrdinaryRealBound LateSoftDomain f := by
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_closedBall (0 : SoftData) 1)
    isOpen_univ (subset_univ _) hf.contDiffOn
  refine ⟨0, C, hC, fun δ _ x hx => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : SoftData) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  simpa only [pow_zero, div_one] using And.intro hf.contDiffAt (h x hx')

private theorem lateSoft_step_bound {f : SoftData → ℝ}
    (hf : LateOrdinaryRealBound LateSoftDomain f) :
    LateOrdinaryRealBound LateSoftDomain (fun x => step (f x)) := by
  obtain ⟨D, hD, h⟩ := lateSoft_step_fderiv_bound
  obtain ⟨b, C, hC, hf⟩ := hf
  refine ⟨b, max 1 (D*C), zero_le_one.trans (le_max_left _ _), fun δ hδ x hx => ?_⟩
  obtain ⟨hs, _, hd⟩ := hf δ hδ x hx
  have hs' := (step_smooth 1).contDiffAt (x := f x)
  refine ⟨hs'.fun_comp x hs, ?_, ?_⟩
  · have hv : ‖step (f x)‖ ≤ 1 := by
      unfold step
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    calc
      _ ≤ 1 := hv
      _ ≤ 1/δ^b := by simpa only [pow_zero, div_one] using
        lateTree_enlarge hδ zero_le_one (Nat.zero_le b)
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hδ.1.le _)
  · calc
      _ ≤ D*(C/δ^b) := lateOrdinary_comp_norm (hs'.differentiableAt (by norm_num))
        (hs.differentiableAt (by norm_num)) (h _) hd
      _ = D*C/δ^b := by rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le _)

private def lateSoftRegular (c : Constants) (i j : Axis) (x : SoftData) : ℝ :=
  step (lateSoftGap x.2 / x.1) *
    ((c.vertex*x.2.1/2) * lateSoftTensor x.2.2.1 x.2.2.2 i j) * (lateSoftGap x.2)⁻¹

private theorem lateSoft_regular_bound (c : Constants) (i j : Axis) :
    LateOrdinaryRealBound LateSoftDomain (lateSoftRegular c i j) := by
  have hGap : LateOrdinaryRealBound LateSoftDomain (fun x => lateSoftGap x.2) :=
    lateSoft_compact_bound (lateSoft_gap_smooth.comp contDiff_snd)
  have hinvGap := lateOrdinary_inv hGap fun δ hδ x hx => by
    have hpos : 0 < lateSoftGap x.2 := hδ.1.trans_le hx.2.2
    rw [abs_of_pos hpos]
    exact hx.2.2
  have hη : LateOrdinaryRealBound LateSoftDomain (fun x => x.1) :=
    lateSoft_compact_bound contDiff_fst
  have hinvη := lateOrdinary_inv hη fun δ hδ x hx => by
    have hpos : 0 < x.1 := hδ.1.trans_le hx.2.1
    rw [abs_of_pos hpos]
    exact hx.2.1
  have hNum : LateOrdinaryRealBound LateSoftDomain
      (fun x => (c.vertex*x.2.1/2) * lateSoftTensor x.2.2.1 x.2.2.2 i j) :=
    lateSoft_compact_bound (((contDiff_const.mul contDiff_snd.fst).div_const 2).mul
      ((lateSoft_tensor_smooth i j).comp contDiff_snd))
  unfold lateSoftRegular
  simpa only [div_eq_mul_inv] using
    lateOrdinary_real_mul (lateOrdinary_real_mul
      (lateSoft_step_bound (lateOrdinary_real_mul hGap hinvη)) hNum) hinvGap

private theorem lateSoft_sum_bound {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    [PartialOrder α] [AddLeftMono α] (f : ι → α) (hf : ∀ j, 0 ≤ f j) (i : ι) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)

/-- The cone-cut nominal tensor has a polynomially bounded Cartesian first jet
on the positive-mass unit-axis domain. -/
theorem late_soft_cone_jet (c : Constants) :
    ∃ b : ℕ, ∃ C ≥ (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) 1, ∀ m ∈ Icc δ 1, ∀ n l : Space3,
      ‖n‖ = 1 → ‖l‖ = 1 → ∀ η ∈ Icc δ 1, ∀ i j, ∃ f : ℝ × Space3 × Space3 → ℝ,
        (∀ᶠ z in 𝓝 (m,n,l), 0 < z.1 → ‖z.2.1‖ = 1 → ‖z.2.2‖ = 1 →
          f z = lateSoftCone c η i j z) ∧ ContDiffAt ℝ 1 f (m,n,l) ∧
        ‖f (m,n,l)‖ ≤ C/δ^b ∧ ‖fderiv ℝ f (m,n,l)‖ ≤ C/δ^b := by
  have h (ij : Axis × Axis) := lateSoft_regular_bound c ij.1 ij.2
  simp only [LateOrdinaryRealBound] at h
  choose b C hC h using h
  let N := ∑ ij, b ij
  let K := ∑ ij, C ij
  have hK : 0 ≤ K := Finset.sum_nonneg fun ij _ => hC ij
  refine ⟨N, K, hK, fun δ hδ m hm n l hn hl η hη i j => ?_⟩
  let z : SoftPoint := (m,n,l)
  have hm₀ : 0 < m := hδ.1.trans_le hm.1
  have hη₀ : 0 < η := hδ.1.trans_le hη.1
  by_cases hCone : η ≤ lateSoftGap z
  · let x : SoftData := (η,z)
    have hx : LateSoftDomain δ x := by
      refine ⟨?_, hη.1, hη.1.trans hCone⟩
      change ‖(η,(m,n,l))‖ ≤ 1
      simp only [Prod.norm_def, Real.norm_of_nonneg hm₀.le, Real.norm_of_nonneg hη₀.le,
        hn, hl, max_self]
      exact max_le hη.2 (max_le hm.2 le_rfl)
    obtain ⟨hs, hv, hd⟩ := h (i,j) δ hδ x hx
    let J (y : SoftPoint) : SoftData := (η,y)
    have hJ : ContDiffAt ℝ 1 J z := contDiffAt_const.prodMk contDiffAt_id
    have hLip : LipschitzWith 1 J := LipschitzWith.of_dist_le_mul fun a b => by
      simp [J, Prod.dist_eq]
    have hJ' : ‖fderiv ℝ J z‖ ≤ 1 := by
      simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hLip
    have hB : C (i,j)/δ^(b (i,j)) ≤ K/δ^N :=
      (lateTree_enlarge hδ (hC (i,j)) (lateSoft_sum_bound b (fun ij => Nat.zero_le (b ij)) (i,j))).trans
        (div_le_div_of_nonneg_right (lateSoft_sum_bound C hC (i,j)) (pow_nonneg hδ.1.le _))
    refine ⟨fun y => lateSoftRegular c i j (J y), ?_, hs.fun_comp z hJ, hv.trans hB, ?_⟩
    · have hh : ∀ᶠ y in 𝓝 z, 0 < lateSoftGap y :=
        (lateSoft_gap_smooth.continuous.continuousAt).eventually
          (Ioi_mem_nhds (hη₀.trans_le hCone))
      filter_upwards [hh] with y hy
      intro hM hN hL
      have he := lateSoft_sum_rest c hM y.2.1 y.2.2 hN hL i j hy
      rw [lateSoftCone, he]
      simp only [lateSoftRegular, J, lateSoftGap, div_eq_mul_inv, mul_assoc]
    · exact (lateTree_comp_bound (hs.differentiableAt (by norm_num))
        (hJ.differentiableAt (by norm_num)) hd hJ').trans hB
  · have hNear : ∀ᶠ y in 𝓝 z, lateSoftGap y < η :=
      (lateSoft_gap_smooth.continuous.continuousAt).eventually (Iio_mem_nhds (lt_of_not_ge hCone))
    have hB : 0 ≤ K/δ^N := div_nonneg hK (pow_nonneg hδ.1.le _)
    refine ⟨fun _ => 0, ?_, contDiffAt_const, ?_, ?_⟩
    · filter_upwards [hNear] with y hy
      intro _ _ _
      change (0 : ℝ) = step (lateSoftGap y / η) * _
      rw [step_zero _ ((div_le_one hη₀).mpr hy.le), zero_mul]
    · simpa only [norm_zero] using hB
    · simpa only [fderiv_const_apply, norm_zero] using hB

end QG.Scalar.Scattering
