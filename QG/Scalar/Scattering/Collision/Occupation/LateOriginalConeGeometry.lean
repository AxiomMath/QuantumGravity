import QG.Scalar.Scattering.LateTime.Groups.LateAddedJet
import QG.Scalar.Scattering.LateTime.Groups.LateOriginalConeAngular
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

/-! Bounds for the nominal rest axes and their Cartesian first derivatives. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private lateTree_compact_jet lateTree_enlarge from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private rest_dilate unitDirection_dilate from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

private def OriginalBound {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℝ → X → Prop) (f : X → E) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, S δ z →
    ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ C/δ^b ∧ ‖fderiv ℝ f z‖ ≤ C/δ^b

section JetBounds
variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem original_comp_norm {f : Y → E} {g : X → Y} {z : X} {A B : ℝ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z)
    (hA : ‖fderiv ℝ f (g z)‖ ≤ A) (hB : ‖fderiv ℝ g z‖ ≤ B) :
    ‖fderiv ℝ (fun y => f (g y)) z‖ ≤ A*B := by
  change ‖fderiv ℝ (f ∘ g) z‖ ≤ _
  rw [(hf.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

private theorem original_bound_restrict {S T : ℝ → X → Prop} {f : X → E}
    (hf : OriginalBound S f) (h : ∀ δ x, T δ x → S δ x) : OriginalBound T f := by
  obtain ⟨b,C,hC,hf⟩ := hf
  exact ⟨b,C,hC,fun δ hδ z hz => hf δ hδ z (h δ z hz)⟩

private theorem original_bound_comp {S : ℝ → X → Prop} {T : ℝ → Y → Prop}
    {f : Y → E} {g : X → Y} (hf : OriginalBound T f) (hg : OriginalBound S g)
    (h : ∀ δ z, S δ z → T δ (g z)) : OriginalBound S (fun x => f (g x)) := by
  obtain ⟨b,B,hB,hf⟩ := hf
  obtain ⟨d,D,hD,hg⟩ := hg
  refine ⟨b+d, max B (B*D), hB.trans (le_max_left _ _), fun δ hδ z hz => ?_⟩
  obtain ⟨hsf,hvf,hdf⟩ := hf δ hδ (g z) (h δ z hz)
  obtain ⟨hsg,_,hdg⟩ := hg δ hδ z hz
  refine ⟨hsf.fun_comp z hsg, ?_, ?_⟩
  · exact (hvf.trans (lateTree_enlarge hδ hB (Nat.le_add_right b d))).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hδ.1.le _))
  · calc
      _ ≤ (B/δ^b) * (D/δ^d) := original_comp_norm
        (hsf.differentiableAt (by norm_num)) (hsg.differentiableAt (by norm_num)) hdf hdg
      _ = B*D/δ^(b+d) := by rw [div_mul_div_comm, pow_add]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le _)

private theorem original_bound_prod {S : ℝ → X → Prop} {f : X → Y} {g : X → E}
    (hf : OriginalBound S f) (hg : OriginalBound S g) :
    OriginalBound S (fun x => (f x,g x)) := by
  obtain ⟨b,B,hB,hf⟩ := hf
  obtain ⟨d,D,hD,hg⟩ := hg
  refine ⟨max b d, max B D, hB.trans (le_max_left _ _), fun δ hδ z hz => ?_⟩
  obtain ⟨hsf,hvf,hdf⟩ := hf δ hδ z hz
  obtain ⟨hsg,hvg,hdg⟩ := hg δ hδ z hz
  have hf' := (lateTree_enlarge hδ hB (le_max_left b d)).trans
    (div_le_div_of_nonneg_right (le_max_left B D) (pow_nonneg hδ.1.le _))
  have hg' := (lateTree_enlarge hδ hD (le_max_right b d)).trans
    (div_le_div_of_nonneg_right (le_max_right B D) (pow_nonneg hδ.1.le _))
  refine ⟨hsf.prodMk hsg, max_le (hvf.trans hf') (hvg.trans hg'), ?_⟩
  rw [(hsf.differentiableAt (by norm_num)).fderiv_prodMk (hsg.differentiableAt (by norm_num)),
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le (hdf.trans hf') (hdg.trans hg')

private theorem original_bound_smul {S : ℝ → X → Prop} {f : X → ℝ} {g : X → E}
    (hf : OriginalBound S f) (hg : OriginalBound S g) :
    OriginalBound S (fun x => f x • g x) := by
  obtain ⟨b,B,hB,hf⟩ := hf
  obtain ⟨d,D,hD,hg⟩ := hg
  refine ⟨b+d, B*D+B*D, by positivity, fun δ hδ z hz => ?_⟩
  obtain ⟨hsf,hvf,hdf⟩ := hf δ hδ z hz
  obtain ⟨hsg,hvg,hdg⟩ := hg δ hδ z hz
  have hBD : (B/δ^b) * (D/δ^d) = B*D/δ^(b+d) := by rw [div_mul_div_comm, pow_add]
  have hBδ := div_nonneg hB (pow_nonneg hδ.1.le b)
  refine ⟨hsf.smul hsg, ?_, ?_⟩
  · rw [norm_smul, add_div]
    exact ((mul_le_mul hvf hvg (norm_nonneg _) hBδ).trans_eq hBD).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hB hD) (pow_nonneg hδ.1.le _)))
  · rw [fderiv_fun_smul (hsf.differentiableAt (by norm_num)) (hsg.differentiableAt (by norm_num)),
      add_div]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add
      ((mul_le_mul hvf hdg (norm_nonneg _) hBδ).trans_eq hBD)
      ((mul_le_mul hdf hvg (norm_nonneg _) hBδ).trans_eq hBD)

private theorem original_bound_compact [FiniteDimensional ℝ X] {f : X → E} {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    OriginalBound (fun _ z => z ∈ K) f := by
  obtain ⟨C,hC,h⟩ := lateTree_compact_jet hK hU hKU hf
  refine ⟨0,C,hC,fun δ _ z hz => ?_⟩
  simpa only [pow_zero, div_one] using
    And.intro ((hf z (hKU hz)).contDiffAt (hU.mem_nhds (hKU hz))) (h z hz)

end JetBounds

private abbrev RecoilData := ℝ × Space3 × Space3
private def recoilScale (x : RecoilData) : ℝ := Real.sqrt (1-2*x.1)
private def recoilDen (x : RecoilData) : ℝ := 1-x.1+recoilScale x
private def recoilRaw (x : RecoilData) : Space3 :=
  x.2.2 + ((1+⟪x.2.1,x.2.2⟫_ℝ/recoilDen x)/recoilScale x) • x.2.1
private def recoilUnit (x : RecoilData) : Space3 := unitDirection (recoilRaw x)

private def recoilCompact : Set RecoilData :=
  Icc 0 (1/8) ×ˢ Metric.closedBall 0 (1/8) ×ˢ Metric.sphere 0 1

private theorem recoil_raw_continuousAt {x : RecoilData} (h : x.1 < 1/4) :
    ContDiffAt ℝ 1 recoilRaw x := by
  have harg : ContDiff ℝ 1 (fun x : RecoilData => 1-2*x.1) := by fun_prop
  have hr : 0 < 1-2*x.1 := by linarith
  have hs := Real.sqrt_pos.mpr hr
  have ht : 0 < recoilDen x := by unfold recoilDen recoilScale; linarith
  have hs' : ContDiffAt ℝ 1 recoilScale x := harg.contDiffAt.sqrt hr.ne'
  have ht' : ContDiffAt ℝ 1 recoilDen x :=
    (contDiffAt_const.sub contDiffAt_fst).add hs'
  have hu : ContDiffAt ℝ 1 (fun y : RecoilData => y.2.1) x := contDiffAt_snd.fst
  have hv : ContDiffAt ℝ 1 (fun y : RecoilData => y.2.2) x := contDiffAt_snd.snd
  exact hv.add (((contDiffAt_const.add ((hu.inner ℝ hv).div ht' ht.ne')).div hs' hs.ne').smul hu)

private theorem recoil_raw_ne_zero {x : RecoilData} (hx : x ∈ recoilCompact) : recoilRaw x ≠ 0 := by
  obtain ⟨hρ, hu, hv⟩ := hx
  have hu' : ‖x.2.1‖ ≤ 1/8 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have hv' : ‖x.2.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv
  have hs : 1/2 ≤ recoilScale x := by
    apply (Real.le_sqrt (by norm_num) (by linarith only [hρ.2])).mpr
    nlinarith only [hρ.2]
  have hd : 1 ≤ recoilDen x := by unfold recoilDen; linarith only [hρ.2, hs]
  have hd₀ : 0 < recoilDen x := zero_lt_one.trans_le hd
  have hs₀ : 0 < recoilScale x := (by norm_num : (0 : ℝ) < 1/2).trans_le hs
  let r := (1+⟪x.2.1,x.2.2⟫_ℝ/recoilDen x)/recoilScale x
  have hInner : |⟪x.2.1,x.2.2⟫_ℝ| ≤ 1/8 := by
    simpa only [hv', mul_one] using (abs_real_inner_le_norm x.2.1 x.2.2).trans
      (mul_le_mul_of_nonneg_right hu' (norm_nonneg x.2.2))
  have hRatio : |⟪x.2.1,x.2.2⟫_ℝ/recoilDen x| ≤ 1/8 := by
    rw [abs_div, abs_of_pos hd₀]
    exact hInner.trans' (div_le_self (abs_nonneg _) hd)
  have hr : |r| ≤ 4 := by
    dsimp only [r]
    rw [abs_div, abs_of_pos hs₀]
    apply (div_le_iff₀ hs₀).mpr
    exact (abs_add_le _ _).trans (by norm_num; linarith only [hRatio, hs])
  have hsmall : ‖r • x.2.1‖ ≤ 1/2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hr hu' (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  intro hz
  change x.2.2 + r • x.2.1 = 0 at hz
  have hneg := add_eq_zero_iff_eq_neg.mp hz
  have hNorm := congrArg norm hneg
  rw [hv', norm_neg] at hNorm
  linarith only [hNorm, hsmall]

private theorem recoil_unit_bound :
    OriginalBound (fun _ x => x ∈ recoilCompact) recoilUnit := by
  let U : Set RecoilData := {x | x.1 < 1/4 ∧ recoilRaw x ≠ 0}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hρ : Continuous (fun y : RecoilData => y.1) := continuous_fst
    exact Filter.inter_mem
      (hρ.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx.1))
      ((recoil_raw_continuousAt hx.1).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hx.2))
  apply original_bound_compact
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))) hU
  · intro x hx
    have hρ : x.1 ≤ 1/8 := hx.1.2
    exact ⟨by linarith only [hρ], recoil_raw_ne_zero hx⟩
  · intro x hx
    have hraw := recoil_raw_continuousAt hx.1
    exact (((hraw.norm ℝ hx.2).inv (norm_ne_zero_iff.mpr hx.2)).smul hraw).contDiffWithinAt

private theorem recoil_unit_eq {m : ℝ} (hm : 0 < m) (k w : Space3) (hw : w ≠ 0) :
    recoilUnit (‖k‖/m, m⁻¹ • k, unitDirection w) =
      unitDirection (rest ((m,0)-nullVec k) (nullVec w)).2 := by
  let ρ := ‖k‖/m
  let u := m⁻¹ • k
  let a := unitDirection w
  let s := Real.sqrt (1-2*ρ)
  have hu : ‖u‖ = ρ := by
    simp only [u, ρ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), div_eq_mul_inv,
      mul_comm]
  have hm' : invariantMass (1-ρ,u) = s := by
    unfold invariantMass s
    congr 1
    simp only [minkowski, real_inner_self_eq_norm_sq, hu]
    ring
  have hP : (m,0)-nullVec k = m • ((1-ρ,-u) : Four) := by
    apply Prod.ext
    · change m - ‖k‖ = m * (1-ρ)
      dsimp only [ρ]
      field_simp
    · change 0-k = m • -u
      rw [zero_sub, smul_neg, show m • u = k by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]]
  have hrest (Q : Four) (P : Four) : rest (m • P) Q = rest P Q := by
    have he := rest_dilate hm P (m⁻¹ • Q)
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul] at he
    unfold rest at he
    rw [boostTo_smul, smul_smul, mul_inv_cancel₀ hm.ne', one_smul] at he
    exact he
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hQ : nullVec w = ‖w‖ • ((1,a) : Four) := by
    apply Prod.ext
    · simp [nullVec]
    · change w = ‖w‖ • a
      simp only [a, unitDirection, smul_smul, mul_inv_cancel₀ hw'.ne', one_smul]
  rw [hP, hrest, hQ]
  change recoilUnit (ρ,u,a) = unitDirection (boostTo (1-ρ,-(-u)) (‖w‖ • ((1,a) : Four))).2
  rw [neg_neg, boostTo_smul, Prod.smul_snd, unitDirection_dilate hw']
  unfold recoilUnit recoilRaw recoilDen recoilScale boostTo
  rw [hm']

end QG.Scalar.Scattering
