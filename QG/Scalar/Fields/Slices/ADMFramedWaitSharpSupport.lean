import QG.Scalar.Fields.Slices.ADMFramedReducedEinsteinSolve
import QG.Scalar.Fields.Slices.Source
import QG.Scalar.Fields.Slices.ADMFramedPropagation
import QG.Scalar.Fields.Slices.ADMWaitSupport

/-! Sharp support of compactly carried framed solutions on a signed slab. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (d4_space)

private theorem sharpSupport_d4_eq {f g : Function4} {p : Four} (h : f =ᶠ[𝓝 p] g) (k : Index) :
    d4 f k p = d4 g k p := by
  unfold d4
  rw [h.fderiv_eq]

namespace ADMCompactExtension

/-- An exact framed solve on a compact extension has physical causal support
whenever its state vanishes locally on the exterior of the target. -/
theorem framed_reaches_on_wait {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K H : Set Four}
    (A : ADMCompactExtension (fun q => (waitSpatialMetric e d i q)⁻¹) (waitLapse e d i)
      (fun q j => waitShift e d i q j) H)
    {lo a b top L : ℝ} (forward : Bool) (hla : lo < a) (hbt : b < top)
    (hK : IsClosed K) (hI : Icc a b ⊆ interior d i)
    (hgeom : NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
      (waitLapse e d i) (waitShift e d i) (Icc a b) L)
    {f : ι → Function4} {C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4}
    (hC : ∀ j k, Continuous (C j k)) (hCK : ∀ j k, HasCompactSupport (C j k))
    {z : ι → Four → ADMWaveSlot → ℝ}
    (hz : ∀ j k, ContDiffOn ℝ ∞ (fun q => z j q k) (Ioo lo top ×ˢ univ))
    (he : ∀ q ∈ Ioo lo top ×ˢ (univ : Set Space3), A.FramedCoupledEquation f C z q)
    (hforce : ∀ q ∉ K, ∀ j, f j q = 0)
    (hzero : ∀ y : Space3, ∀ j, z j ((if forward then a else b), y) = 0)
    (hout : ∀ q : Four, q.1 ∈ Icc a b → q ∉ H → ∀ᶠ r in 𝓝 q, ∀ j, z j r = 0)
    {p : Four} (hp : p.1 ∈ Icc a b) (hpz : (fun j => z j p) ≠ 0) :
    ∃ q ∈ K, if forward then Reaches (Canonical.waitMetric e d i) (interior d i) q p
      else Reaches (Canonical.waitMetric e d i) (interior d i) p q := by
  classical
  obtain ⟨θ, hθ, hθrange, hθid⟩ := exists_smooth_strip_parameter hla (hp.1.trans hp.2) hbt
  let S : Set Four := Ioo lo top ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hsub (q : Four) (hq : q.1 ∈ Icc a b) : q ∈ S :=
    ⟨⟨hla.trans_le hq.1, hq.2.trans_lt hbt⟩, mem_univ _⟩
  let R (q : Four) : Four := (θ q.1, q.2)
  have hR : ContDiff ℝ 1 R :=
    ((hθ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).prodMk contDiff_snd
  have hRrange : MapsTo R univ S := fun q _ => ⟨hθrange q.1, mem_univ _⟩
  have hReq (q : Four) (hq : q.1 ∈ Icc a b) : R =ᶠ[𝓝 q] id :=
    ((hθid q.1 hq).comp_tendsto (continuous_fst.continuousAt (x := q))).mono
      fun r hr => Prod.ext hr rfl
  let U₀ (q : Four) (j : ι) := admUnframeState (A.frame q) (z j q)
  let U : Four → ι → ADMFirstOrderState := U₀ ∘ R
  have hU₀zero (q : Four) (hq : ∀ j, z j q = 0) : U₀ q = 0 := by
    funext j
    have hg : (fun k : Axis => z j q (some (some k))) = 0 := by rw [hq j]; rfl
    change (z j q (some none), (A.frame q)⁻¹ *ᵥ (fun k => z j q (some (some k))), z j q none) = _
    rw [hg, mulVec_zero, hq j]
    rfl
  have hU₀ : ContDiffOn ℝ 1 U₀ S := by
    apply contDiffOn_pi.mpr
    intro j
    have hs (k : Axis) : ContDiffOn ℝ 1 (fun q => (U₀ q j).2.1 k) S := by
      change ContDiffOn ℝ 1 (fun q => ∑ l, (A.frame q)⁻¹ k l * z j q (some (some l))) S
      exact ContDiffOn.sum fun l _ => ((A.frameInverse_smooth k l).contDiffOn.of_le (by simp)).mul
        ((hz j _).of_le (by simp))
    exact ((hz j _).of_le (by simp)).prodMk
      ((contDiffOn_pi.mpr hs).prodMk ((hz j _).of_le (by simp)))
  have hU : ContDiff ℝ 1 U := contDiffOn_univ.mp (hU₀.comp hR.contDiffOn hRrange)
  have hUG (q : Four) (hq : q.1 ∈ Icc a b) : U =ᶠ[𝓝 q] U₀ :=
    (hReq q hq).fun_comp U₀
  have hUzero (y : Space3) : U ((if forward then a else b), y) = 0 := by
    have hdate : (if forward then a else b) ∈ Icc a b := by
      cases forward
      · exact ⟨hp.1.trans hp.2, le_rfl⟩
      · exact ⟨le_rfl, hp.1.trans hp.2⟩
    rw [(hUG _ hdate).self_of_nhds]
    exact hU₀zero _ (hzero y)
  have hzU (q : Four) (j : ι) (k : ADMWaveSlot) :
      admFrameState (A.frame q) (U₀ q j) k = z j q k :=
    congrFun (admFrameState_unframe (isUnit_iff_ne_zero.mpr (A.frame_det_pos q).ne') _) k
  have hpU : U p ≠ 0 := by
    intro hn
    apply hpz
    rw [(hUG p hp).self_of_nhds] at hn
    funext j k
    rw [← hzU p j k, congrFun hn j]
    rcases k with _ | (_ | k) <;> simp [admFrameState, mulVec, dotProduct]
  let v (q : Four) (j : ι × ADMWaveSlot) := z j.1 q j.2
  let E : Function4 := fun q => admWaveSystemEnergy (waitSpatialMetric e d i q) (U q)
  let F (k : Axis) (q : Four) := admWaveSystemFlux (waitSpatialMetric e d i q)
    (waitLapse e d i q) (waitShift e d i q) (U q) k
  let Z := framedWaveEnergy v
  let P := framedWaveFlux A.coupledPrincipal v
  let B := A.coupledLower C
  let Q (q : Four) (j k : ι) := ∑ l : ADMWaveSlot, ∑ m : ADMWaveSlot,
    framedWaveBulk A.coupledPrincipal B q (j,l) (k,m) * (v q (j,l) * v q (k,m))
  obtain ⟨M, hM, hB⟩ := A.coupledBulk_bounded C hC hCK
  have hG (q : Four) (hq : q.1 ∈ Icc a b) (hH : q ∈ H) :
      (E =ᶠ[𝓝 q] Z) ∧ ∀ k, F k =ᶠ[𝓝 q] P k := by
    obtain ⟨hsp, hN, hV⟩ := A.near q hH
    have hsp' : ∀ᶠ r in 𝓝 q, (A.frame r)ᵀ * A.frame r = (waitSpatialMetric e d i r)⁻¹ :=
      hsp.mono fun r hr => (A.frame_transpose_mul r).trans hr
    constructor
    · filter_upwards [hsp', hUG q hq] with r hr hUr
      have h := framedWaveEnergy_eq_adm hr (U₀ r) r
      simpa only [E, Z, framedWaveEnergy, v, hzU, hUr] using h.symm
    · intro k
      filter_upwards [hsp', hN, hV, hUG q hq] with r hr hNr hVr hUr
      have h := framedWaveFlux_eq_adm hr (A.lapse r) (A.shift r) (U₀ r) r k
      simpa only [F, P, framedWaveFlux, coupledPrincipal, v, hzU, hUr, hNr, hVr] using h.symm
  have hQsum (q : Four) :
      (∑ j, ∑ k, framedWaveBulk A.coupledPrincipal B q j k * (v q j * v q k)) = ∑ j, ∑ k, Q q j k := by
    simp only [Fintype.sum_prod_type, Q]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  refine wait_system_support_of_coupling e hd hi (B := (Fintype.card ADMWaveSlot : ℝ)^2 * M)
    forward hK hI hgeom hU.contDiffOn hUzero hp hpU Q ?_ ?_
  · intro t ht y hy
    have hdate : t ∈ Icc a b := by
      cases forward
      · exact Ioc_subset_Icc_self ht
      · exact Ico_subset_Icc_self ht
    let q : Four := (t,y)
    change d4 E 0 q + (∑ k : Axis, partialD (fun w => F k (t,w)) k y) = ∑ j, ∑ k, Q q j k
    by_cases hH : q ∈ H
    · have hv (j : ι × ADMWaveSlot) : ContDiffAt ℝ 1 (fun r => v r j) q :=
        ((hz j.1 j.2).contDiffAt (hS.mem_nhds (hsub q hdate))).of_le (by simp)
      have hP (k : Axis) : DifferentiableAt ℝ (P k) q := by
        unfold P framedWaveFlux
        exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun l _ =>
          (((hv j).differentiableAt one_ne_zero).mul
            ((A.coupledPrincipal_smooth k j l).differentiable (by simp) q)).mul
              ((hv l).differentiableAt one_ne_zero)
      have hEq (j : ι × ADMWaveSlot) := (he q (hsub q hdate)).entry j
      have hEq' (j : ι × ADMWaveSlot) : d4 (fun r => v r j) 0 q +
          (∑ k : Axis, ∑ l, A.coupledPrincipal k q j l * d4 (fun r => v r l) k.succ q) =
          ∑ l, B q j l * v q l := by
        have hf : admFrameForcing (A.lapse q) (f j.1 q) j.2 = 0 := by
          rw [hforce q hy j.1]
          rcases j.2 with _ | (_ | k) <;> simp [admFrameForcing]
        simpa only [v, B, coupledLower, coupledPrincipal, hf, add_zero, Matrix.of_apply] using hEq j
      have hbal := framedWave_balance (fun j => (hv j).differentiableAt one_ne_zero)
        (fun k j l => (A.coupledPrincipal_smooth k j l).differentiable (by simp) q)
        (fun k => admFrameSystemPrincipal_symm _ _ _ _) hEq'
      obtain ⟨hEG, hFG⟩ := hG q hdate hH
      rw [sharpSupport_d4_eq hEG 0]
      have hFD (k : Axis) : partialD (fun w => F k (t,w)) k y = d4 (P k) k.succ q := by
        rw [← d4_space ((hP k).congr_of_eventuallyEq (hFG k)) k, sharpSupport_d4_eq (hFG k)]
      simp only [hFD]
      exact hbal.trans (hQsum q)
    · have hV : ∀ᶠ r in 𝓝 q, ∀ j, z j r = 0 := hout q hdate hH
      have hUZ : U =ᶠ[𝓝 q] 0 := by
        filter_upwards [hV, hUG q hdate] with r hr hur
        exact hur.trans (hU₀zero r hr)
      have hEZ : E =ᶠ[𝓝 q] 0 := hUZ.mono fun r hr => by
        simp [E, hr, admWaveSystemEnergy, admWaveEnergyPair, admSpatialPair, mulVec, dotProduct]
      have hFZ (k : Axis) : F k =ᶠ[𝓝 q] 0 := hUZ.mono fun r hr => by
        simp [F, hr, admWaveSystemFlux, admWaveFlux, admWaveEnergyPair, admSpatialPair,
          mulVec, dotProduct]
      have hFD (k : Axis) : partialD (fun w => F k (t,w)) k y = 0 := by
        have hg : (fun w : Space3 => F k (t,w)) =ᶠ[𝓝 y] 0 :=
          (hFZ k).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
        unfold partialD
        rw [hg.fderiv_eq]
        simp
      rw [sharpSupport_d4_eq hEZ 0]
      have hVq : ∀ j, z j q = 0 := hV.self_of_nhds
      simp [hFD, Q, v, hVq, d4]
  · intro t ht y _ j k
    have hdate : t ∈ Icc a b := by
      cases forward
      · exact Ioc_subset_Icc_self ht
      · exact Ico_subset_Icc_self ht
    let q : Four := (t,y)
    let E₁ (j : ι) := admWaveEnergyPair (waitSpatialMetric e d i q) (U q j) (U q j)
    change |Q q j k| ≤ ((Fintype.card ADMWaveSlot : ℝ)^2 * M) / 2 * (E₁ j + E₁ k)
    by_cases hH : q ∈ H
    · have hEj (j : ι) : E₁ j = ∑ l : ADMWaveSlot, (v q (j,l))^2 := by
        have hsp := (A.near q hH).1.self_of_nhds
        have hR' := (A.frame_transpose_mul q).trans hsp
        have h := admFrameState_dot hR' (U₀ q j) (U₀ q j)
        simpa only [E₁, (hUG q hdate).self_of_nhds, pow_two, dotProduct, v, hzU] using h.symm
      have hsq (j : ι) (l : ADMWaveSlot) : (v q (j,l))^2 ≤ E₁ j := by
        rw [hEj]
        exact Finset.single_le_sum (fun l _ => sq_nonneg (v q (j,l))) (Finset.mem_univ l)
      have hterm (l m : ADMWaveSlot) :
          |framedWaveBulk A.coupledPrincipal B q (j,l) (k,m) * (v q (j,l) * v q (k,m))| ≤
            M / 2 * (E₁ j + E₁ k) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hB q (j,l) (k,m)) (abs_nonneg _)).trans ?_
        rw [abs_mul]
        have hm := mul_nonneg hM (sq_nonneg (|v q (j,l)| - |v q (k,m)|))
        rw [sub_sq, sq_abs, sq_abs] at hm
        have hj := mul_le_mul_of_nonneg_left (hsq j l) hM
        have hk := mul_le_mul_of_nonneg_left (hsq k m) hM
        nlinarith only [hm, hj, hk]
      unfold Q
      calc
        _ ≤ ∑ l : ADMWaveSlot, ∑ m : ADMWaveSlot,
            |framedWaveBulk A.coupledPrincipal B q (j,l) (k,m) * (v q (j,l) * v q (k,m))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _ : ADMWaveSlot, ∑ _ : ADMWaveSlot, M / 2 * (E₁ j + E₁ k) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => hterm l m
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    · have hVq : ∀ j, z j q = 0 := (hout q hdate hH).self_of_nhds
      have hUq : U q = 0 := by
        exact (hUG q hdate).self_of_nhds.trans (hU₀zero q hVq)
      simp [Q, E₁, v, hVq, hUq, admWaveEnergyPair, admSpatialPair, mulVec, dotProduct]

/-- The metric and scalar readouts of a signed framed reduced solve have support in the
original complete source locus. -/
theorem reducedEinsteinScalar_reaches_on_wait {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) {H : Set Four}
    (A : ADMCompactExtension (fun q => (waitSpatialMetric e d i q)⁻¹) (waitLapse e d i)
      (fun q j => waitShift e d i q j) H)
    {lo a b top L : ℝ} (forward : Bool) (hla : lo < a) (hbt : b < top)
    (hI : Icc a b ⊆ interior d i)
    (hgeom : NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
      (waitLapse e d i) (waitShift e d i) (Icc a b) L)
    (J : Source) {Jcov : Metric4} (hJcov : ∀ q ∉ locus J, Jcov q = 0)
    {φ : Function4} (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    {z : ReducedEinsteinScalarSlot → Four → ADMWaveSlot → ℝ}
    (hz : ∀ j k, ContDiffOn ℝ ∞ (fun q => z j q k) (Ioo lo top ×ˢ univ))
    (he : ∀ q ∈ Ioo lo top ×ˢ (univ : Set Space3),
      A.FramedCoupledEquation (fun j q => reducedSymmetricBoxSource (Jcov q) (J.2 q) j)
        (A.reducedEinsteinScalarCoupling c.gamma φ) z q)
    (hzero : ∀ y : Space3, ∀ j, z j ((if forward then a else b),y) = 0)
    (hout : ∀ q : Four, q.1 ∈ Icc a b → q ∉ H → ∀ᶠ r in 𝓝 q, ∀ j, z j r = 0)
    {p : Four} (hp : p.1 ∈ Icc a b)
    (hpz : (reducedSymmetricMetric (fun j q => z j q none) p, z none p none) ≠ 0) :
    ∃ q ∈ locus J, if forward then Reaches (Canonical.waitMetric e d i) (interior d i) q p
      else Reaches (Canonical.waitMetric e d i) (interior d i) p q := by
  have hC := A.reducedLower_smoothCompact c.gamma hφ hφK reducedSymmetricMetricReadout
    reducedScalarReadout reducedEinsteinScalarLabel
  refine A.framed_reaches_on_wait e hd hi forward hla hbt
    ((isClosed_tsupport J.1).union (isClosed_tsupport J.2)) hI hgeom (fun j k => (hC j k).1.continuous)
    (fun j k => (hC j k).2) hz he ?_ hzero hout hp ?_
  · intro q hq j
    cases j <;> simp [reducedSymmetricBoxSource, hJcov q hq, (source_off_locus hq).2]
  · intro h
    apply hpz
    exact Prod.ext (Matrix.ext fun j k => congrFun (congrFun h (some (symmetricMetricSlot j k))) none)
      (congrFun (congrFun h none) none)

end ADMCompactExtension

end QG.Scalar.Fields
