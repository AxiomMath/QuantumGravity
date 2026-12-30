import QG.Scalar.Fields.Slices.ADMWaitSupport
import QG.Scalar.Fields.Slices.ADMCompactGradientConstraint

/-! A signed rough support bound for local wave energies on a closed slab. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel

set_option maxHeartbeats 1400000
open QG.Scalar.Geometry.ADM (d4_space)
open private reflectADML_d4_time reflectADML_d4_space from QG.Scalar.Fields.Slices.ADMCompactGradientConstraint

/-- Energy vanishes outside the initial spatial radius plus the absolute
propagation speed times the elapsed time. The energy and flux need only
be smooth on an open extension of the closed slab. -/
theorem waveEnergy_zero_outside_ball_forward {E : Function4} {F : Axis → Function4}
    {lo a b hi L R C : ℝ} (hla : lo < a) (hbh : b < hi) (hL : 0 < L)
    (hE : ContDiffOn ℝ 1 E (Ioo lo hi ×ˢ univ))
    (hF : ∀ k, ContDiffOn ℝ 1 (F k) (Ioo lo hi ×ˢ univ))
    (hn : ∀ q : Four, q.1 ∈ Icc a b → 0 ≤ E q)
    (h₀ : ∀ x : Space3, R < ‖x‖ → E (a,x) = 0)
    (hbulk : ∀ q : Four, q.1 ∈ Icc a b → R < ‖q.2‖ →
      d4 E 0 q + ∑ k, d4 (F k) k.succ q ≤ C * E q)
    (hflux : ∀ q : Four, q.1 ∈ Icc a b → ∀ n : Space3,
      -(∑ k, ⟪n, axis k⟫_ℝ * F k q) ≤ L * ‖n‖ * E q)
    {p : Four} (hp : p.1 ∈ Icc a b) (hx : R + L * (p.1 - a) < ‖p.2‖) : E p = 0 := by
  obtain ⟨θ,hθ,hθr,hθe⟩ := exists_smooth_strip_parameter hla (hp.1.trans hp.2) hbh
  let P (q : Four) : Four := (θ q.1,q.2)
  have hP : ContDiff ℝ 1 P := ((hθ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).prodMk contDiff_snd
  have hPr : MapsTo P univ (Ioo lo hi ×ˢ (univ : Set Space3)) :=
    fun q _ => ⟨hθr q.1,mem_univ _⟩
  have hPe (q : Four) (hq : q.1 ∈ Icc a b) : P =ᶠ[𝓝 q] id := by
    have h := (hθe q.1 hq).comp_tendsto (continuous_fst.continuousAt (x := q))
    exact h.mono fun y hy => Prod.ext hy rfl
  have hPid (q : Four) (hq : q.1 ∈ Icc a b) : P q = q := (hPe q hq).eq_of_nhds
  let E' := E ∘ P
  let F' (k : Axis) := F k ∘ P
  have hE' : ContDiff ℝ 1 E' := contDiffOn_univ.mp (hE.comp hP.contDiffOn hPr)
  have hF' (k : Axis) : ContDiff ℝ 1 (F' k) := contDiffOn_univ.mp ((hF k).comp hP.contDiffOn hPr)
  have hEq (q : Four) (hq : q.1 ∈ Icc a b) : E' q = E q := congrArg E (hPid q hq)
  have hFq (k : Axis) (q : Four) (hq : q.1 ∈ Icc a b) : F' k q = F k q := congrArg (F k) (hPid q hq)
  have hdEq (q : Four) (hq : q.1 ∈ Icc a b) :
      d4 E' 0 q = d4 E 0 q := by
    unfold d4
    simpa only [Function.comp_id] using
      congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 0)) ((hPe q hq).fun_comp E).fderiv_eq
  have hdFq (k : Axis) (q : Four) (hq : q.1 ∈ Icc a b) :
      d4 (F' k) k.succ q = d4 (F k) k.succ q := by
    unfold d4
    simpa only [Function.comp_id] using
      congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 k.succ)) ((hPe q hq).fun_comp (F k)).fderiv_eq
  let T : Space3 →L[ℝ] Space3 := L⁻¹ • ContinuousLinearMap.id ℝ Space3
  let δ := (‖p.2‖ - R - L * (p.1 - a)) / (2 * L)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hδb : L * δ + (R + L * (p.1-a)) < ‖p.2‖ := by
    have hδid : (2 * L) * δ = ‖p.2‖ - R - L * (p.1-a) := by
      unfold δ
      field_simp [hL.ne']
    linarith only [hδid, hx]
  have hT (u : Space3) : ‖T u‖ = L⁻¹ * ‖u‖ := by
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL)]
  have hSpatial {s : ℝ} (hs : s ∈ Icc a p.1) {x : Space3}
      (h : ‖waveEllipsoidOffset T 0 p.2 p.1 (s,x)‖ < δ + (p.1-s)) : R < ‖x‖ := by
    simp only [waveEllipsoidOffset, smul_zero, add_zero, hT] at h
    have hb : ‖x - p.2‖ < L * (δ + (p.1-s)) :=
      (inv_mul_lt_iff₀ hL).mp h
    have ht : L * (p.1-s) ≤ L * (p.1-a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 _) hL.le
    have hu := norm_le_insert' p.2 x
    rw [norm_sub_rev p.2 x] at hu
    nlinarith only [hb, ht, hu, hδb]
  have hSub : Icc a p.1 ⊆ Icc a b := Icc_subset_Icc_right hp.2
  have hfin := wave_energy_vanishes_in_ellipsoid T (0 : Space3) p.2
    (C := C) (δ := δ) (κ := L⁻¹) hp.1 hδ (inv_pos.mpr hL)
    (fun u => (hT u).ge) hE' hF'
    (fun t ht x => by rw [hEq _ (hSub ht)]; exact hn _ (hSub ht))
    (fun x h => by rw [hEq _ ⟨le_rfl,hp.1.trans hp.2⟩]; exact h₀ x (hSpatial ⟨le_rfl,hp.1⟩ h))
    (fun t ht x h => by
      have hs := Ico_subset_Icc_self ht
      have hs' := hSub hs
      have he (k : Axis) : partialD (fun y => F' k (t,y)) k x = d4 (F' k) k.succ (t,x) :=
        (d4_space ((hF' k).differentiable one_ne_zero (t,x)) k).symm
      simp only [he, hdEq (t,x) hs', hdFq _ (t,x) hs', hEq (t,x) hs']
      exact hbulk _ hs' (hSpatial hs h))
    (fun t ht x _ => by
      have hs' := hSub (Ico_subset_Icc_self ht)
      intro n
      simp only [map_zero, inner_zero_right, zero_mul, zero_sub, hFq _ (t,x) hs', hEq (t,x) hs']
      simp only [T, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right]
      have hN := hflux (t,x) hs' n
      have he : (∑ k, (L⁻¹ * ⟪n, axis k⟫_ℝ) * F k (t,x)) =
          L⁻¹ * ∑ k, ⟪n, axis k⟫_ℝ * F k (t,x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [he, ← mul_neg]
      apply (inv_mul_le_iff₀ hL).mpr
      simpa only [mul_assoc] using hN)
    p.1 ⟨hp.1,le_rfl⟩ p.2 (by simpa [waveEllipsoidOffset] using hδ)
  exact (hEq p hp).symm.trans hfin

/-- The rough support bound applies on either time orientation on the same
fixed spatial ball and with the same constant speed. -/
theorem waveEnergy_zero_outside_ball {E : Function4} {F : Axis → Function4}
    {lo a b hi L R C : ℝ} (forward : Bool) (hla : lo < a) (hbh : b < hi) (hL : 0 < L)
    (hE : ContDiffOn ℝ 1 E (Ioo lo hi ×ˢ univ))
    (hF : ∀ k, ContDiffOn ℝ 1 (F k) (Ioo lo hi ×ˢ univ))
    (hn : ∀ q : Four, q.1 ∈ Icc a b → 0 ≤ E q)
    (h₀ : ∀ x : Space3, R < ‖x‖ → E ((if forward then a else b),x) = 0)
    (hbulk : ∀ q : Four, q.1 ∈ Icc a b → R < ‖q.2‖ →
      (if forward then 1 else -1 : ℝ) * (d4 E 0 q + ∑ k, d4 (F k) k.succ q) ≤ C * E q)
    (hflux : ∀ q : Four, q.1 ∈ Icc a b → ∀ n : Space3,
      |∑ k, ⟪n, axis k⟫_ℝ * F k q| ≤ L * ‖n‖ * E q)
    {p : Four} (hp : p.1 ∈ Icc a b)
    (hx : R + L * (if forward then p.1 - a else b - p.1) < ‖p.2‖) : E p = 0 := by
  cases forward
  · let Q := reflectADML
    let E' := E ∘ Q
    let F' (k : Axis) := -(F k ∘ Q)
    have hMap : MapsTo Q (Ioo (-hi) (-lo) ×ˢ (univ : Set Space3)) (Ioo lo hi ×ˢ univ) := by
      intro q hq
      change ⟨-q.1,q.2⟩ ∈ Ioo lo hi ×ˢ (univ : Set Space3)
      exact ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, mem_univ _⟩
    have ht (q : Four) (hq : q.1 ∈ Icc (-b) (-a)) : (Q q).1 ∈ Icc a b := by
      change -q.1 ∈ Icc a b
      exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hs (q : Four) (hq : q.1 ∈ Icc (-b) (-a)) :
        Q q ∈ Ioo lo hi ×ˢ (univ : Set Space3) :=
      ⟨⟨hla.trans_le (ht q hq).1,(ht q hq).2.trans_lt hbh⟩,mem_univ _⟩
    have hQ : ContDiff ℝ 1 Q := reflectADML.contDiff
    have hE' := hE.comp hQ.contDiffOn hMap
    have hF' (k : Axis) : ContDiffOn ℝ 1 (F' k) (Ioo (-hi) (-lo) ×ˢ univ) :=
      ((hF k).comp hQ.contDiffOn hMap).neg
    have hp' : (Q p).1 ∈ Icc (-b) (-a) := by
      change -p.1 ∈ Icc (-b) (-a)
      exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hO : IsOpen (Ioo lo hi ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
    have hB (q : Four) (hq : q.1 ∈ Icc (-b) (-a)) (hqR : R < ‖q.2‖) :
        d4 E' 0 q + ∑ k, d4 (F' k) k.succ q ≤ C * E' q := by
      have hEt : d4 E' 0 q = -d4 E 0 (Q q) :=
        reflectADML_d4_time ((hE.contDiffAt (hO.mem_nhds (hs q hq))).differentiableAt one_ne_zero)
      have hFx (k : Axis) : d4 (F' k) k.succ q = -d4 (F k) k.succ (Q q) := by
        change d4 (-(F k ∘ Q)) k.succ q = _
        have he : d4 (-(F k ∘ Q)) k.succ q = -d4 (F k ∘ Q) k.succ q := by
          unfold d4
          rw [fderiv_neg, neg_apply]
        rw [he, reflectADML_d4_space
          (((hF k).contDiffAt (hO.mem_nhds (hs q hq))).differentiableAt one_ne_zero)]
      have h := hbulk (Q q) (ht q hq) hqR
      simp only [Bool.false_eq_true, ite_false, neg_one_mul, neg_add_rev] at h
      simp only [hEt, hFx, Finset.sum_neg_distrib, E', Function.comp_apply]
      linarith only [h]
    have he := waveEnergy_zero_outside_ball_forward (E := E') (F := F')
      (by linarith : -hi < -b) (by linarith : -a < -lo) hL hE' hF'
      (fun q hq => hn (Q q) (ht q hq))
      (fun x hx' => by simpa [E', Q, reflectADML_apply] using h₀ x hx')
      hB (fun q hq n => by
        change -(∑ k, ⟪n, axis k⟫_ℝ * -F k (Q q)) ≤ _
        simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
        exact (le_abs_self _).trans (hflux (Q q) (ht q hq) n)) hp' (by
          change R + L * (-p.1 - -b) < ‖p.2‖
          simpa only [Bool.false_eq_true, ite_false, sub_neg_eq_add, add_comm (-p.1), ← sub_eq_add_neg] using hx)
    simpa [E', Q, reflectADML_apply] using he
  · exact waveEnergy_zero_outside_ball_forward hla hbh hL hE hF hn h₀
      (fun q hq hR => by simpa using hbulk q hq hR)
      (fun q hq n => (neg_le_abs _).trans (hflux q hq n)) hp hx


end QG.Scalar.Fields
