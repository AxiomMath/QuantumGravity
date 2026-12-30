import QG.Scalar.Fields.Reconstruction.WaveConeCutoff
import QG.Scalar.Fields.Slices.ADMTimeReflection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Two-sided local uniqueness for a smooth energy balance on a spacetime ball. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields

private theorem localizedEnergy_smooth {m : Four} {R : ℝ} (β : ContDiffBump m)
    (hβ : β.rOut < R) {f : Function4} (hf : ContDiffOn ℝ 1 f (ball m R)) :
    ContDiff ℝ 1 (fun p => β p * f p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ ball m R
  · exact β.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hp))
  · have hs : tsupport (β : Function4) ⊆ ball m R := by
      rw [β.tsupport_eq]
      exact closedBall_subset_ball hβ
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (β : Function4)).isOpen_compl.mem_nhds
      (show p ∉ tsupport (β : Function4) from fun h => hp (hs h))] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

private theorem localizedEnergy_germ {m : Four} (β : ContDiffBump m)
    {f : Function4} {p : Four} (hp : p ∈ ball m β.rIn) :
    (fun q => β q * f q) =ᶠ[𝓝 p] f := by
  filter_upwards [isOpen_ball.mem_nhds hp] with q hq
  rw [β.one_of_mem_closedBall (ball_subset_closedBall hq), one_mul]

private theorem localizedEnergy_slice_germ {f g : Function4} {t : ℝ} {x : Space3}
    (h : f =ᶠ[𝓝 (t,x)] g) :
    (fun y => f (t,y)) =ᶠ[𝓝 x] (fun y => g (t,y)) :=
  h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt

/-- Zero data on the marked slice propagate in a small cylinder. The absolute
bulk and flux bounds allow the same cylinder at either time sign. -/
theorem local_wave_energy_unique {E : Function4} {F : Axis → Function4} {y : Space3}
    {R L C : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hE : ContDiffOn ℝ 1 E (ball (0,y) R))
    (hF : ∀ k, ContDiffOn ℝ 1 (F k) (ball (0,y) R))
    (hEn : ∀ p ∈ ball (0,y) R, 0 ≤ E p)
    (hinit : ∀ x ∈ ball y R, E (0,x) = 0)
    (hbulk : ∀ p ∈ ball (0,y) R,
      |d4 E 0 p + ∑ k, partialD (fun z => F k (p.1,z)) k p.2| ≤ C * E p)
    (hflux : ∀ p ∈ ball (0,y) R, ∀ v : Space3,
      |∑ k, ⟪v, axis k⟫_ℝ * F k p| ≤ L * ‖v‖ * E p) :
    ∃ τ > 0, ∃ ρ > 0, ∀ p ∈ Ioo (-τ) τ ×ˢ ball y ρ, E p = 0 := by
  let β : ContDiffBump ((0,y) : Four) := ⟨R/2, 3*R/4, by linarith, by linarith⟩
  let A : Function4 := fun p => β p * E p
  let B (k : Axis) : Function4 := fun p => β p * F k p
  have hβ : β.rOut < R := by change 3*R/4 < R; linarith
  have hA := localizedEnergy_smooth β hβ hE
  have hB (k : Axis) := localizedEnergy_smooth β hβ (hF k)
  have hAn (p : Four) : 0 ≤ A p := by
    by_cases hp : p ∈ ball (0,y) R
    · exact mul_nonneg β.nonneg (hEn p hp)
    · have hd : R ≤ dist p (0,y) := le_of_not_gt hp
      simp [A, β.zero_of_le_dist (hβ.le.trans hd)]
  have hEg (p : Four) (hp : p ∈ ball (0,y) (R/2)) : A =ᶠ[𝓝 p] E :=
    localizedEnergy_germ β hp
  have hFg (k : Axis) (p : Four) (hp : p ∈ ball (0,y) (R/2)) : B k =ᶠ[𝓝 p] F k :=
    localizedEnergy_germ β hp
  have hsmall (p : Four) (hp : p ∈ ball (0,y) (R/2)) : p ∈ ball (0,y) R :=
    ball_subset_ball (by linarith) hp
  have hAbulk (p : Four) (hp : p ∈ ball (0,y) (R/2)) :
      |d4 A 0 p + ∑ k, partialD (fun z => B k (p.1,z)) k p.2| ≤ C * A p := by
    simp only [d4, partialD, (hEg p hp).fderiv_eq, (hEg p hp).eq_of_nhds,
      (localizedEnergy_slice_germ (hFg _ p hp)).fderiv_eq]
    exact hbulk p (hsmall p hp)
  have hAflux (p : Four) (hp : p ∈ ball (0,y) (R/2)) (v : Space3) :
      |∑ k, ⟪v, axis k⟫_ℝ * B k p| ≤ L * ‖v‖ * A p := by
    simp only [(hEg p hp).eq_of_nhds, (hFg _ p hp).eq_of_nhds]
    exact hflux p (hsmall p hp) v
  let T := L⁻¹ • ContinuousLinearMap.id ℝ Space3
  let τ := R / (8*(1+L))
  let ρ := R/8
  let δ := L⁻¹ * ρ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hδ : 0 < δ := mul_pos (inv_pos.mpr hL) hρ
  have hτbound : τ ≤ R/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hLτ : L * τ ≤ R/8 := by
    change L * (R / (8*(1+L))) ≤ R/8
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hT (v : Space3) : ‖T v‖ = L⁻¹ * ‖v‖ := by
    change ‖L⁻¹ • v‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  have hOff (t : ℝ) (x : Space3) : waveEllipsoidOffset T 0 y τ (t,x) = T (x-y) := by
    simp [waveEllipsoidOffset]
  have hinBall (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Space3)
      (hx : ‖waveEllipsoidOffset T 0 y τ (t,x)‖ < δ + (τ-t)) :
      (t,x) ∈ ball (0,y) (R/2) ∧ (-t,x) ∈ ball (0,y) (R/2) := by
    rw [hOff, hT] at hx
    have hx' : ‖x-y‖ < ρ + L*(τ-t) := by
      have h := mul_lt_mul_of_pos_left hx hL
      dsimp only [δ] at h
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, ← mul_assoc,
        mul_inv_cancel₀ hL.ne', one_mul] at h
      exact h
    have hdx : dist x y < R/2 := by
      rw [dist_eq_norm]
      dsimp only [ρ] at hx'
      nlinarith [mul_nonneg hL.le ht.1]
    have hdt : dist t 0 < R/2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    have hdt' : dist (-t) 0 < R/2 := by simpa [Real.dist_eq] using hdt
    exact ⟨by simpa [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hdt hdx,
      by simpa [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hdt' hdx⟩
  let M := reflectADML
  let A' : Function4 := A ∘ M
  let B' (k : Axis) : Function4 := fun p => -B k (M p)
  have hA' : ContDiff ℝ 1 A' := hA.comp M.contDiff
  have hB' (k : Axis) : ContDiff ℝ 1 (B' k) := ((hB k).comp M.contDiff).neg
  have hreflect (t : ℝ) (x : Space3) :
      d4 A' 0 (t,x) + ∑ k, partialD (fun z => B' k (t,z)) k x =
        -(d4 A 0 (-t,x) + ∑ k, partialD (fun z => B k (-t,z)) k x) := by
    have hdt : d4 A' 0 (t,x) = -(d4 A 0 (-t,x)) := by
      have h := ((hA.differentiable one_ne_zero (M (t,x))).hasFDerivAt).comp
        (t,x) M.hasFDerivAt
      change fderiv ℝ A' (t,x) (unit4 0) = -(fderiv ℝ A (-t,x) (unit4 0))
      rw [h.fderiv]
      change fderiv ℝ A (-t,x) (M (unit4 0)) = _
      rw [show M (unit4 0) = -unit4 0 by simp [M, unit4], map_neg]
    have hdx (k : Axis) : partialD (fun z => B' k (t,z)) k x =
        -(partialD (fun z => B k (-t,z)) k x) := by
      unfold partialD
      rw [show (fun z => B' k (t,z)) = fun z => -B k (-t,z) from rfl, fderiv_fun_neg]
      rfl
    simp only [hdt, hdx, Finset.sum_neg_distrib, neg_add_rev]
    ring
  have hinitial (x : Space3) (hx : ‖waveEllipsoidOffset T 0 y τ (0,x)‖ < δ + (τ-0)) :
      A (0,x) = 0 := by
    have hs := hsmall _ (hinBall 0 ⟨le_rfl,hτ.le⟩ x hx).1
    have hxy : x ∈ ball y R := (mem_ball.mp hs).trans_le' (le_max_right _ _)
    exact ((hEg (0,x) (hinBall 0 ⟨le_rfl,hτ.le⟩ x hx).1).eq_of_nhds).trans (hinit x hxy)
  have hterm (v : Space3) (f : Axis → ℝ) :
      (∑ k, ⟪v, T (axis k)⟫_ℝ * f k) = L⁻¹ * ∑ k, ⟪v, axis k⟫_ℝ * f k := by
    simp [T, inner_smul_right, Finset.mul_sum, mul_assoc]
  have hscaled (p : Four) (hp : p ∈ ball (0,y) (R/2)) (v : Space3) :
      |∑ k, ⟪v, T (axis k)⟫_ℝ * B k p| ≤ ‖v‖ * A p := by
    rw [hterm, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    calc
      _ ≤ L⁻¹ * (L * ‖v‖ * A p) := mul_le_mul_of_nonneg_left (hAflux p hp v) (by positivity)
      _ = _ := by
        calc
          _ = (L⁻¹ * L) * (‖v‖ * A p) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hL.ne', one_mul]
  have hforward := wave_energy_vanishes_in_ellipsoid (E := A) (F := B)
    T 0 y hτ.le hδ (inv_pos.mpr hL) (fun v => (hT v).ge) hA hB
    (fun t _ x => hAn (t,x)) hinitial
    (fun t ht x hx => (le_abs_self _).trans (hAbulk _ (hinBall t (Ico_subset_Icc_self ht) x hx).1))
    (fun t ht x hx => by
      simp only [map_zero, inner_zero_right, zero_mul, zero_sub]
      exact (neg_le_abs _).trans (hscaled _ (hinBall t (Ico_subset_Icc_self ht) x hx).1 _))
  have hbackward := wave_energy_vanishes_in_ellipsoid (E := A') (F := B')
    T 0 y hτ.le hδ (inv_pos.mpr hL) (fun v => (hT v).ge) hA' hB'
    (fun t _ x => hAn (-t,x)) (fun x hx => by simpa [A',M] using hinitial x hx)
    (fun t ht x hx => by
      rw [hreflect]
      exact (neg_le_abs _).trans (hAbulk _ (hinBall t (Ico_subset_Icc_self ht) x hx).2))
    (fun t ht x hx => by
      simp only [B', map_zero, inner_zero_right, zero_mul, zero_sub, mul_neg,
        Finset.sum_neg_distrib, neg_neg]
      exact (le_abs_self _).trans (hscaled _ (hinBall t (Ico_subset_Icc_self ht) x hx).2 _))
  refine ⟨τ,hτ,ρ,hρ,?_⟩
  have hcone (t : ℝ) (ht : t ≤ τ) (x : Space3) (hx : x ∈ ball y ρ) :
      ‖waveEllipsoidOffset T 0 y τ (t,x)‖ < δ + (τ-t) := by
    rw [hOff,hT]
    exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_eq_norm] using hx)
      (inv_pos.mpr hL)).trans_le (le_add_of_nonneg_right (sub_nonneg.mpr ht))
  rintro ⟨t,x⟩ hp
  rcases le_or_gt 0 t with ht | ht
  · have hI : t ∈ Icc 0 τ := ⟨ht,hp.1.2.le⟩
    have hc := hcone t hI.2 x hp.2
    exact (hEg (t,x) (hinBall t hI x hc).1).eq_of_nhds.symm.trans (hforward t hI x hc)
  · have hI : -t ∈ Icc 0 τ := ⟨by linarith, by linarith [hp.1.1]⟩
    have hc := hcone (-t) hI.2 x hp.2
    have he := (hEg (-(-t),x) (hinBall (-t) hI x hc).2).eq_of_nhds.symm
    rw [neg_neg] at he
    exact he.trans (by simpa [A',M] using hbackward (-t) hI x hc)

end QG.Scalar.Geometry
