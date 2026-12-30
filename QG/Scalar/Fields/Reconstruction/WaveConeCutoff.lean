import QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth cutoffs for the backward domains of dependence of a wave balance. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

private theorem smoothTransition_deriv_eq_zero {r : ℝ} (hr : r ≤ 0) :
    deriv Real.smoothTransition r = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall fun s => by
    rw [Real.smoothTransition.zero_of_nonpos hr]
    exact Real.smoothTransition.nonneg s

private theorem smoothTransition_fderiv_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ψ : X → ℝ} {p v : X} (hψ : DifferentiableAt ℝ ψ p) :
    fderiv ℝ (fun q => Real.smoothTransition (ψ q)) p v =
      deriv Real.smoothTransition (ψ p) * fderiv ℝ ψ p v := by
  have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (ψ p)
  have hh := hd.hasDerivAt.comp_hasFDerivAt p hψ.hasFDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ ψ) p v = _
  rw [hh.fderiv]
  rfl

/-- A smooth level function gives a wave cutoff when its derivative along
the signed energy flux is nonpositive on its positive set. -/
theorem wave_energy_vanishes_on_level {E ψ : Function4} {F : Axis → Function4}
    {K : Set Space3} {a b C : ℝ} (hab : a ≤ b) (hK : IsCompact K)
    (hE : ContDiff ℝ 1 E) (hψ : ContDiff ℝ 1 ψ) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hψs : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ∀ x ∉ K, ψ (s,x) ≤ 0)
    (hEn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ E (t,x))
    (hinit : ∀ x, 0 < ψ (a,x) → E (a,x) = 0)
    (hbulk : ∀ t ∈ Ico a b, ∀ x, 0 < ψ (t,x) →
      d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x ≤ C * E (t,x))
    (hflux : ∀ t ∈ Ico a b, ∀ x, 0 < ψ (t,x) →
      d4 ψ 0 (t,x) * E (t,x) + ∑ k, partialD (fun y => ψ (t,y)) k x * F k (t,x) ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x, 0 < ψ (t,x) → E (t,x) = 0 := by
  let χ : Function4 := fun p => Real.smoothTransition (ψ p)
  have hχ : ContDiff ℝ 1 χ := Real.smoothTransition.contDiff.comp hψ
  have hpos (p : Four) : 0 < χ p ↔ 0 < ψ p := by
    refine ⟨fun hp => lt_of_not_ge fun hn => ?_, Real.smoothTransition.pos_of_pos⟩
    exact hp.ne' (Real.smoothTransition.zero_of_nonpos hn)
  have hcut : ∀ t ∈ Ico a b, ∀ x,
      d4 χ 0 (t,x) * E (t,x) + ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x) ≤ 0 := by
    intro t ht x
    let d := deriv Real.smoothTransition (ψ (t,x))
    have htime : d4 χ 0 (t,x) = d * d4 ψ 0 (t,x) :=
      smoothTransition_fderiv_apply (hψ.differentiable one_ne_zero (t,x))
    have hspace (k : Axis) : partialD (fun y => χ (t,y)) k x =
        d * partialD (fun y => ψ (t,y)) k x :=
      smoothTransition_fderiv_apply
        ((hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x)
    simp_rw [htime,hspace,mul_assoc,← Finset.mul_sum,← mul_add]
    rcases le_or_gt (ψ (t,x)) 0 with h | h
    · simp [d, smoothTransition_deriv_eq_zero h]
    · exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg (hflux t ht x h)
  exact fun t ht x hx => wave_energy_vanishes_of_cutoff hab hK hE hχ hF
    (fun s hs => (hψs s hs).mono fun u hu y hy => Real.smoothTransition.zero_of_nonpos (hu y hy))
    hEn (fun _ _ _ => Real.smoothTransition.nonneg _)
    (fun y hy => hinit y ((hpos _).mp hy))
    (fun s hs y hy => hbulk s hs y ((hpos _).mp hy)) hcut t ht x ((hpos _).mpr hx)

/-- The displacement from the centre of the backward ellipsoid at the
given date, in coordinates in which the velocity ellipsoid is a ball. -/
def waveEllipsoidOffset (T : Space3 →L[ℝ] Space3) (w y : Space3) (b : ℝ)
    (p : Four) : Space3 := T (p.2 - y + (b - p.1) • w)

private theorem waveEllipsoidOffset_deriv (T : Space3 →L[ℝ] Space3) (w y : Space3)
    (b : ℝ) (p : Four) :
    HasFDerivAt (waveEllipsoidOffset T w y b)
      (T.comp ((ContinuousLinearMap.snd ℝ ℝ Space3) -
        (ContinuousLinearMap.fst ℝ ℝ Space3).smulRight w)) p := by
  have h₁ := (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := p)
  have h₂ := (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt (x := p)
  have hr : HasFDerivAt (fun q : Four => b - q.1)
      (-(ContinuousLinearMap.fst ℝ ℝ Space3)) p := by
    change HasFDerivAt ((fun _ : Four => b) - ⇑(ContinuousLinearMap.fst ℝ ℝ Space3)) _ p
    simpa only [zero_sub] using (hasFDerivAt_const b p).sub h₂
  have hm : (-(ContinuousLinearMap.fst ℝ ℝ Space3)).smulRight w =
      -((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight w) := by
    apply ContinuousLinearMap.ext
    intro q
    simp
  have hx := (h₁.sub_const y).add (hr.smul_const w)
  rw [hm, ← sub_eq_add_neg] at hx
  exact T.hasFDerivAt.comp p hx

/-- Vanishing in a backward cone bounded by a constant velocity ellipsoid.
The `δ` thickening keeps the section at the final time open. The condition
on flux is the lower directional support plane of the enclosing ellipsoid. -/
theorem wave_energy_vanishes_in_ellipsoid {E : Function4} {F : Axis → Function4}
    (T : Space3 →L[ℝ] Space3) (w y : Space3) {a b C δ κ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hκ : 0 < κ) (hT : ∀ z, κ * ‖z‖ ≤ ‖T z‖)
    (hE : ContDiff ℝ 1 E) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hEn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ E (t,x))
    (hinit : ∀ x, ‖waveEllipsoidOffset T w y b (a,x)‖ < δ + (b-a) → E (a,x) = 0)
    (hbulk : ∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x))
    (hflux : ∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) →
      let z := waveEllipsoidOffset T w y b (t,x)
      ⟪z, T w⟫_ℝ * E (t,x) - (∑ k, ⟪z, T (axis k)⟫_ℝ * F k (t,x))
        ≤ ‖z‖ * E (t,x)) :
    ∀ t ∈ Icc a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) → E (t,x) = 0 := by
  let r (t : ℝ) := δ + (b-t)
  let z := waveEllipsoidOffset T w y b
  let ψ : Function4 := fun p => r p.1 ^ 2 - ‖z p‖ ^ 2
  have hz : ContDiff ℝ 1 z := by
    unfold z waveEllipsoidOffset
    exact T.contDiff.comp (by fun_prop)
  have hrc : ContDiff ℝ 1 (fun p : Four => r p.1 ^ 2) :=
    (contDiff_const.add (contDiff_const.sub contDiff_fst)).pow 2
  have hψ : ContDiff ℝ 1 ψ := hrc.sub (hz.norm_sq ℝ)
  have hr (t : ℝ) (ht : t ∈ Icc a b) : 0 < r t := by
    dsimp [r]
    linarith [ht.2]
  have hp (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) : 0 < ψ (t,x) ↔ ‖z (t,x)‖ < r t := by
    change 0 < r t ^ 2 - ‖z (t,x)‖ ^ 2 ↔ _
    exact sub_pos.trans (sq_lt_sq₀ (norm_nonneg _) (hr t ht).le)
  let M := b-a+1
  let R := (δ+M)/κ + M * ‖w‖
  have hsupport (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᶠ s in 𝓝 t, ∀ x ∉ Metric.closedBall y R, ψ (s,x) ≤ 0 := by
    have ht' : t ∈ Ioo (a-1) (b+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
    intro x hx
    by_contra! hpos
    have hM : |b-s| ≤ M :=
      abs_le.mpr ⟨by dsimp [M]; linarith [hs.2],by dsimp [M]; linarith [hs.1]⟩
    have hrad : |r s| ≤ δ+M := by
      calc
        |r s| ≤ |δ| + |b-s| := abs_add_le _ _
        _ ≤ δ+M := by rw [abs_of_pos hδ]; exact add_le_add_right hM _
    let u := x - y + (b-s) • w
    have hu : ‖T u‖ ≤ δ+M := by
      have hsq : ‖T u‖ ^ 2 < r s ^ 2 := sub_pos.mp hpos
      rw [← sq_abs (r s)] at hsq
      exact ((sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq).le.trans hrad
    have hu' : ‖u‖ ≤ (δ+M)/κ := (le_div_iff₀ hκ).mpr (by rw [mul_comm]; exact (hT u).trans hu)
    apply hx
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have he : x-y = u - (b-s) • w := by dsimp [u]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hu' (by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
  have hψt (t : ℝ) (x : Space3) :
      d4 ψ 0 (t,x) = -2 * r t + 2 * ⟪z (t,x), T w⟫_ℝ := by
    have hrd : HasDerivAt r (-1) t := by
      change HasDerivAt ((fun _ : ℝ => δ) + ((fun _ : ℝ => b) - id)) (-1) t
      simpa only [zero_sub,zero_add] using
        (hasDerivAt_const t δ).add ((hasDerivAt_const t b).sub (hasDerivAt_id t))
    have hrr := hrd.pow 2
    have ht : d4 (fun p : Four => r p.1 ^ 2) 0 (t,x) = -2 * r t := by
      have h₁ := (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt (x := (t,x))
      have hd := hrr.comp_hasFDerivAt (t,x) h₁
      change d4 ((r ^ 2) ∘ (ContinuousLinearMap.fst ℝ ℝ Space3)) 0 (t,x) = _
      rw [d4,hd.fderiv]
      simp [unit4, r]
    have hz' := (waveEllipsoidOffset_deriv T w y b (t,x)).norm_sq
    have hf := (hz.norm_sq ℝ).differentiable one_ne_zero (t,x)
    have hft := hrc.differentiable one_ne_zero (t,x)
    rw [show d4 ψ 0 (t,x) = d4 (fun p : Four => r p.1 ^ 2) 0 (t,x) -
        d4 (fun p => ‖z p‖ ^ 2) 0 (t,x) by
          unfold d4 ψ; rw [fderiv_fun_sub hft hf]; rfl, ht]
    change _ - fderiv ℝ (fun p => ‖waveEllipsoidOffset T w y b p‖ ^ 2) (t,x) (unit4 0) = _
    rw [hz'.fderiv]
    simp [unit4]
    ring
  have hψx (t : ℝ) (x : Space3) (k : Axis) : partialD (fun s => ψ (t,s)) k x =
      -2 * ⟪z (t,x), T (axis k)⟫_ℝ := by
    have hs : HasFDerivAt (fun s : Space3 => (t,s)) (ContinuousLinearMap.inr ℝ ℝ Space3) x := by
      exact (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have h := ((waveEllipsoidOffset_deriv T w y b (t,x)).norm_sq.comp x hs).const_sub (r t ^ 2)
    change fderiv ℝ (fun s => r t ^ 2 - (fun p => ‖waveEllipsoidOffset T w y b p‖ ^ 2) ((t,s) : Four))
      x (axis k) = _
    change fderiv ℝ (fun s => r t ^ 2 -
      ((fun p => ‖waveEllipsoidOffset T w y b p‖ ^ 2) ∘ fun u : Space3 => (t,u)) s) x (axis k) = _
    rw [h.fderiv]
    simp
    ring
  intro t ht x hx
  apply wave_energy_vanishes_on_level hab (isCompact_closedBall y R) hE hψ hF hsupport hEn
    (fun x hx => hinit x ((hp a ⟨le_rfl,hab⟩ x).mp hx))
    (fun s hs x hx => hbulk s hs x ((hp s (Ico_subset_Icc_self hs) x).mp hx)) _ t ht x
    ((hp t ht x).mpr hx)
  intro s hs q hq
  have hs' := Ico_subset_Icc_self hs
  have hsmall := (hp s hs' q).mp hq
  simp_rw [hψt,hψx,neg_mul,mul_assoc,Finset.sum_neg_distrib,← Finset.mul_sum]
  have hspeed := hflux s hs q hsmall
  have henergy := mul_le_mul_of_nonneg_right hsmall.le (hEn s hs' q)
  nlinarith only [hspeed,henergy]

end QG.Scalar.Fields
