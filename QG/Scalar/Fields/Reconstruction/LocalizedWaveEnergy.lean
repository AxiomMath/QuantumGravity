import QG.Scalar.Geometry.Dirichlet.PerturbIntegration
import QG.Geometry.Constraints.Momentum
import QG.Scalar.Geometry.Spacetime.GaugeCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.ODE.Gronwall

/-! Local energy inequalities for smooth wave balances on Lebesgue spatial
slices. The choice of cutoff is governed by the signed principal flux. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

private theorem integral_partialD_compact {f : Function3}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (k : Axis) :
    (∫ x, partialD f k x) = 0 := by
  have hdc : Continuous (partialD f k) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hd : Integrable (fun x => fderiv ℝ f x (axis k)) := hdc.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (axis k))
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space3)) (v := axis k) (f := fun _ : Space3 => (1 : ℝ)) (g := f)
    (by simp) (by simpa only [one_mul] using hd) (by simpa only [one_mul] using hi)
    (fun _ _ => differentiableAt_const _) (fun p _ => hf.differentiable one_ne_zero p)
  simpa [partialD] using h

private theorem spatialSlice_contDiff {f : Function4} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    ContDiff ℝ 1 (fun x => f (t,x)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private theorem hasDerivAt_timeSlice {f : Function4} (hf : ContDiff ℝ 1 f) (s : ℝ) (x : Space3) :
    HasDerivAt (fun z => f (z,x)) (d4 f 0 (s,x)) s := by
  have hcurve : HasDerivAt (fun z : ℝ => (z,x)) (1, (0 : Space3)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  change HasDerivAt (f ∘ fun z => (z,x)) (fderiv ℝ f (s,x) (1,0)) s
  exact (hf.differentiable one_ne_zero (s,x)).hasFDerivAt.comp_hasDerivAt s hcurve

private theorem timeSlice_derivative_zero {f : Function4} (hf : ContDiff ℝ 1 f)
    {t : ℝ} {x : Space3} (hz : ∀ᶠ s in 𝓝 t, f (s,x) = 0) : d4 f 0 (t,x) = 0 := by
  have he : (fun s => f (s,x)) =ᶠ[𝓝 t] (fun _ => 0) := hz
  exact ((hasDerivAt_timeSlice hf t x).congr_of_eventuallyEq he.symm).deriv.symm.trans
    (deriv_const t 0)

/-- Time derivative of a spatial integral whose smooth integrand stays
supported in a fixed compact set on a neighborhood of the date. -/
theorem compact_spatial_energy_derivative {f : Function4}
    (hf : ContDiff ℝ 1 f) {t : ℝ} {K : Set Space3} (hK : IsCompact K)
    (hSupport : ∀ᶠ s in 𝓝 t, ∀ x ∉ K, f (s,x) = 0) :
    HasDerivAt (fun s => ∫ x, f (s,x)) (∫ x, d4 f 0 (t,x)) t := by
  have hD : ContDiff ℝ 0 (d4 f 0) :=
    (hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const
  let F : ℝ → Space3 → ℝ := fun z x => f (z+t,x)
  let D : ℝ → Space3 → ℝ := fun z x => d4 f 0 (z+t,x)
  have hcontF : Continuous (fun p : ℝ × Space3 => F p.1 p.2) := by
    exact hf.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hcontD : Continuous (fun p : ℝ × Space3 => D p.1 p.2) := by
    exact hD.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hcut := QG.Scalar.Geometry.compact_integral_hasDerivAt hK
    (r := 1) (t := 0) (by norm_num) hcontF.continuousOn hcontD.continuousOn
    (fun x _ s _ => by
      have h := (hasDerivAt_timeSlice hf (s+t) x).comp s ((hasDerivAt_id s).add_const t)
      simpa only [F,D,Function.comp_def,id_eq,mul_one] using h)
  have hshift : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
  have hc : HasDerivAt (fun s => ∫ x in K, f (s,x)) (∫ x in K, d4 f 0 (t,x)) t := by
    have h := hcut.comp_of_eq t hshift (sub_self t).symm
    simpa only [F,D,Function.comp_def,zero_add,sub_add_cancel,mul_one] using h
  have hDzero (x : Space3) (hx : x ∉ K) : d4 f 0 (t,x) = 0 :=
    timeSlice_derivative_zero hf (hSupport.mono fun s hs => hs x hx)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hDzero]
  exact hc.congr_of_eventuallyEq (hSupport.mono fun s hs =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm)

/-- An integrated balance for a compact spatially supported density and
flux. The sign convention is `∂ₜ E + div F = R`. -/
theorem compact_spatial_energy_balance {E : Function4} {F : Axis → Function4}
    {R : Function4} {t : ℝ} {K : Set Space3} (hK : IsCompact K)
    (hE : ContDiff ℝ 1 E) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hEs : ∀ᶠ s in 𝓝 t, ∀ x ∉ K, E (s,x) = 0)
    (hFs : ∀ k x, x ∉ K → F k (t,x) = 0)
    (hbalance : ∀ x, d4 E 0 (t,x) +
      ∑ k, partialD (fun y => F k (t,y)) k x = R (t,x)) :
    HasDerivAt (fun s => ∫ x, E (s,x)) (∫ x, R (t,x)) t ∧ Integrable (fun x => R (t,x)) := by
  have hder := compact_spatial_energy_derivative hE hK hEs
  have hD (x : Space3) (hx : x ∉ K) : d4 E 0 (t,x) = 0 :=
    timeSlice_derivative_zero hE (hEs.mono fun s hs => hs x hx)
  have hDi : Integrable (fun x => d4 E 0 (t,x)) :=
    (((hE.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK hD)
  have hFC (k : Axis) : HasCompactSupport (fun x => F k (t,x)) :=
    HasCompactSupport.intro hK (hFs k)
  have hFi (k : Axis) : Integrable (partialD (fun x => F k (t,x)) k) :=
    (((spatialSlice_contDiff (hF k) t).fderiv_right (m := 0) (by simp)).clm_apply
      contDiff_const).continuous.integrable_of_hasCompactSupport ((hFC k).fderiv_apply ℝ (axis k))
  have hsum := integrable_finsetSum (Finset.univ : Finset Axis) fun k _ => hFi k
  refine ⟨hder.congr_deriv ?_, ?_⟩
  · simp_rw [← hbalance]
    rw [integral_add hDi hsum, integral_finsetSum _ fun k _ => hFi k]
    simp only [integral_partialD_compact (spatialSlice_contDiff (hF _) t) (hFC _),
      Finset.sum_const_zero, add_zero]
  · exact (hDi.add hsum).congr (ae_of_all _ hbalance)

/-- A scalar Grönwall bound for nonnegative integrated energies. Zero initial
energy and zero forcing give zero energy throughout the closed interval. -/
theorem spatial_energy_le {E R : ℝ → ℝ} {a b C B : ℝ}
    (hE : ContinuousOn E (Icc a b))
    (hR : ∀ t ∈ Ico a b, HasDerivAt E (R t) t)
    (hbound : ∀ t ∈ Ico a b, R t ≤ C * E t + B) :
    ∀ t ∈ Icc a b, E t ≤ gronwallBound (E a) C B (t-a) :=
  le_gronwallBound_of_liminf_deriv_right_le hE
    (fun t ht _r hr => (hR t ht).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl hbound

/-- Vanishing inside the positive set of a nonnegative moving cutoff
whose signed boundary flux is nonpositive. No spatial decay of the
unlocalized energy is required. -/
theorem wave_energy_vanishes_of_cutoff {E χ : Function4} {F : Axis → Function4}
    {K : Set Space3} {a b C : ℝ} (hab : a ≤ b) (hK : IsCompact K)
    (hE : ContDiff ℝ 1 E) (hχ : ContDiff ℝ 1 χ) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hχs : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ∀ x ∉ K, χ (s,x) = 0)
    (hEn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ E (t,x))
    (hχn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ χ (t,x))
    (hinit : ∀ x, 0 < χ (a,x) → E (a,x) = 0)
    (hbulk : ∀ t ∈ Ico a b, ∀ x, 0 < χ (t,x) →
      d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x ≤ C * E (t,x))
    (hflux : ∀ t ∈ Ico a b, ∀ x,
      d4 χ 0 (t,x) * E (t,x) + ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x) ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x, 0 < χ (t,x) → E (t,x) = 0 := by
  let D : Function4 := fun p => χ p * E p
  let G (k : Axis) : Function4 := fun p => χ p * F k p
  let R : Function4 := fun p =>
    d4 D 0 p + ∑ k, partialD (fun y => G k (p.1,y)) k p.2
  let A (t : ℝ) := ∫ x, D (t,x)
  have hDc : ContDiff ℝ 1 D := hχ.mul hE
  have hA (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt A (∫ x, R (t,x)) t ∧ Integrable (fun x => R (t,x)) :=
    compact_spatial_energy_balance hK hDc (fun k => hχ.mul (hF k))
      ((hχs t ht).mono fun s hs x hx => by simp [D, hs x hx])
      (fun k x hx => by simp [(hχs t ht).self_of_nhds x hx]) (fun _ => rfl)
  have hDint (t : ℝ) (ht : t ∈ Icc a b) : Integrable (fun x => D (t,x)) :=
    (spatialSlice_contDiff hDc t).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp [D, (hχs t ht).self_of_nhds x hx])
  have hR (t : ℝ) (ht : t ∈ Ico a b) :
      (∫ x, R (t,x)) ≤ C * A t := by
    have ht' := Ico_subset_Icc_self ht
    rw [← integral_const_mul]
    apply integral_mono (hA t ht').2 ((hDint t ht').const_mul C)
    intro x
    have hsplit : R (t,x) =
        χ (t,x) * (d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x) +
          (d4 χ 0 (t,x) * E (t,x) +
            ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x)) := by
      unfold R D G
      rw [QG.Scalar.Geometry.Gauge.d4_mul (hχ.differentiable one_ne_zero (t,x))
        (hE.differentiable one_ne_zero (t,x))]
      simp_rw [QG.Geometry.partialD_mul
        ((spatialSlice_contDiff hχ t).differentiable one_ne_zero x)
        ((spatialSlice_contDiff (hF _) t).differentiable one_ne_zero x)]
      simp only [Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      have hs : ∑ k, F k (t,x) * partialD (fun y => χ (t,y)) k x =
          ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hs]
      ring
    have hb : χ (t,x) * (d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x)
        ≤ χ (t,x) * (C * E (t,x)) :=
      match eq_or_lt_of_le (hχn t ht' x) with
      | Or.inl hz => by rw [← hz, zero_mul, zero_mul]
      | Or.inr hp => mul_le_mul_of_nonneg_left (hbulk t ht x hp) hp.le
    change R (t,x) ≤ C * D (t,x)
    rw [hsplit]
    dsimp [D]
    nlinarith only [hb, hflux t ht x]
  have ha : A a = 0 := by
    suffices hz : ∀ x, D (a,x) = 0 by simp [A,hz]
    intro x
    rcases eq_or_lt_of_le (hχn a ⟨le_rfl,hab⟩ x) with hz | hp
    · simp [D, ← hz]
    · simp [D, hinit x hp]
  intro t ht x hx
  have hbound := spatial_energy_le (E := A) (R := fun s => ∫ x, R (s,x))
    (B := 0) (fun s hs => (hA s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hA s (Ico_subset_Icc_self hs)).1)
    (fun s hs => by rw [add_zero]; exact hR s hs) t ht
  rw [ha, gronwallBound_ε0_δ0] at hbound
  have hn (y : Space3) : 0 ≤ D (t,y) := mul_nonneg (hχn t ht y) (hEn t ht y)
  have hzero : A t = 0 := le_antisymm hbound (integral_nonneg hn)
  have hae := (integral_eq_zero_iff_of_nonneg hn (hDint t ht)).mp hzero
  have hpoint : D (t,x) = 0 := congrFun (Measure.eq_of_ae_eq hae
    (spatialSlice_contDiff hDc t).continuous continuous_const) x
  exact (mul_eq_zero.mp hpoint).resolve_left hx.ne'

end QG.Scalar.Fields
