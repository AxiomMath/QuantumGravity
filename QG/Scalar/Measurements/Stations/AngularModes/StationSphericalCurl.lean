import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMixed
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! Rotation and reflection of the antisymmetrized probe moment. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped Topology InnerProductSpace

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

private theorem stationProbeMixed_inner {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (f : Metric4)
    (v a : QuotientPoint) :
    stationProbeMixed D H j f v a =
      (∫ n : Angle, ⟪WithLp.toLp 2 (tangentMix D f a n.val v),oddCurl (H.atMode j) n.val⟫_ℝ
        ∂solid) / (a.2^2 * angular j) := by
  simp only [stationProbeMixed, PiLp.inner_apply, Real.inner_apply]

theorem stationSpherical_curl {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    (H : Harmonics) (j : ModeIndex) (f g : Metric4)
    (hc : ∀ a ∈ D.patch, ∀ v : QuotientPoint, Continuous fun n : Angle =>
      WithLp.toLp 2 (Canonical.Null.tangentMix D f a n.val v))
    (hd : ∀ a ∈ D.patch, ∀ v : QuotientPoint, ∀ i : Fin (2*j.degree+1),
      ContDiffAt ℝ 1 (stationProbeMixed D H {j with component := i} f v) a)
    (R : QG.Scalar.Binding.VacancyRotation)
    (h : ∀ a ∈ D.patch, ∀ (v : QuotientPoint) (n : Angle),
      WithLp.toLp 2 (Canonical.Null.tangentMix D g a (R.val n.val) v) =
        R.val (WithLp.toLp 2 (Canonical.Null.tangentMix D f a n.val v))) :
    ∀ a ∈ D.patch, stationProbeCurl D H j g a =
      ∑ i, QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val j.component i *
        stationProbeCurl D H {j with component := i} f a := by
  intro a ha
  let coeff := QG.Scalar.Microscopic.partnerAngularRotation H j.degree R.val j.component
  have hMixed (p : QuotientPoint) (hp : p ∈ D.patch) (v : QuotientPoint) :
      stationProbeMixed D H j g v p =
        ∑ i, coeff i * stationProbeMixed D H {j with component := i} f v p := by
    simp only [stationProbeMixed_inner]
    rw [stationSpherical_mixed H R j
      (fun n => WithLp.toLp 2 (tangentMix D f p n v))
      (fun n => WithLp.toLp 2 (tangentMix D g p n v)) (hc p hp v) (h p hp v)]
    simp only [Finset.sum_div, mul_div_assoc]
    rfl
  have hDeriv (v : QuotientPoint) (γ : ℝ → QuotientPoint) (s : ℝ)
      (hγ : DifferentiableAt ℝ γ s) (hPoint : γ s = a) :
      deriv (fun t => stationProbeMixed D H j g v (γ t)) s =
        ∑ i, coeff i * deriv (fun t => stationProbeMixed D H {j with component := i} f v (γ t)) s := by
    have hNear : ∀ᶠ t in 𝓝 s, γ t ∈ D.patch :=
      hγ.continuousAt (D.chart.1.mem_nhds (hPoint.symm ▸ ha))
    have he : (fun t => stationProbeMixed D H j g v (γ t)) =ᶠ[𝓝 s]
        (fun t => ∑ i, coeff i * stationProbeMixed D H {j with component := i} f v (γ t)) :=
      hNear.mono fun t ht => hMixed (γ t) ht v
    have hTerm (i : Fin (2*j.degree+1)) :
        DifferentiableAt ℝ (fun t => stationProbeMixed D H {j with component := i} f v (γ t)) s :=
      ((hd (γ s) (hPoint.symm ▸ ha) v i).differentiableAt one_ne_zero).comp s hγ
    rw [he.deriv_eq, deriv_fun_sum (fun i _ => (hTerm i).const_mul (coeff i))]
    simp only [deriv_const_mul_field]
  have hRadial := hDeriv (1,0) (fun r => (a.1,r)) a.2
    ((differentiableAt_const a.1).prodMk differentiableAt_id) rfl
  have hTime := hDeriv (0,1) (fun u => (u,a.2)) a.1
    (differentiableAt_id.prodMk (differentiableAt_const a.2)) rfl
  simp only [stationProbeCurl]
  rw [hRadial, hTime, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    change _ = coeff i * _
    rw [show angular {j with component := i} = angular j from rfl]
    ring

theorem stationSpherical_curl_neg {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    (H : Harmonics) (j : ModeIndex) (f g : Metric4)
    (h : ∀ a ∈ D.patch, ∀ (v : QuotientPoint) (n : Angle),
      WithLp.toLp 2 (Canonical.Null.tangentMix D g a (-n.val) v) =
        -WithLp.toLp 2 (Canonical.Null.tangentMix D f a n.val v)) :
    ∀ a ∈ D.patch, stationProbeCurl D H j g a =
      -((-1 : ℝ)^j.degree) * stationProbeCurl D H j f a := by
  intro a ha
  have hMixed (p : QuotientPoint) (hp : p ∈ D.patch) (v : QuotientPoint) :
      stationProbeMixed D H j g v p = -((-1 : ℝ)^j.degree) * stationProbeMixed D H j f v p := by
    simp only [stationProbeMixed_inner]
    rw [stationSpherical_mixed_neg H j
      (fun n => WithLp.toLp 2 (tangentMix D f p n v))
      (fun n => WithLp.toLp 2 (tangentMix D g p n v)) (h p hp v), mul_div_assoc]
  have hDeriv (v : QuotientPoint) (γ : ℝ → QuotientPoint) (s : ℝ)
      (hγ : ContinuousAt γ s) (hPoint : γ s = a) :
      deriv (fun t => stationProbeMixed D H j g v (γ t)) s =
        -((-1 : ℝ)^j.degree) * deriv (fun t => stationProbeMixed D H j f v (γ t)) s := by
    have hNear : ∀ᶠ t in 𝓝 s, γ t ∈ D.patch :=
      hγ (D.chart.1.mem_nhds (hPoint.symm ▸ ha))
    have he : (fun t => stationProbeMixed D H j g v (γ t)) =ᶠ[𝓝 s]
        (fun t => -((-1 : ℝ)^j.degree) * stationProbeMixed D H j f v (γ t)) :=
      hNear.mono fun t ht => hMixed (γ t) ht v
    rw [he.deriv_eq, deriv_const_mul_field]
  have hRadial := hDeriv (1,0) (fun r => (a.1,r)) a.2
    (continuous_const.prodMk continuous_id).continuousAt rfl
  have hTime := hDeriv (0,1) (fun u => (u,a.2)) a.1
    (continuous_id.prodMk continuous_const).continuousAt rfl
  simp only [stationProbeCurl]
  rw [hRadial, hTime, ← mul_sub]
  ring

end QG.Scalar.Measurements.Stations
