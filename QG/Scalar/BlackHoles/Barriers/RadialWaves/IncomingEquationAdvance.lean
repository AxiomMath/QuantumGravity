import QG.Canonical.BlackHoles.Relative
import QG.Scalar.BlackHoles.Barriers.RadialWaves.HorizonFactor
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! Separation of the regular radial equation in the advanced coordinates. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.ScalarModel.BH.Late (vacMetric)
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

private theorem separated_partials {φ g : ℝ → ℂ} {p : Plane}
    (hφ : DifferentiableAt ℝ φ p.1) (hg : DifferentiableAt ℝ g p.2) :
    fderiv ℝ (fun q : Plane => φ q.1 * g q.2) p (0,1) = φ p.1 * deriv g p.2 ∧
    fderiv ℝ (fun q : Plane => φ q.1 * g q.2) p (1,0) = deriv φ p.1 * g p.2 := by
  have h₁ := hφ.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have h₂ := hg.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd
  have h := (h₁.fun_mul h₂).fderiv
  simp only [Function.comp_apply] at h
  constructor <;> rw [h] <;> simp [mul_comm]

private theorem collar_factor_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => 1-2/s) (2/r^2) r := by
  have hDiv := (hasDerivAt_const r (2 : ℝ)).fun_div (hasDerivAt_id' r) hr.ne'
  simpa only [zero_mul, mul_one, zero_sub, neg_div, neg_neg] using
    (hasDerivAt_const r (1 : ℝ)).fun_sub hDiv

/-- A separated regular radial solution gives the prescribed incoming
advanced equation with the same potential and with its full mixed term. -/
theorem advanced_of_incoming_radial_equation {i : ModeIndex} {k a : ℝ} {b : ℝ → ℝ}
    {Y : Plane → ℂ} {g : ℝ → ℂ} (ha : 0 < a)
    (hSep : ∀ p : Plane, p.2 ∈ Ioo a 3 → Y p = cis (-k*p.1)*g p.2)
    (hg : ContDiffOn ℝ 2 g (Ioo a 3))
    (hEq : ∀ r ∈ Ioo a 3,
      deriv (fun s => (1-2/s) • deriv g s) r - 2*Complex.I*k*deriv g r =
        (collarPotential i r : ℂ)*g r)
    (hV : ∀ p : Plane, p.2 ∈ Ioo a 3 →
      potential (fun _ => 1) i.type i.degree (vacMetric 1 b) Prod.snd p = collarPotential i p.2) :
    QG.Canonical.BH.Late.advanced i k a b Y := by
  let φ (t : ℝ) := cis (-k*t)
  let R (p : Plane) := fderiv ℝ Y p (0,1)
  let W (r : ℝ) := (1-2/r) • deriv g r
  have hOpen : IsOpen {p : Plane | p.2 ∈ Ioo a 3} := isOpen_Ioo.preimage continuous_snd
  have hPhi (t : ℝ) : HasDerivAt φ (-Complex.I*k*φ t) t := by
    simpa only [φ, Complex.ofReal_neg, mul_neg, neg_mul] using hasDerivAt_cis (-k) t
  have hR (p : Plane) (hp : p.2 ∈ Ioo a 3) : R p = φ p.1 * deriv g p.2 := by
    have he : Y =ᶠ[𝓝 p] fun q : Plane => φ q.1*g q.2 := by
      filter_upwards [hOpen.mem_nhds hp] with q hq
      exact hSep q hq
    exact congrArg (fun d : Plane →L[ℝ] ℂ => d (0,1)) he.fderiv_eq |>.trans
      (separated_partials (hPhi p.1).differentiableAt ((hg.contDiffAt (isOpen_Ioo.mem_nhds hp)).differentiableAt (by norm_num))).1
  intro p hp
  refine ⟨?_, ?_⟩
  · rw [hSep p hp, hSep (0,p.2) hp]
    simp [cis]
  have hRadD : DifferentiableAt ℝ (deriv g) p.2 :=
    (hg.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn (by norm_num) p.2 hp |>.differentiableAt (isOpen_Ioo.mem_nhds hp)
  have hW : DifferentiableAt ℝ W p.2 :=
    (collar_factor_hasDerivAt (ha.trans hp.1)).differentiableAt.smul hRadD
  have hNearR : R =ᶠ[𝓝 p] fun q : Plane => φ q.1*deriv g q.2 := by
    filter_upwards [hOpen.mem_nhds hp] with q hq
    exact hR q hq
  have hNearW : (fun q : Plane => (1-2/q.2) • R q) =ᶠ[𝓝 p] fun q => φ q.1*W q.2 := by
    filter_upwards [hOpen.mem_nhds hp] with q hq
    rw [hR q hq]
    simp only [W, Complex.real_smul]
    ring
  have hTimeR :
      fderiv ℝ R p (1,0) = -Complex.I*k*φ p.1*deriv g p.2 := by
    rw [hNearR.fderiv_eq, (separated_partials (hPhi p.1).differentiableAt hRadD).2,
      (hPhi p.1).deriv]
  have hRadialW :
      fderiv ℝ (fun q : Plane => (1-2/q.2) • R q) p (0,1) = φ p.1*deriv W p.2 := by
    rw [hNearW.fderiv_eq, (separated_partials (hPhi p.1).differentiableAt hW).1]
  change 2 • fderiv ℝ R p (1,0) + fderiv ℝ (fun q : Plane => (1-2/q.2) • R q) p (0,1) =
    potential (fun _ => 1) i.type i.degree (vacMetric 1 b) Prod.snd p • Y p
  rw [hTimeR, hRadialW, hV p hp, hSep p hp, Complex.real_smul]
  have hUse : deriv W p.2 - 2*Complex.I*k*deriv g p.2 = (collarPotential i p.2 : ℂ)*g p.2 :=
    hEq p.2 hp
  linear_combination φ p.1 * hUse

end QG.Scalar.Barriers
