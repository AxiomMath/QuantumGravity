import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingEquationAdvance
import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingEquationRadial
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ComparisonSmooth

/-! The incoming comparison is smooth at the horizon and satisfies the
advanced field equation on the entire collar. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.ScalarModel.BH.Late (vacMetric)
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Barriers

private theorem incoming_cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem incoming_conj_cis (x : ℝ) : conj (cis x) = cis (-x) := by
  rw [cis, cis, ← Complex.exp_conj]
  simp [Complex.ofReal_neg]

private theorem incoming_cis_smooth (k : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => cis (k*x)) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id))).cexp

variable {i : ModeIndex} {k : ℝ} {u : Jost i.type i.degree k}

/-- The horizon factor is smooth throughout the region extending from the
inner analytic collar to the whole exterior. -/
theorem horizonFactor_smooth (v : HorizonFactor u) :
    ContDiffOn ℝ ∞ v.value (Ioi 1.98) := by
  apply contDiffOn_of_locally_contDiffOn
  intro r hr
  by_cases he : 2 < r
  · refine ⟨Ioi 2, isOpen_Ioi, he, ?_⟩
    have hPhase : ContDiffOn ℝ ∞ (fun r => cis (-k*tortoise r)) (Ioi 2) :=
      (incoming_cis_smooth (-k)).comp_contDiffOn tortoise_smooth
    have hJost : ContDiffOn ℝ ∞ (fun r => u.χ (tortoise r)) (Ioi 2) :=
      (jost_smooth i.high u).1.comp_contDiffOn tortoise_smooth
    apply ContDiffOn.mono (s := Ioi 2) ?_ Set.inter_subset_right
    refine (hPhase.mul hJost).congr fun r' hr' => ?_
    rw [v.exterior r' hr', ← mul_assoc, ← incoming_cis_add]
    simp [cis]
  · refine ⟨Ioo 1.98 2.1, isOpen_Ioo, ⟨hr, (le_of_not_gt he).trans_lt (by norm_num)⟩, ?_⟩
    exact (v.analytic.contDiffOn isOpen_Ioo.uniqueDiffOn).mono Set.inter_subset_right

private theorem incoming_hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun r => conj (f r)) (conj f') x := by
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

private theorem horizonFactor_incoming_radial (v : HorizonFactor u)
    (hAna : AnalyticOnNhd ℝ (collarPotential i) (Ioi 0)) (c : ℂ) {r : ℝ}
    (hr : r ∈ Ioo 1.98 3) :
    let g := fun s => c * conj (v.value s)
    deriv (fun s => (1-2/s) • deriv g s) r - 2*Complex.I*k*deriv g r =
      (collarPotential i r : ℂ)*g r := by
  let g := fun s => c * conj (v.value s)
  let w := fun s => (1-2/s) • deriv v.value s
  have hs := horizonFactor_smooth v
  have hd (s : ℝ) (hs' : 1.98 < s) : deriv g s = c * conj (deriv v.value s) := by
    have hv := ((hs.contDiffAt (Ioi_mem_nhds hs')).differentiableAt (by simp)).hasDerivAt
    exact ((incoming_hasDerivAt_conj hv).const_mul c).deriv
  have hLocal : (fun s => (1-2/s) • deriv g s) =ᶠ[𝓝 r] fun s => c * conj (w s) := by
    filter_upwards [Ioi_mem_nhds hr.1] with s hs'
    rw [hd s hs']
    simp only [w, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  have hw : DifferentiableAt ℝ w r := by
    have hW : ContDiffOn ℝ 1 (deriv v.value) (Ioi 1.98) :=
      hs.deriv_of_isOpen isOpen_Ioi (by simp)
    have hp : DifferentiableAt ℝ (fun s : ℝ => 1-2/s) r :=
      (differentiableAt_const _).sub ((differentiableAt_const _).div differentiableAt_id
        (by linarith only [hr.1] : r ≠ 0))
    exact hp.smul ((hW.contDiffAt (Ioi_mem_nhds hr.1)).differentiableAt (by simp))
  change deriv (fun s => (1-2/s) • deriv g s) r - 2*Complex.I*k*deriv g r =
    (collarPotential i r : ℂ)*g r
  rw [hLocal.deriv_eq, ((incoming_hasDerivAt_conj hw.hasDerivAt).const_mul c).deriv, hd r hr.1]
  have he₀ : deriv w r + 2*Complex.I*k*deriv v.value r =
      (collarPotential i r : ℂ)*v.value r := horizonFactor_radial_equation v hAna hr
  have he := congrArg (fun z : ℂ => conj z) he₀
  simp only [map_add, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal] at he
  change c * conj (deriv w r) - 2 * Complex.I * k * (c * conj (deriv v.value r)) =
    (collarPotential i r : ℂ) * (c * conj (v.value r))
  linear_combination c * he

/-- A regular horizon factor for the normalized Jost solution supplies a
single comparison field, smooth through radius two, with the canonical
advanced equation on the collar. -/
theorem incoming_of_horizonFactor {F : Barrier} {a : ℝ} {b : ℝ → ℝ}
    (v : HorizonFactor u) (hA : u.A = F.A i.type i.degree k) (hB : u.B = F.B i.type i.degree k)
    (ha : 1.98 < a) (_ha₂ : a < 2) (hb : step (fun r => (1-b r)/2) 3 5)
    (hAna : AnalyticOnNhd ℝ (collarPotential i) (Ioi 0))
    (hV : ∀ p : Plane, p.2 ∈ Ioo a 3 →
      potential (fun _ => 1) i.type i.degree (vacMetric 1 b) Prod.snd p = collarPotential i p.2) :
    ∃ Y : Plane → ℂ, Late.comparison F i k 1 b false Y ∧
      QG.Canonical.BH.Late.advanced i k a b Y ∧
      ∀ n : ℕ, ContDiffOn ℝ n Y {p | 1.98 < p.2} := by
  obtain ⟨C, hC⟩ := comparisonShift_collar hb
  let c := cis (-k*C) / conj u.A
  let g (r : ℝ) := c * conj (v.value r)
  let S (p : Plane) := cis (-k*p.1) * g p.2
  let Y (p : Plane) := if 2 < p.2 then Late.oneWave (i := i) u b 1 false p else S p
  have hSep (p : Plane) (hp : p.2 ∈ Ioo 1.98 3) : Y p = S p := by
    by_cases hp₂ : 2 < p.2
    · have hShift : comparisonShift b p.2 = C - tortoise p.2 := hC p.2 ⟨hp₂,hp.2⟩
      change (if 2 < p.2 then _ else _) = _
      rw [ite_eq_left hp₂]
      simp only [Late.oneWave, div_one, Bool.false_eq_true, ite_false]
      change cis (-k*(p.1+comparisonShift b p.2)) *
        (conj (u.χ (tortoise p.2)) / conj u.A) = S p
      rw [hShift, v.exterior p.2 hp₂, map_mul, incoming_conj_cis]
      have hPhase : -k*(p.1+(C-tortoise p.2)) =
          (-k*p.1)+(-k*C)+(k*tortoise p.2) := by ring
      rw [hPhase, incoming_cis_add, incoming_cis_add]
      have hCancel : cis (k*tortoise p.2) * cis (-(k*tortoise p.2)) = 1 := by
        rw [← incoming_cis_add, add_neg_cancel]
        simp [cis]
      simp only [S, g, c, div_eq_mul_inv]
      calc
        _ = cis (-k*p.1) * (cis (-k*C) * (conj u.A)⁻¹ * conj (v.value p.2)) *
          (cis (k*tortoise p.2) * cis (-(k*tortoise p.2))) := by ring
        _ = _ := by rw [hCancel, mul_one]
    · exact ite_eq_right hp₂
  have hg : ContDiffOn ℝ ∞ g (Ioi 1.98) :=
    contDiffOn_const.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      (horizonFactor_smooth v))
  refine ⟨Y, ⟨u, hA, hB, ?_⟩, ?_, ?_⟩
  · intro p hp
    exact ite_eq_left (by simpa using hp)
  · have hpos : 0 < a := (by norm_num : (0 : ℝ) < 1.98).trans ha
    exact advanced_of_incoming_radial_equation hpos (fun p hp => hSep p ⟨ha.trans hp.1,hp.2⟩)
      ((hg.of_le (by simp)).mono fun _ hp => ha.trans hp.1)
      (fun r hr => horizonFactor_incoming_radial v hAna c ⟨ha.trans hr.1,hr.2⟩) hV
  have hS : ContDiffOn ℝ ∞ S {p : Plane | p.2 ∈ Ioo 1.98 3} :=
    ((incoming_cis_smooth (-k)).comp_contDiffOn contDiffOn_fst).mul
      (hg.comp contDiffOn_snd fun _ hp => hp.1)
  have hY : ContDiffOn ℝ ∞ Y {p : Plane | 1.98 < p.2} := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    by_cases hp₂ : 2 < p.2
    · have ho : IsOpen {p : Plane | 2 < p.2} := isOpen_Ioi.preimage continuous_snd
      have hEq : Y =ᶠ[𝓝 p] Late.oneWave (i := i) u b 1 false := by
        filter_upwards [ho.mem_nhds hp₂] with q hq
        exact ite_eq_left hq
      exact ((oneWave_smooth hb u false).contDiffAt (ho.mem_nhds hp₂)).congr_of_eventuallyEq hEq
    · have ho : IsOpen {p : Plane | p.2 ∈ Ioo 1.98 3} := isOpen_Ioo.preimage continuous_snd
      have hm : p.2 ∈ Ioo 1.98 3 := ⟨hp, (le_of_not_gt hp₂).trans_lt (by norm_num)⟩
      have hEq : Y =ᶠ[𝓝 p] S := by
        filter_upwards [ho.mem_nhds hm] with q hq using hSep q hq
      exact (hS.contDiffAt (ho.mem_nhds hm)).congr_of_eventuallyEq hEq
  exact fun n => hY.of_le (by simp)

end QG.Scalar.Barriers
