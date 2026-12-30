import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeFlux

/-! Smooth extension of the stationary relative response through the inner collar. -/

noncomputable section

open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric entries)
open QG.Canonical.BH.Late (product baseResponse lowerPotential)
open scoped Topology ContDiff ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

theorem contDiffAt_block2_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : X → Block2} :
    ContDiffAt ℝ ∞ f x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y => f y i j) x := by
  let e : Block2 ≃L[ℝ] (Idx → Idx → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  calc
    _ ↔ ContDiffAt ℝ ∞ (e ∘ f) x := e.comp_contDiffAt_iff.symm
    _ ↔ _ := contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

private theorem relative_shift_eq_one {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {r : ℝ} (hr : r ≤ 3) : b r = 1 := by
  linarith only [hb.2.2.2.1 r hr]

private theorem relative_shift_contDiff {b : ℝ → ℝ} (hb : step (fun r => (1 - b r) / 2) 3 5) :
    ContDiff ℝ ∞ b := by
  have he : (fun r => 1 - 2 * ((1 - b r) / 2)) = b := by
    funext r
    ring
  rw [← he]
  exact contDiff_const.sub (contDiff_const.mul (contDiff_infty.mpr hb.2.1))

private theorem relative_factor_smoothAt {p : Plane} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q : Plane => 1 - 2 / q.2) p :=
  contDiffAt_const.sub (contDiffAt_const.div contDiffAt_snd hp.ne')

private theorem relative_metric_radial_smoothAt {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {p : Plane} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q : Plane => (1 - b q.2 ^ 2) / (1 - 2 / q.2)) p := by
  by_cases h3 : p.2 < 3
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h3)] with q hq
    rw [relative_shift_eq_one hb (le_of_lt (show q.2 < 3 from hq))]
    simp
  · have hden : 0 < 1 - 2 / p.2 := by
      refine sub_pos.mpr ((div_lt_iff₀ hp).mpr ?_)
      linarith only [le_of_not_gt h3]
    have hB := (relative_shift_contDiff hb).contDiffAt.fun_comp p contDiffAt_snd
    exact (contDiffAt_const.sub (hB.pow 2)).div (relative_factor_smoothAt hp) hden.ne'

theorem relative_metric_smoothAt {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {p : Plane} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (vacMetric 1 b) p := by
  have hB := (relative_shift_contDiff hb).contDiffAt.fun_comp p contDiffAt_snd
  have hF := relative_factor_smoothAt hp
  have hR := relative_metric_radial_smoothAt hb hp
  apply contDiffAt_block2_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [vacMetric, baseMetric] using hF.neg
  · simpa [vacMetric, baseMetric] using hB
  · simpa [vacMetric, baseMetric] using hB
  · simpa [vacMetric, baseMetric] using hR

theorem relative_inverse_smoothAt {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {p : Plane} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q => (vacMetric 1 b q)⁻¹) p := by
  have hB := (relative_shift_contDiff hb).contDiffAt.fun_comp p contDiffAt_snd
  have hF := relative_factor_smoothAt hp
  have hR := relative_metric_radial_smoothAt hb hp
  apply contDiffAt_block2_iff.mpr
  intro i j
  simp only [shifted_inverse hb]
  fin_cases i <;> fin_cases j
  · simpa using hR.neg
  · simpa using hB
  · simpa using hB
  · simpa using hF

theorem relative_radius_gradient {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) (p : Plane) :
    F₂ (vacMetric 1 b) Prod.snd p = 1 - 2 / p.2 := by
  simp [F₂, raised, part, planeUnit, fderiv_snd, shifted_inverse hb,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem relative_eTerm_analyticAt (i : ModeIndex) {F : ℝ} (hF : F < 1) :
    AnalyticAt ℝ (eTerm i.type i.degree) F := by
  let a : ℝ := (i.degree : ℝ) * (i.degree + 1)
  let μ := (a - 2) / 2
  let u : ℝ → ℝ := fun t => (1 - t) / 2
  have hu : AnalyticAt ℝ u F := (analyticAt_const.sub analyticAt_id).div_const (c := 2)
  cases hs : i.type
  · exact (analyticAt_const (v := a) (x := F) (𝕜 := ℝ))
  · exact
      (analyticAt_const (v := a)).sub ((analyticAt_const (v := (6 : ℝ))).mul hu)
  · have hdeg := i.high (by rw [hs]; decide)
    have hl : 2 ≤ (i.degree : ℝ) := by exact_mod_cast hdeg
    have ha : 2 ≤ a := by
      dsimp [a]
      nlinarith only [hl, sq_nonneg ((i.degree : ℝ) - 2)]
    have hμ : 0 ≤ μ := by dsimp [μ]; linarith only [ha]
    have huF : 0 < u F := by dsimp [u]; linarith only [hF]
    have hden : 0 < μ + 3 * u F := by linarith only [hμ, huF]
    have hP : AnalyticAt ℝ
        (fun t => μ ^ 2 * (μ + 1) + 3 * μ ^ 2 * u t + 9 * μ * u t ^ 2 + 9 * u t ^ 3) F :=
      (((analyticAt_const.add (analyticAt_const.mul hu)).add
        (analyticAt_const.mul (hu.pow 2))).add (analyticAt_const.mul (hu.pow 3)))
    have hQ : AnalyticAt ℝ (fun t => (μ + 3 * u t) ^ 2) F :=
      (analyticAt_const.add (analyticAt_const.mul hu)).pow 2
    have h := (analyticAt_const (v := (2 : ℝ))).mul hP |>.div hQ (pow_ne_zero _ hden.ne')
    exact h

private theorem relative_eTerm_smoothAt (i : ModeIndex) {F : ℝ} (hF : F < 1) :
    ContDiffAt ℝ ∞ (eTerm i.type i.degree) F :=
  (relative_eTerm_analyticAt i hF).contDiffAt

theorem relative_eTerm_deriv_smoothAt (i : ModeIndex) {F : ℝ} (hF : F < 1) :
    ContDiffAt ℝ ∞ (deriv (eTerm i.type i.degree)) F :=
  (relative_eTerm_smoothAt i hF).derivWithin (by simp)

theorem relative_fderiv_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane} (h : ContDiffAt ℝ ∞ f p) (v : Plane) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ f q v) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem relative_diag_smoothAt {Y : Plane → ℂ} {p : Plane}
    (hY : ContDiffAt ℝ ∞ Y p) : ContDiffAt ℝ ∞ (fun q => product Y q q) p := by
  have hconj := Complex.conjCLE.contDiff.contDiffAt.fun_comp p hY
  exact Complex.reCLM.contDiff.contDiffAt.fun_comp p (hY.mul hconj)

private theorem relative_mixed_smoothAt {Y : Plane → ℂ} {p : Plane}
    (hY : ContDiffAt ℝ ∞ Y p) : ContDiffAt ℝ ∞ (fun q => mixed (product Y) q) p := by
  have hregularity : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ Y q :=
    ((hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ hq => hq.differentiableAt_one)
  apply contDiffAt_block2_iff.mpr
  intro i j
  have hvi := relative_fderiv_smoothAt hY (planeUnit i)
  have hvj := relative_fderiv_smoothAt hY (planeUnit j)
  have hconj := Complex.conjCLE.contDiff.contDiffAt.fun_comp p hvj
  refine (Complex.reCLM.contDiff.contDiffAt.fun_comp p (hvi.mul hconj)).congr_of_eventuallyEq ?_
  exact hregularity.mono (fun q hq => mixed_product hq i j)

theorem relative_lowerPotential_smoothAt {i : ModeIndex} {Y : Plane → ℂ}
    {b : ℝ → ℝ} (hb : step (fun r => (1 - b r) / 2) 3 5) {p : Plane}
    (hp : 0 < p.2) (hY : ContDiffAt ℝ ∞ Y p) :
    ContDiffAt ℝ ∞ (lowerPotential (vacMetric 1 b) i (fun q => product Y q q)) p := by
  let g := vacMetric 1 b
  let G : Radial := fun q => product Y q q
  let f : Radial := fun q => 1 - 2 / q.2
  let H : Radial := fun q => if i.type = .scalar then G q / q.2 else 0
  have hg := contDiffAt_block2_iff.mp (relative_metric_smoothAt hb hp)
  have hgInv := contDiffAt_block2_iff.mp (relative_inverse_smoothAt hb hp)
  have hG : ContDiffAt ℝ ∞ G p := relative_diag_smoothAt hY
  have hF : ContDiffAt ℝ ∞ f p := relative_factor_smoothAt hp
  have hFlt : f p < 1 := by
    dsimp [f]
    linarith only [div_pos (by norm_num : (0 : ℝ) < 2) hp]
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : Radial) p := contDiffAt_snd
  have hr2 := hsnd.pow 2
  have hr2ne := pow_ne_zero 2 hp.ne'
  have hE : ContDiffAt ℝ ∞ (fun q => eTerm i.type i.degree (f q) / q.2 ^ 2) p :=
    ((relative_eTerm_smoothAt i hFlt).fun_comp p hF).div hr2 hr2ne
  have hE' : ContDiffAt ℝ ∞ (fun q => deriv (eTerm i.type i.degree) (f q) / q.2 ^ 2) p :=
    ((relative_eTerm_deriv_smoothAt i hFlt).fun_comp p hF).div hr2 hr2ne
  have hH : ContDiffAt ℝ ∞ H p := by
    by_cases hs : i.type = .scalar
    · simp only [H, hs, ite_true]
      exact hG.div hsnd hp.ne'
    · simpa only [H, hs, ite_false] using (contDiffAt_const (c := (0 : ℝ)) (x := p) (n := ∞) (𝕜 := ℝ))
  have hu (j : Idx) : ContDiffAt ℝ ∞ (part j Prod.snd) p :=
    relative_fderiv_smoothAt hsnd (planeUnit j)
  have hh (j : Idx) : ContDiffAt ℝ ∞ (part j H) p :=
    relative_fderiv_smoothAt hH (planeUnit j)
  have hRaised (j : Idx) : ContDiffAt ℝ ∞ (fun q => raised g Prod.snd q j) p := by
    simp only [raised, Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum (fun k _ => (hgInv j k).mul (hu k))
  have hRadial : ContDiffAt ℝ ∞ (fun q => ∑ j, part j H q * raised g Prod.snd q j) p :=
    ContDiffAt.sum (fun j _ => (hh j).mul (hRaised j))
  apply contDiffAt_block2_iff.mpr
  intro j k
  change ContDiffAt ℝ ∞ (fun q => lowerPotential g i G q j k) p
  have hF₂ (q : Plane) : F₂ g Prod.snd q = f q := relative_radius_gradient hb q
  simp only [lowerPotential, Matrix.of_apply, hF₂, deriv_div_const]
  exact ((((hg j k).mul (hRadial.sub (hE.mul hG))).sub ((hh j).mul (hu k))).sub
    ((hh k).mul (hu j))).div_const 2 |>.add (((hG.mul hE').mul (hu j)).mul (hu k))

theorem relative_baseResponse_smoothAt {i : ModeIndex} {Y : Plane → ℂ} {b : ℝ → ℝ}
    (hb : step (fun r => (1-b r)/2) 3 5) {p : Plane} (hp : 0 < p.2)
    (hY : ContDiffAt ℝ ∞ Y p) :
    ContDiffAt ℝ ∞ (baseResponse (vacMetric 1 b) i Y) p := by
  let g := vacMetric 1 b
  let T := fun q => mixed (product Y) q
  have hg : ContDiffAt ℝ ∞ g p := relative_metric_smoothAt hb hp
  have hgInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p := relative_inverse_smoothAt hb hp
  have hT : ContDiffAt ℝ ∞ T p := relative_mixed_smoothAt hY
  have hL := relative_lowerPotential_smoothAt (i := i) hb hp hY
  have hctr : ContDiffAt ℝ ∞ (fun q => contraction (g q)⁻¹ (T q) / 2) p := by
    apply ContDiffAt.div_const
    unfold contraction
    exact ContDiffAt.sum (fun j _ => ContDiffAt.sum (fun k _ =>
      ((contDiffAt_block2_iff.mp hgInv) j k).mul ((contDiffAt_block2_iff.mp hT) j k)))
  have hscale : ContDiffAt ℝ ∞ (fun q : Plane => (4 * Real.pi * q.2 ^ 2)⁻¹) p :=
    (contDiffAt_const.mul (contDiffAt_snd.pow 2)).inv (by positivity)
  exact hscale.smul (hgInv.mul ((hT.sub (hctr.smul hg)).add hL))

/-- The cutoff suppresses the outgoing branch before its exterior domain ends. -/
theorem relative_entries_smooth {i : ModeIndex} {a D : ℝ} {b β : ℝ → ℝ}
    {A : Bool → Plane → ℂ} {U : Bool → Plane → Stress} (_ha : 1.98 < a) (_ha' : a < 2)
    (hb : step (fun r => (1-b r)/2) 3 5) (hβ : step β 3 5)
    (hv : ∀ h : Bool, QG.Canonical.BH.Late.variation (vacMetric 1 b) i (A h) (U h)
      {p | (if h then 2 else a) < p.2})
    (hY : ∀ n : ℕ, ContDiffOn ℝ n (A false) {p | 1.98 < p.2}) :
    ∃ Q : ℝ → Plane, (∀ n : ℕ, ContDiffOn ℝ n Q (Ioi 1.98)) ∧ ∀ x > a,
      Q x = D⁻¹ • entries (vacMetric 1 b (0,x))
        (β x • U true (0,x) - (1-β x) • U false (0,x)) := by
  let γ : ℝ → Plane := fun x => (0,x)
  let g := vacMetric 1 b
  let B : Bool → ℝ → Block2 := fun h x => baseResponse g i (A h) (γ x)
  let T : ℝ → Block2 := fun x => β x • B true x - (1-β x) • B false x
  let Q : ℝ → Plane := fun x => D⁻¹ • entries (g (γ x)) (T x,0)
  obtain ⟨_, _, _, _, htrue, eTrue⟩ := hv true
  obtain ⟨_, _, _, _, _, eFalse⟩ := hv false
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.prodMk contDiff_id
  have hβ' := contDiff_infty.mpr hβ.2.1
  have hBfalse (x : ℝ) (hx : 1.98 < x) : ContDiffAt ℝ ∞ (B false) x := by
    have ho : IsOpen {p : Plane | 1.98 < p.2} := isOpen_lt continuous_const continuous_snd
    have hp : {p : Plane | 1.98 < p.2} ∈ 𝓝 (γ x) := ho.mem_nhds hx
    have h := (contDiffOn_infty.mpr hY).contDiffAt hp
    exact (relative_baseResponse_smoothAt hb (by change 0 < x; linarith only [hx]) h).fun_comp x
      hγ.contDiffAt
  have hBtrue (x : ℝ) (hx : 2 < x) : ContDiffAt ℝ ∞ (B true) x := by
    have ho : IsOpen {p : Plane | 2 < p.2} := isOpen_lt continuous_const continuous_snd
    have hp : {p : Plane | 2 < p.2} ∈ 𝓝 (γ x) := ho.mem_nhds hx
    have hC : ContDiffOn ℝ ∞ (A true) {p : Plane | 2 < p.2} :=
      contDiffOn_infty.mpr fun n => (htrue n).2.2
    have h := hC.contDiffAt hp
    exact (relative_baseResponse_smoothAt hb (by change 0 < x; linarith only [hx]) h).fun_comp x
      hγ.contDiffAt
  have hT (x : ℝ) (hx : 1.98 < x) : ContDiffAt ℝ ∞ T x := by
    have hminus := (contDiffAt_const (c := (1 : ℝ))).sub
      (hβ'.contDiffAt : ContDiffAt ℝ ∞ β x)
    have hneg := hminus.smul (hBfalse x hx)
    by_cases hx₂ : 2 < x
    · exact (hβ'.contDiffAt.smul (hBtrue x hx₂)).sub hneg
    · have hx₃ : x < 3 := by linarith only [le_of_not_gt hx₂]
      refine hneg.neg.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx₃] with y hy
      change β y • B true y - (1-β y) • B false y = -((1-β y) • B false y)
      rw [hβ.2.2.2.1 y (le_of_lt (show y < 3 from hy)), zero_smul, zero_sub]
  refine ⟨Q, ?_, ?_⟩
  · intro n x hx
    have hx' : 1.98 < x := hx
    have hg := (relative_metric_smoothAt hb (by change 0 < x; linarith only [hx'])).fun_comp x
      hγ.contDiffAt
    have hfirst := (contDiffAt_block2_iff.mp (hT x hx')) 0 0
    have hsecond := (contDiffAt_block2_iff.mp (hg.mul (hT x hx'))) 1 1
    have hQ : ContDiffAt ℝ ∞ Q x := (hfirst.prodMk hsecond).const_smul D⁻¹
    exact (hQ.of_le (by simp)).contDiffWithinAt
  · intro x hx
    have hF : (U false (γ x)).1 = B false x := (eFalse (γ x) hx).2
    have he : T x = (β x • U true (γ x) - (1-β x) • U false (γ x)).1 := by
      change β x • B true x - (1-β x) • B false x =
        β x • (U true (γ x)).1 - (1-β x) • (U false (γ x)).1
      rw [hF]
      by_cases hx₂ : 2 < x
      · have hTr : (U true (γ x)).1 = B true x := (eTrue (γ x) hx₂).2
        rw [hTr]
      · have hx₃ : x ≤ 3 := by linarith only [le_of_not_gt hx₂]
        simp only [hβ.2.2.2.1 x hx₃, zero_smul]
    unfold Q entries
    rw [he]

end QG.Scalar.Barriers
