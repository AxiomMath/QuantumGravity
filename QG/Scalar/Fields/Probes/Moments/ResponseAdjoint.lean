import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
import QG.Scalar.Fields.Probes.Moments.Response

/-! The reverse experiment for the exact marked response and its slope. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private pullOp_adjoint responseProbe_neg from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

variable {c : Constants} {x : Realized c}

private def negResponseProbe (a : History × Label) : History × Label := (a.1, -a.2)

/-- Reverse the marked probe order and negate each probe at its same mark. -/
def reverseResponseTests (s : TestsAtMarks) : TestsAtMarks :=
  s.reverse.map negResponseProbe

theorem fixedList_reverseResponseTests {s : TestsAtMarks} (hs : FixedList s) :
    FixedList (reverseResponseTests s) := by
  obtain ⟨d, hd⟩ := hs
  refine ⟨d, fun a ha => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  exact hd u (List.mem_reverse.mp hu)

private theorem response_probe_adjoint (w : Field x) {L : ℝ} (hL : 0 < L)
    (d : History) (z : Label) :
    (macroscopic w L d (amplitude c.hbar z)).adjoint =
      macroscopic w L d (amplitude c.hbar (-z)) := by
  have hValid : Amplitude (responseProbe L (amplitude c.hbar z)) :=
    line_valid (dilate_valid hL (amplitude_valid c.quantum z)) _
  rw [macroscopic, returned, pullOp_adjoint, ← field_unitaryOp_neg w hValid,
    macroscopic, returned, amplitude_neg_label, responseProbe_neg]

theorem responseWord_adjoint (w : Field x) (s : TestsAtMarks) {L : ℝ} (hL : 0 < L) (b : ℝ) :
    (quantumResponse w s L b).adjoint = quantumResponse w (reverseResponseTests s) L b := by
  unfold quantumResponse comoving
  rw [pullOp_adjoint]
  congr 1
  induction s with
  | nil => simp [reverseResponseTests, ← ContinuousLinearMap.star_eq_adjoint]
  | cons a s ih =>
    simp only [reverseResponseTests, List.map_cons, List.prod_cons, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one] at ih ⊢
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ih, response_probe_adjoint w hL]
    rfl

/-- The physical slope of the reversed experiment is the adjoint form
of the physical forward slope on the common incident graph. -/
theorem responseSlope_adjoint (w : Field x) (s : TestsAtMarks) {L : ℝ} (hL : 0 < L)
    {D Dr : x.H.E → x.H.E} (hD : SlopeAt w s L D)
    (hDr : SlopeAt w (reverseResponseTests s) L Dr)
    {a v : x.H.E} (ha : a ∈ (x.F.energy.power (23 / 15)).domain)
    (hv : v ∈ (x.F.energy.power (23 / 15)).domain) :
    ⟪a, D v⟫_ℂ = ⟪Dr a, v⟫_ℂ := by
  have h₁ := (hasDerivAt_const (0 : ℝ) a).inner ℂ (hD v hv)
  have h₂ := (hDr a ha).inner ℂ (hasDerivAt_const (0 : ℝ) v)
  have hfun : (fun t : ℝ => ⟪quantumResponse w (reverseResponseTests s) L t a, v⟫_ℂ) =
      fun t => ⟪a, quantumResponse w s L t v⟫_ℂ := by
    funext t
    rw [← responseWord_adjoint w s hL t, ContinuousLinearMap.adjoint_inner_left]
  rw [hfun] at h₂
  simpa using h₁.unique h₂

private theorem response_ell_neg (c : Constants) (f y : Amp) : ell c (-f) y = -ell c f y := by
  have h : toAmp c (-f) = -toAmp c f := by
    funext k
    simp [toAmp, weightedAmp, smul_neg]
  rw [ell, h, ← neg_one_smul ℂ (toAmp c f), pair_smul_right, neg_one_mul, Complex.neg_im]
  simp [ell]

theorem responseClassical_adjoint (e : Canonical.Background x) (s : TestsAtMarks) (b : ℝ) :
    Canonical.classicalResponse e (reverseResponseTests s) b =
      conj (Canonical.classicalResponse e s b) := by
  let f (u : History × Label) := ell c (amplitude c.hbar u.2) (Canonical.follow e (scaled b u.1))
  have hNeg (u : History × Label) : f (negResponseProbe u) = -f u := by
    exact (congrArg (fun z => ell c z (Canonical.follow e (scaled b u.1)))
      (amplitude_neg_label c.hbar u.2)).trans (response_ell_neg c _ _)
  have hSum (t : TestsAtMarks) : ((t.map negResponseProbe).map f).sum = -(t.map f).sum := by
    induction t with
    | nil => simp
    | cons u t ih =>
      simp only [List.map_cons, List.sum_cons, hNeg, ih]
      ring
  change cis (((s.reverse.map negResponseProbe).map f).sum) = conj (cis (s.map f).sum)
  rw [hSum, List.map_reverse, List.sum_reverse]
  simp [cis, ← Complex.exp_conj, mul_neg]

private theorem response_deriv_conj (f : ℝ → ℂ) :
    deriv (fun t => conj (f t)) = fun t => conj (deriv f t) := by
  funext t
  by_cases h : DifferentiableAt ℝ f t
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
  · have hc : ¬ DifferentiableAt ℝ (fun u => conj (f u)) t := by
      intro hd
      apply h
      have hh := Complex.conjCLE.differentiableAt.comp t hd
      change DifferentiableAt ℝ (fun u => conj (conj (f u))) t at hh
      simpa only [Complex.conj_conj] using hh
    rw [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt h, map_zero]

theorem responseClassical_second_adjoint (e : Canonical.Background x) (s : TestsAtMarks) :
    iteratedDeriv 2 (Canonical.classicalResponse e (reverseResponseTests s)) 0 =
      conj (iteratedDeriv 2 (Canonical.classicalResponse e s) 0) := by
  rw [funext (responseClassical_adjoint e s)]
  simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero,
    response_deriv_conj]

/-- The exact residual forms are adjoints after reversal, including the
fixed-scale slope subtraction and centered classical coefficient. -/
theorem responseResidual_adjoint (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) {L b : ℝ} (hL : 0 < L) {D Dr : ℝ → x.H.E → x.H.E}
    (hD : SlopeAt w s L (D L)) (hDr : SlopeAt w (reverseResponseTests s) L (Dr L))
    {a v : x.H.E} (ha : a ∈ (x.F.energy.power (23 / 15)).domain)
    (hv : v ∈ (x.F.energy.power (23 / 15)).domain) :
    ⟪a, Canonical.residual w e s D L b v⟫_ℂ =
      ⟪Canonical.residual w e (reverseResponseTests s) Dr L b a, v⟫_ℂ := by
  have hLeft (t : ℝ) (u v : x.H.E) : ⟪t • u, v⟫_ℂ = t • ⟪u, v⟫_ℂ := by
    rw [← algebraMap_smul ℂ t u]
    exact inner_smul_real_left u v t
  have hRight (t : ℝ) (u v : x.H.E) : ⟪u, t • v⟫_ℂ = t • ⟪u, v⟫_ℂ := by
    rw [← algebraMap_smul ℂ t v]
    exact inner_smul_real_right u v t
  simp only [Canonical.residual, hLeft, hRight, inner_sub_right, inner_sub_left,
    inner_smul_right, inner_smul_left, responseClassical_second_adjoint, map_div₀,
    map_ofNat, Complex.conj_conj,
    ← responseWord_adjoint w s hL, ContinuousLinearMap.adjoint_inner_left,
    responseSlope_adjoint w s hL hD hDr ha hv]

end QG.Scalar.Fields
