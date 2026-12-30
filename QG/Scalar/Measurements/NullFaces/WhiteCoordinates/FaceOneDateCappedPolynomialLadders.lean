import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedPolynomial

/-! Both maximal Stone graphs on finite polynomial coherent symbols. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

namespace CoherentPolynomial

private theorem realCast_hasDerivAt : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp

private theorem evalAt_line_derivative (P : CoherentPolynomial) (f h : Amp) :
    HasDerivAt (fun t : ℝ => P.evalAt (fun g => pairAmp h g.val - (t : ℂ) * pairAmp f g.val))
      (-(P.contraction f).eval h) 0 := by
  induction P with
  | const z => simpa [eval, evalAt, contraction] using hasDerivAt_const (0 : ℝ) z
  | pairing g =>
    simpa [eval, evalAt, contraction] using
      (realCast_hasDerivAt.mul_const (pairAmp f g.val)).const_sub (pairAmp h g.val)
  | add P Q hp hq =>
    change HasDerivAt _ (-((P.contraction f).eval h + (Q.contraction f).eval h)) 0
    rw [show -( (P.contraction f).eval h + (Q.contraction f).eval h) =
      -(P.contraction f).eval h + -(Q.contraction f).eval h by ring]
    exact hp.add hq
  | mul P Q hp hq =>
    have hZero (R : CoherentPolynomial) :
        R.evalAt (fun g => pairAmp h g.val - ((0 : ℝ) : ℂ) * pairAmp f g.val) = R.eval h := by
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, eval]
    have hDeriv := hp.mul hq
    rw [hZero P, hZero Q] at hDeriv
    change HasDerivAt _ (-((P.contraction f).eval h * Q.eval h +
      P.eval h * (Q.contraction f).eval h)) 0
    convert hDeriv using 1 <;> first | rfl | ring

private theorem displacement_symbol {H : Hilbert} (S : Sectors H)
    {r f h : Amp} (hr : Amplitude r) (hf : Amplitude f) (hh : Amplitude h)
    {P : CoherentPolynomial} {b : H.E} (hb : P.Represents S r b) (t : ℝ) :
    ⟪S.expVec h, S.displacement (t • f) b⟫_ℂ =
      P.evalAt (fun g => pairAmp h g.val - (t : ℂ) * pairAmp f g.val) *
        Complex.exp (pairAmp h r + (t : ℂ) * (pairAmp h f - pairAmp f r) -
          (t : ℂ)^2 * pairAmp f f / 2) := by
  let u : Amp := (t : ℂ) • f
  have hu : Amplitude u := amplitude_smul _ hf
  have hU := (S.displacement u).inner_map_map ((S.displacement u).symm (S.expVec h)) b
  rw [LinearIsometryEquiv.apply_symm_apply, S.displacement_symm hu,
    S.ordinary (amplitude_neg hu) hh, inner_smul_left,
    hb (amplitude_add (amplitude_neg hu) hh),
    pair_add_left (amplitude_neg hu) hh hr] at hU
  change ⟪S.expVec h, S.displacement u b⟫_ℂ = _
  rw [hU]
  have hNeg (v : Amp) : pairAmp (-u) v = -pairAmp u v := by
    rw [← neg_one_smul ℂ u, pair_smul_left]
    simp
  have hSelf : pairAmp (-u) (-u) = pairAmp u u := by
    rw [← neg_one_smul ℂ u, pair_smul_left, pair_smul_right]
    simp
  have hP : P.eval (-u + h) =
      P.evalAt (fun g => pairAmp h g.val - (t : ℂ) * pairAmp f g.val) := by
    unfold eval
    congr 1
    funext g
    rw [pair_add_left (amplitude_neg hu) hh g.property, hNeg]
    simp only [u, pair_smul_left, Complex.conj_ofReal]
    ring
  rw [hP, shiftCoeff, hSelf, hNeg, ← Complex.exp_conj,
    map_sub, map_div₀, map_neg, map_neg, pair_conj, pair_conj, map_ofNat, hNeg]
  rw [mul_left_comm, ← mul_assoc, mul_right_comm, mul_assoc, ← Complex.exp_add]
  simp only [u, pair_smul_left, pair_smul_right, Complex.conj_ofReal]
  congr 2
  ring

private theorem weak_derivative {H : Hilbert} (S : Sectors H)
    {r f h : Amp} (hr : Amplitude r) (hf : Amplitude f) (hh : Amplitude h)
    {P : CoherentPolynomial} {b : H.E} (hb : P.Represents S r b) :
    HasDerivAt (fun t : ℝ => ⟪S.expVec h, S.displacement (t • f) b⟫_ℂ)
      (((P.create ⟨f, hf⟩).eval h - (P.annihilate f r).eval h) *
        Complex.exp (pairAmp h r)) 0 := by
  simp_rw [displacement_symbol S hr hf hh hb]
  have hPhase := ((realCast_hasDerivAt.mul_const (pairAmp h f - pairAmp f r)).const_add
    (pairAmp h r)).sub (((realCast_hasDerivAt.pow 2).mul_const (pairAmp f f)).div_const 2)
  convert (evalAt_line_derivative P f h).mul hPhase.cexp using 1
  simp [create, annihilate, eval, evalAt]
  ring

private theorem strong_derivative {H : Hilbert} (S : Sectors H) {f : Amp}
    (hf : Amplitude f) {b c : H.E}
    (hb : ∀ {h : Amp}, Amplitude h →
      HasDerivAt (fun t : ℝ => ⟪S.expVec h, S.displacement (t • f) b⟫_ℂ)
        ⟪S.expVec h, c⟫_ℂ 0) :
    HasDerivAt (fun t : ℝ => S.displacement (t • f) b) c 0 := by
  let U (t : ℝ) := S.displacement (t • f)
  have hCont : Continuous (fun t => U t c) := ordinary_continuous S hf c
  have hFTC (t : ℝ) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, U s c) (U t c) t :=
    intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
      hCont.aestronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
  have hZero (z : H.E) : U 0 z = z := by simp [U, S.displacement_zero]
  have hAt (t : ℝ) {h : Amp} (hh : Amplitude h) :
      HasDerivAt (fun s : ℝ => ⟪S.expVec h, U s b⟫_ℂ) ⟪S.expVec h, U t c⟫_ℂ t := by
    let u : Amp := (t : ℂ) • f
    have hu : Amplitude u := amplitude_smul _ hf
    have hMove (v : H.E) : ⟪S.expVec h, U t v⟫_ℂ =
        conj (shiftCoeff (-u) h) * ⟪S.expVec (-u + h), v⟫_ℂ := by
      have hInner := (S.displacement u).inner_map_map ((S.displacement u).symm (S.expVec h)) v
      rw [LinearIsometryEquiv.apply_symm_apply, S.displacement_symm hu,
        S.ordinary (amplitude_neg hu) hh, inner_smul_left] at hInner
      exact hInner
    have hD := (hb (amplitude_add (amplitude_neg hu) hh)).const_mul (conj (shiftCoeff (-u) h))
    change HasDerivAt (fun s : ℝ => conj (shiftCoeff (-u) h) *
      ⟪S.expVec (-u + h), U s b⟫_ℂ) _ 0 at hD
    simp_rw [← hMove] at hD
    have hShift := (hasDerivAt_id t).sub_const t
    have hShift' : HasDerivAt (fun s : ℝ => s - t) 1 t := hShift
    have hComp := hD.scomp_of_eq t hShift' (sub_self t).symm
    change HasDerivAt (fun s : ℝ => ⟪S.expVec h, U t (U (s-t) b)⟫_ℂ)
      ((1 : ℝ) • ⟪S.expVec h, U t c⟫_ℂ) t at hComp
    simpa only [U, ordinary_line S hf,
      show ∀ s : ℝ, t + (s - t) = s from fun s => by ring, one_smul] using hComp
  have hIntegral (t : ℝ) : U t b = b + ∫ s in (0 : ℝ)..t, U s c := by
    apply eqByTotal S.total
    rintro ⟨h, hh⟩
    let A := innerSL ℂ (S.expVec h)
    have hA (s : ℝ) : HasDerivAt (fun s => A (b + ∫ u in (0 : ℝ)..s, U u c)) (A (U s c)) s :=
      (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ((hFTC s).const_add b)
    have hB (s : ℝ) : HasDerivAt (fun s => A (U s b)) (A (U s c)) s := hAt s hh
    change A (U t b) = A (b + ∫ s in (0 : ℝ)..t, U s c)
    exact congrFun (eq_of_fderiv_eq (fun s => (hB s).differentiableAt)
      (fun s => (hA s).differentiableAt)
      (fun s => (hB s).hasFDerivAt.fderiv.trans (hA s).hasFDerivAt.fderiv.symm)
      0 (by rw [hZero, intervalIntegral.integral_same, add_zero])) t
  change HasDerivAt (fun t => U t b) c 0
  simp_rw [hIntegral]
  simpa only [hZero] using (hFTC 0).const_add b

private theorem contraction_imaginary (P : CoherentPolynomial) (f h : Amp) :
    (P.contraction (Complex.I • f)).eval h = -Complex.I * (P.contraction f).eval h := by
  induction P with
  | const z => simp [eval, evalAt, contraction]
  | pairing g => simp [eval, evalAt, contraction, pair_smul_left, Complex.conj_I]
  | add P Q hp hq =>
    change (P.contraction (Complex.I • f)).eval h + (Q.contraction (Complex.I • f)).eval h = _
    rw [hp, hq]
    simp [eval, contraction, evalAt, mul_add]
  | mul P Q hp hq =>
    change (P.contraction (Complex.I • f)).eval h * Q.eval h +
      P.eval h * (Q.contraction (Complex.I • f)).eval h = _
    rw [hp, hq]
    simp [eval, contraction, evalAt]
    ring

/-- Finite polynomial coherent columns lie in both maximal Stone domains.
The annihilator is the coherent eigenvalue plus contraction, and creation
multiplies by the physical pairing. -/
theorem ladder {H : Hilbert} {S : Sectors H} {f r : Amp}
    (hf : Amplitude f) (hr : Amplitude r) (L : OneDateLadder S f)
    {P : CoherentPolynomial} {b : H.E} (hb : P.Represents S r b) :
    ∃ a d, L.graph b a d ∧ (P.annihilate f r).Represents S r a ∧
      (P.create ⟨f, hf⟩).Represents S r d := by
  obtain ⟨a, _, ha⟩ := exists_represents S hr (P.annihilate f r)
  obtain ⟨d, _, hd⟩ := exists_represents S hr (P.create ⟨f, hf⟩)
  let x := (-Complex.I) • (d-a)
  let y := d+a
  have hIx : Complex.I • x = d-a := by
    simp [x, smul_smul]
  have hx : Graph L.X.operator b x := by
    apply (L.horizontal.2 b x).mp
    rw [hIx]
    apply strong_derivative S hf
    intro h hh
    rw [inner_sub_right, hd hh, ha hh, ← sub_mul]
    exact weak_derivative S hr hf hh hb
  have hif := amplitude_smul Complex.I hf
  have hy : Graph L.Y.operator b y := by
    apply (L.vertical.2 b y).mp
    apply strong_derivative S hif
    intro h hh
    have he := weak_derivative S hr hif hh hb
    convert he using 1
    rw [show y = d+a from rfl, inner_smul_right, inner_add_right, hd hh, ha hh]
    simp only [create, annihilate, eval, evalAt, pair_smul_left, pair_smul_right, Complex.conj_I]
    change _ = (Complex.I * pairAmp h f * P.eval h -
      (-Complex.I * pairAmp f r * P.eval h + (P.contraction (Complex.I • f)).eval h)) *
      Complex.exp (pairAmp h r)
    rw [contraction_imaginary]
    simp only [eval]
    ring
  refine ⟨a, d, ⟨x, y, hx, hy, ?_, ?_⟩, ha, hd⟩ <;>
    rw [hIx] <;> dsimp only [y] <;> module

end CoherentPolynomial

end QG.Scalar.Laboratory
