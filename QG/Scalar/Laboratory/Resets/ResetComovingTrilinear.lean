import QG.Scalar.Laboratory.Resets.ResetComovingSymbol

/-! The comoving kernel acts on the same dilated white trilinear. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Boson

private theorem planeTriple_smul (L : ℝ) (p : Space3 × Space3) (i : Fin 3) :
    planeTriple (L • p) i = L • planeTriple p i := by
  fin_cases i
  · rfl
  · rfl
  · change -(L • p.1) - L • p.2 = L • (-p.1-p.2)
    rw [smul_sub, smul_neg]

/-- The comoving cubic symbol exactly represents the ordinary dilations
on all three legs, with the Lebesgue Jacobian on the two free momentum coordinates. -/
theorem resetComovingSymbol_trilinear {L : ℝ} (hL : 0 < L)
    (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (f g h : Amp) :
    (∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (dilate L f) (dilate L g) (dilate L h) p) =
    ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a) f g h p := by
  let s := Real.sqrt (L^3)
  let F := spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (dilate L f) (dilate L g) (dilate L h)
  let G := spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a) f g h
  have hs : 0 < s := Real.sqrt_pos.mpr (pow_pos hL 3)
  have hs₂ : s^2 = L^3 := Real.sq_sqrt (pow_nonneg hL.le 3)
  have hA : L ^ (3/2 : ℝ) = s := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  have hEq (p : Space3 × Space3) : F p = (L^6 : ℝ) • G (L • p) := by
    have hk : (fun i => L⁻¹ • planeTriple (L • p) i) = planeTriple p := by
      funext i
      rw [planeTriple_smul, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    have hs₃ : s^3 = L^6 * (1/s) := by
      rw [mul_one_div, eq_div_iff hs.ne']
      calc
        _ = (s^2)^2 := by ring
        _ = _ := by rw [hs₂, ← pow_mul]
    change F p = (L^6 : ℝ) • G (L • p)
    dsimp only [F,G,resetComovingSymbol]
    simp only [spinTriple, dilate, hA, Complex.real_smul, Prod.smul_fst, Prod.smul_snd]
    have harg : -(L • p.1) - L • p.2 = L • (-p.1-p.2) := by rw [smul_sub, smul_neg]
    rw [harg, hk]
    change K (planeTriple p) a * ((s : ℂ) * f (L • p.1) (a 0)) *
      ((s : ℂ) * g (L • p.2) (a 1)) * ((s : ℂ) * h (L • (-p.1-p.2)) (a 2)) =
      (↑(L^6) : ℂ) * (((↑(1/s) : ℂ) * K (planeTriple p) a) * f (L • p.1) (a 0) *
        g (L • p.2) (a 1) * h (L • (-p.1-p.2)) (a 2))
    have he : (s : ℂ)^3 = (↑(L^6) : ℂ) * (↑(1/s) : ℂ) := by
      exact_mod_cast hs₃
    linear_combination K (planeTriple p) a * f (L • p.1) (a 0) *
      g (L • p.2) (a 1) * h (L • (-p.1-p.2)) (a 2) * he
  change (∫ p, F p) = ∫ p, G p
  simp_rw [hEq]
  have hd : Module.finrank ℝ (Space3 × Space3) = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  let : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume G L (hR := hL.le),
    hd, smul_smul, mul_inv_cancel₀ (pow_ne_zero 6 hL.ne'), one_smul]

private theorem resetDilateReal_valid {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    RealSection (dilate L (frameRep u)) := by
  refine ⟨dilate_valid hL (frameRep_real u).1, ?_⟩
  have hy : Measure.QuasiMeasurePreserving (fun k : Space3 => L • k) volume volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
  filter_upwards [hy.ae (frameRep_real u).2] with k hk
  funext i
  change conj ((L ^ (3/2 : ℝ) : ℝ) * frameRep u (L • -k) i) =
    (L ^ (3/2 : ℝ) : ℝ) * frameRep u (L • k) i
  rw [smul_neg, map_mul, Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => (L ^ (3/2 : ℝ) : ℝ) * z) (congrFun hk i)

/-- Dilation preserves the real white one-particle space and selects its
usual square-integrable representative. -/
def resetDilateReal {L : ℝ} (hL : 0 < L) (u : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ (resetDilateReal_valid hL u)

theorem resetDilateReal_rep {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    frameRep (resetDilateReal hL u) =ᵐ[volume] dilate L (frameRep u) :=
  realFrameOfAmp_rep _ (resetDilateReal_valid hL u)

/-- The comoving spin kernel is for the installed shear itself, applied
to the three usual one-particle dilations. -/
theorem resetComovingTrilinear_eq {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    (u v w : realFrameSpace) :
    A.A (resetDilateReal hL u) (resetDilateReal hL v) (resetDilateReal hL w) =
      (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => resetComovingSymbol L K k a) (frameRep u) (frameRep v) (frameRep w) p).re := by
  rw [hK]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  refine Eq.trans (integral_congr_ae (spinTriple_congr _ _ _ _
    ((resetDilateReal_rep hL u).mono fun k hk => congrFun hk (a 0))
    ((resetDilateReal_rep hL v).mono fun k hk => congrFun hk (a 1))
    ((resetDilateReal_rep hL w).mono fun k hk => congrFun hk (a 2)))) ?_
  exact resetComovingSymbol_trilinear hL K a _ _ _

end QG.Scalar.Laboratory
