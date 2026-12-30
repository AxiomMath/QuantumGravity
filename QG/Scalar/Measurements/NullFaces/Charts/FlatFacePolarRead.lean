import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceStrict

/-! The regular primitive of the canonical flat polar transport. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Duo ModeIndex angular polarA Harmonics Completion Seed)
open scoped ContDiff Interval Matrix Topology

namespace QG.Scalar.Laboratory

open QG.Canonical.Null (Diamond φr φu polarB polarC polarG polarJ polarM polarProfile rawEven)
open private flatVacuum_polarMatrix from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceStrict

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ}

private theorem flatVacuum_polarRhs {D : Diamond e b 0} {a r : ℝ}
    (hk : D.k (0,r) = 1) (hφr : φr D r = 0) (hφu : φu D r = 0) (q N : Duo) :
    (2:ℝ) • (polarB D a r).transpose.mulVec q - (polarJ D r).transpose.mulVec N =
      ![2*polarA c a*(r*q 0),-N 0/r^2] := by
  let A := polarA c a
  have hB : polarB D a r = !![A*r,0;0,0] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [A,polarB,polarC,polarG,hφr,hφu]
  have hJ : polarJ D r = !![0,1/r^2;0,0] := by rw [polarJ,hk]
  rw [hB,hJ]
  funext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · change 2 * ((!![A*r,0;0,0] : Matrix (Fin 2) (Fin 2) ℝ).transpose.mulVec q) 0 -
      ((!![0,1/r^2;0,0] : Matrix (Fin 2) (Fin 2) ℝ).transpose.mulVec N) 0 = _
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  · change 2 * ((!![A*r,0;0,0] : Matrix (Fin 2) (Fin 2) ℝ).transpose.mulVec q) 1 -
      ((!![0,1/r^2;0,0] : Matrix (Fin 2) (Fin 2) ℝ).transpose.mulVec N) 1 = _
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring

/-- A normalized primitive for the actual flat polar ODE. The only
analytic input is the given continuous extension of the first raw
even coefficient's radial derivative. -/
theorem flatVacuum_polarPrimitive {D : Diamond e b 0} {H : Harmonics}
    (v : Source) (j : ModeIndex) {w : ℝ → ℝ} (hw : Continuous w)
    (hDeriv : ∀ r ∈ Ioc 0 D.rim, (deriv (rawEven D H v j) r) 0 = w r)
    (hCoeff : ∀ r ∈ Ioc 0 D.rim, D.k (0,r) = 1 ∧ φr D r = 0 ∧ φu D r = 0) :
    let A := polarA c (angular j)
    let P (r : ℝ) := ∫ s in 0..r, s * w s
    let Q (r : ℝ) := ∫ s in 0..r, w s
    let N : ℝ → Duo := fun r => ![2*A*P r, 2*A*(P r/r-Q r)]
    N 0 = 0 ∧ ContinuousWithinAt N (Ici 0) 0 ∧
      ∀ r ∈ Ioc 0 D.rim,
        HasDerivAt N ((2:ℝ) • (polarB D (angular j) r).transpose.mulVec
          (deriv (rawEven D H v j) r) - (polarJ D r).transpose.mulVec (N r)) r := by
  intro A P Q N
  have hW : Continuous (fun r : ℝ => r*w r) := continuous_id.mul hw
  have hP (r : ℝ) : HasDerivAt P (r*w r) r :=
    intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 r)
      (hW.stronglyMeasurableAtFilter volume (𝓝 r)) hW.continuousAt
  have hQ (r : ℝ) : HasDerivAt Q (w r) r :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 r)
      (hw.stronglyMeasurableAtFilter volume (𝓝 r)) hw.continuousAt
  have hP₀ : P 0 = 0 := by simp [P]
  have hQ₀ : Q 0 = 0 := by simp [Q]
  have hN₀ : N 0 = 0 := by simp [N,hP₀,hQ₀]
  have hpc : ContinuousAt (fun r => P r/r) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [hP₀,div_eq_mul_inv,mul_comm] using ((hP 0).tendsto_slope_zero)
  have hn₀ : ContinuousAt N 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · simpa [N] using (hP 0).continuousAt.const_mul (2*A)
    · simpa [N] using (hpc.sub (hQ 0).continuousAt).const_mul (2*A)
  refine ⟨hN₀,hn₀.continuousWithinAt,?_⟩
  intro r hr
  obtain ⟨hk,hφr,hφu⟩ := hCoeff r hr
  have hQdiv : HasDerivAt (fun s => P s/s-Q s) (-(P r)/r^2) r := by
    have h := ((hP r).div (hasDerivAt_id' r) hr.1.ne').sub (hQ r)
    refine h.congr_deriv ?_
    field_simp [hr.1.ne']
    ring
  rw [flatVacuum_polarRhs hk hφr hφu,hDeriv r hr]
  apply hasDerivAt_pi.mpr
  rw [Fin.forall_fin_two]
  refine ⟨(hP r).const_mul (2*A), (hQdiv.const_mul (2*A)).congr_deriv ?_⟩
  simp [N]
  ring

/-- The constructed primitive supplies the canonical high even-mode
profile on the original affine interval for every such master input. -/
theorem SeedDiamondRawInputs.vacuum_polarRead {τ : ℝ}
    (P : SeedDiamondRawInputs e 0 τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (v : Source) (j : ModeIndex)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hDeriv : ∀ r ∈ Ioc 0 (P.realize hχ hz).rim,
      (deriv (rawEven (P.realize hχ hz) H v j) r) 0 = w r) :
    ∃ F : ℝ → ℝ, polarProfile (P.realize hχ hz) H v j F := by
  let E := P.realize hχ hz
  let A := polarA c (angular j)
  let M₁ (r : ℝ) := ∫ s in 0..r, s*w s
  let M₀ (r : ℝ) := ∫ s in 0..r, w s
  let N (r : ℝ) : Duo := ![2*A*M₁ r, 2*A*(M₁ r/r-M₀ r)]
  have hGeom := P.vacuum_face hχ hz
  have hClock (r : ℝ) (hr : r ∈ Ioc 0 E.rim) : E.affine r = r ∧ E.k (0,r) = 1 := by
    have h := hGeom.incoming r (hGeom.rim ▸ Ioc_subset_Icc_self hr)
    exact ⟨h.2.2.2.2,h.2.1⟩
  have hC (r : ℝ) (hr : r ∈ Ioc 0 E.rim) :
      E.k (0,r) = 1 ∧ φr E r = 0 ∧ φu E r = 0 :=
    ⟨(hClock r hr).2,P.vacuum_bondiDerivatives hχ hz r hr⟩
  obtain ⟨hN₀,hN,hEq⟩ := flatVacuum_polarPrimitive v j hw hDeriv hC
  let Φ (r : ℝ) := (rawEven E H v j r -
    (polarB E (angular j) r).mulVec ((polarM E (angular j) r)⁻¹.mulVec (N r)))
      (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar
  refine ⟨Φ,N,hN₀,hN,fun r hr => ⟨hEq r hr,?_⟩⟩
  change Φ (E.affine r) = Φ r
  rw [(hClock r hr).1]

/-- The flat matrix correction acts only on the gravitational slot.
The determinant is nonzero at every positive radius and degree at least two. -/
theorem flatVacuum_polarCorrection {D : Diamond e b 0} (j : ModeIndex) (hj : 2 ≤ j.degree)
    {r : ℝ} (hr : 0 < r) (hk : D.k (0,r) = 1) (hV : D.V (0,r) = r)
    (hφr : φr D r = 0) (hφu : φu D r = 0) (N : Duo) :
    (polarB D (angular j) r).mulVec (((polarM D (angular j) r)⁻¹).mulVec N) =
      ![-N 1 / polarA c (angular j),0] := by
  let a := angular j
  let A := polarA c a
  let M := polarM D a r
  have hjr : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 6 ≤ a := by
    dsimp [a,angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hjr) (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]
  have hγ := QG.Geometry.gamma_pos c
  have ha' : 0 < a*(a-2) := mul_pos (by linarith) (by linarith)
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos ha' hγ)
  have hM : M = !![A^2*r^2,A^2*r;-(A^2*r),0] := flatVacuum_polarMatrix ha'.le hk hV hφr hφu
  have hDet : M.det ≠ 0 := by
    rw [show M.det = A^4*r^2 from flatVacuum_polarDet ha'.le hk hV hφr hφu]
    positivity
  let Z := M⁻¹.mulVec N
  have hSolve : M.mulVec Z = N := by
    dsimp [Z]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet),Matrix.one_mulVec]
  rw [hM] at hSolve
  have hHead : Z 0 = -N 1 / (A^2*r) := by
    have hEq := congrFun hSolve (1 : Fin 2)
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hEq
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hA.ne') hr.ne')).2
    linarith only [hEq,mul_comm (A^2*r) (Z 0)]
  have hB : polarB D a r = !![A*r,0;0,0] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [A,polarB,polarC,polarG,hφr,hφu]
  change (polarB D a r).mulVec Z = ![-N 1/A,0]
  rw [hB]
  funext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hHead]
    field_simp [hA.ne',hr.ne']
  · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- At high degree the flat canonical even read is the Volterra tensor
transform in the gravitational slot and the raw projection in the scalar
slot, with the original affine mark and the same normalization. -/
theorem SeedDiamondRawInputs.vacuum_polarRead_tensorT {τ : ℝ}
    (P : SeedDiamondRawInputs e 0 τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (v : Source) (j : ModeIndex) (hj : 2 ≤ j.degree)
    (Y : ℝ → ℝ) (hY : ContDiff ℝ 1 Y) (hY₀ : Y 0 = 0)
    (hRaw : ∀ r ∈ Ioc 0 (P.realize hχ hz).rim,
      rawEven (P.realize hχ hz) H v j r 0 = Y r ∧
      (deriv (rawEven (P.realize hχ hz) H v j) r) 0 = deriv Y r) :
    let E := P.realize hχ hz
    polarProfile E H v j (fun r =>
      (if j.type = .polar then ScalarModel.Null.tensorT Y r else rawEven E H v j r 1) /
        Real.sqrt c.hbar) := by
  intro E
  let A := polarA c (angular j)
  let R₁ (r : ℝ) := ∫ s in 0..r, s*deriv Y s
  let R₀ (r : ℝ) := ∫ s in 0..r, deriv Y s
  let N (r : ℝ) : Duo := ![2*A*R₁ r,2*A*(R₁ r/r-R₀ r)]
  have hW : Continuous (deriv Y) := hY.continuous_deriv_one
  have hDer (s : ℝ) : HasDerivAt Y (deriv Y s) s :=
    (hY.differentiable (by decide) s).hasDerivAt
  have hGeom := P.vacuum_face hχ hz
  have hClock (r : ℝ) (hr : r ∈ Ioc 0 E.rim) :
      E.affine r = r ∧ E.k (0,r) = 1 ∧ E.V (0,r) = r := by
    have h := hGeom.incoming r (hGeom.rim ▸ Ioc_subset_Icc_self hr)
    exact ⟨h.2.2.2.2,h.2.1,h.2.2.1⟩
  have hC (r : ℝ) (hr : r ∈ Ioc 0 E.rim) :
      E.k (0,r) = 1 ∧ φr E r = 0 ∧ φu E r = 0 :=
    ⟨(hClock r hr).2.1,P.vacuum_bondiDerivatives hχ hz r hr⟩
  obtain ⟨hN₀,hN,hEq⟩ := flatVacuum_polarPrimitive v j hW (fun r hr => (hRaw r hr).2) hC
  refine ⟨N,hN₀,hN,fun r hr => ⟨hEq r hr,?_⟩⟩
  change (if j.type = .polar then ScalarModel.Null.tensorT Y (E.affine r)
    else rawEven E H v j (E.affine r) 1) / Real.sqrt c.hbar = _
  rw [(hClock r hr).1]
  obtain ⟨hk,hφr,hφu⟩ := hC r hr
  rw [flatVacuum_polarCorrection j hj hr.1 hk (hClock r hr).2.2 hφr hφu]
  by_cases hp : j.type = .polar
  · simp only [ite_eq_left hp,Pi.sub_apply,Matrix.cons_val_zero]
    rw [(hRaw r hr).1]
    congr 1
    have hA : 0 < A := by
      have hjr : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
      have hAngular : 6 ≤ angular j := by
        unfold angular
        nlinarith [mul_nonneg (sub_nonneg.mpr hjr) (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]
      exact Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (by linarith)) (QG.Geometry.gamma_pos c))
    have hR₀ : R₀ r = Y r := by
      dsimp only [R₀]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDer s)
        (hW.intervalIntegrable 0 r), hY₀, sub_zero]
    have hR₁ : R₁ r = r*Y r-∫ s in 0..r, Y s := by
      dsimp only [R₁]
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun s _ => hasDerivAt_id' s) (fun s _ => hDer s)
        (continuous_const.intervalIntegrable 0 r) (hW.intervalIntegrable 0 r)]
      simp
    change ScalarModel.Null.tensorT Y r = Y r - -(2*A*(R₁ r/r-R₀ r))/A
    rw [ScalarModel.Null.tensorT,hR₁,hR₀]
    field_simp [hr.1.ne',hA.ne']
    ring
  · simp [hp]

private theorem flatPolar_eq_of_deriv_eq {f g : ℝ → ℝ} {w : ℝ → ℝ} {B : ℝ}
    (hZero : f 0 = g 0) (hf₀ : ContinuousWithinAt f (Ici 0) 0)
    (hg₀ : ContinuousWithinAt g (Ici 0) 0)
    (hf : ∀ t ∈ Ioc 0 B, HasDerivAt f (w t) t)
    (hg : ∀ t ∈ Ioc 0 B, HasDerivAt g (w t) t) : EqOn f g (Ioc 0 B) := by
  intro r hr
  have hC : ContinuousOn (f-g) (Icc 0 r) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he | hpos
    · subst t
      exact (hf₀.sub hg₀).mono fun _ hs => hs.1
    · have ht' : t ∈ Ioc 0 B := ⟨hpos,ht.2.trans hr.2⟩
      exact ((hf t ht').sub (hg t ht')).continuousAt.continuousWithinAt
  have hD (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt (f-g) 0 t := by
    have ht' : t ∈ Ioc 0 B := ⟨ht.1,ht.2.le.trans hr.2⟩
    simpa using (hf t ht').sub (hg t ht')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hC hD
    (continuous_const.intervalIntegrable 0 r)
  apply sub_eq_zero.mp
  simpa [Pi.sub_apply,hZero] using h.symm

/-- The two regular flat transport components are uniquely fixed by
continuity from the positive ray and the zero vertex value. -/
theorem flatVacuum_polarProfile_eqOn {D : Diamond e b 0} {H : Harmonics}
    (v : Source) (j : ModeIndex)
    (hCoeff : ∀ r ∈ Ioc 0 D.rim, D.k (0,r) = 1 ∧ φr D r = 0 ∧ φu D r = 0)
    {F G : ℝ → ℝ} (hF : polarProfile D H v j F) (hG : polarProfile D H v j G) :
    ∀ r ∈ Ioc 0 D.rim, F (D.affine r) = G (D.affine r) := by
  obtain ⟨P,hP₀,hP,hPe⟩ := hF
  obtain ⟨Q,hQ₀,hQ,hQe⟩ := hG
  have hVertex (i : Fin 2) : (fun r => P r i) 0 = (fun r => Q r i) 0 := by
    change P 0 i = Q 0 i
    rw [hP₀,hQ₀]
  have hRow {W : ℝ → Duo}
      (hWe : ∀ r ∈ Ioc 0 D.rim, HasDerivAt W ((2:ℝ) •
        (polarB D (angular j) r).transpose.mulVec (deriv (rawEven D H v j) r) -
        (polarJ D r).transpose.mulVec (W r)) r) (r : ℝ) (hr : r ∈ Ioc 0 D.rim) := by
    obtain ⟨hk,hφr,hφu⟩ := hCoeff r hr
    have h := hWe r hr
    rw [flatVacuum_polarRhs hk hφr hφu] at h
    exact hasDerivAt_pi.mp h
  have hEq₀ : EqOn (fun r => P r 0) (fun r => Q r 0) (Ioc 0 D.rim) :=
    flatPolar_eq_of_deriv_eq (hVertex 0) ((continuousWithinAt_pi.mp hP) 0)
      ((continuousWithinAt_pi.mp hQ) 0) (fun t ht => hRow (fun r hr => (hPe r hr).1) t ht 0)
      (fun t ht => hRow (fun r hr => (hQe r hr).1) t ht 0)
  have hEq₁ : EqOn (fun r => P r 1) (fun r => Q r 1) (Ioc 0 D.rim) := by
    refine flatPolar_eq_of_deriv_eq (hVertex 1) ((continuousWithinAt_pi.mp hP) 1)
      ((continuousWithinAt_pi.mp hQ) 1) (fun t ht => hRow (fun r hr => (hPe r hr).1) t ht 1) ?_
    intro t ht
    have h := hRow (fun r hr => (hQe r hr).1) t ht 1
    change HasDerivAt _ (-Q t 0/t^2) t at h
    have he : P t 0 = Q t 0 := hEq₀ ht
    rw [← he] at h
    exact h
  intro r hr
  have hEq : P r = Q r := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨hEq₀ hr,hEq₁ hr⟩
  rw [(hPe r hr).2,(hQe r hr).2,hEq]

/-- If the raw gravitational read vanishes at the rim, the canonical
polar read vanishes there exactly when its radial moment is zero. -/
theorem SeedDiamondRawInputs.vacuum_polarRead_rim {τ : ℝ}
    (P : SeedDiamondRawInputs e 0 τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (v : Source) (j : ModeIndex) (hj : 2 ≤ j.degree)
    (hp : j.type = .polar) (Y : ℝ → ℝ) (hY : ContDiff ℝ 1 Y)
    (hY₀ : Y 0 = 0) (hYb : Y b = 0)
    (hRaw : ∀ r ∈ Ioc 0 (P.realize hχ hz).rim,
      rawEven (P.realize hχ hz) H v j r 0 = Y r ∧
      (deriv (rawEven (P.realize hχ hz) H v j) r) 0 = deriv Y r)
    {F : ℝ → ℝ} (hF : polarProfile (P.realize hχ hz) H v j F) :
    F b = 0 ↔ (∫ r in 0..b, Y r) = 0 := by
  let E := P.realize hχ hz
  have hGeom := P.vacuum_face hχ hz
  have hb : 0 < b := E.regular.2.2.2.2.1
  have hr : b ∈ Ioc 0 E.rim := ⟨hb,hGeom.rim.ge⟩
  have hCoeff (r : ℝ) (hr : r ∈ Ioc 0 E.rim) :
      E.k (0,r) = 1 ∧ φr E r = 0 ∧ φu E r = 0 := by
    have h := hGeom.incoming r (hGeom.rim ▸ Ioc_subset_Icc_self hr)
    exact ⟨h.2.1,P.vacuum_bondiDerivatives hχ hz r hr⟩
  have hFormula := P.vacuum_polarRead_tensorT hχ hz H v j hj Y hY hY₀ hRaw
  have hEq := flatVacuum_polarProfile_eqOn v j hCoeff hF hFormula b hr
  have hAffine : E.affine b = b :=
    (hGeom.incoming b (show b ∈ Icc 0 b from ⟨hb.le,le_rfl⟩)).2.2.2.2
  change F (E.affine b) = (if j.type = .polar then ScalarModel.Null.tensorT Y (E.affine b)
    else rawEven E H v j (E.affine b) 1) / Real.sqrt c.hbar at hEq
  rw [hAffine,ite_eq_left hp,ScalarModel.Null.tensorT,hYb,zero_sub] at hEq
  rw [hEq,div_eq_zero_iff,neg_eq_zero,mul_eq_zero]
  have hℏ : Real.sqrt c.hbar ≠ 0 := (Real.sqrt_pos.2 c.quantum).ne'
  have hTwo : (2:ℝ)/b ≠ 0 := div_ne_zero two_ne_zero hb.ne'
  simp [hℏ,hTwo]

end QG.Scalar.Laboratory
