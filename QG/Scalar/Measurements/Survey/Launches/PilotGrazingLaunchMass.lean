import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchApprox
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunch

/-! Two-sided mass estimates for the compact grazing launch on the annular cap. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped ContDiff InnerProductSpace Matrix SchwartzMap

open private launchWave_smooth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm

set_option autoImplicit false
set_option maxHeartbeats 1200000

def pilotGrazingLaunchTensor (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (b : ℂ) (l : ℝ) (y p : Space3) (i j : Axis) (z : Space3) : ℂ :=
  let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  ((l⁻¹:ℝ):ℂ)^6 * grazingCartesianTensor χ i j (fun x => a x *
    pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (MvPolynomial.C b)) x) z

private def launchMassWave (b : ℂ) (l : ℝ) (y p : Space3) : Space3 → ℂ :=
  let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (MvPolynomial.C b))

private theorem launchMass_error (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (b : ℂ) (i j : Axis)
    {V : ℝ} (hV : 0 ≤ V) :
    ∃ A ≥ (1 : ℝ), ∀ (l : ℝ) (y p : Space3), 1 ≤ l → χ.rOut ≤ ‖y‖ → a y = 1 → ‖p‖ ≤ V →
      let r := fun z => pilotGrazingLaunchTensor χ a b l y p i j z -
        grazingCubicSymbol y p i j * launchMassWave b l y p z
      Integrable (fun z => ‖r z‖^2) volume ∧
        (∫ z, ‖r z‖^2) ≤ (A * l⁻¹)^2 := by
  obtain ⟨_, A, hA, hApprox⟩ := pilotGrazingLaunchApprox χ i j a ha hc b 0 hV
  refine ⟨A, hA, fun l y p hl hy ha₁ hp => ?_⟩
  obtain ⟨P, hP₀, _, hE⟩ := hApprox y p hy hp
  have h := hE l hl
  dsimp only at h
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, hP₀, ha₁, pow_one] at h
  have hWave (z : Space3) :
      pilotGrazingWave l y (l^2 • p)
        (pilotGrazingEval (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ))
          (MvPolynomial.C (grazingCubicSymbol y p i j * b))) z =
            grazingCubicSymbol y p i j * launchMassWave b l y p z := by
    simp only [launchMassWave, pilotGrazingWave, pilotGrazingEval, MvPolynomial.eval_C]
    ring
  simp_rw [hWave] at h
  exact h

private theorem launchMass_sq_add (u v : ℂ) : ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private theorem launchMass_integral_pair (f g : Space3 → ℂ) (hf : Continuous f)
    (hg : Integrable (fun z => ‖g z‖^2) volume)
    (hr : Integrable (fun z => ‖f z - g z‖^2) volume) :
    let F := ∫ z, ‖f z‖^2
    let G := ∫ z, ‖g z‖^2
    let R := ∫ z, ‖f z - g z‖^2
    Integrable (fun z => ‖f z‖^2) volume ∧
      F ≤ 2*G + 2*R ∧ G ≤ 2*F + 2*R := by
  have hUpper (z : Space3) : ‖f z‖^2 ≤ 2*‖g z‖^2 + 2*‖f z-g z‖^2 := by
    simpa only [add_comm (g z), sub_add_cancel] using launchMass_sq_add (g z) (f z-g z)
  have hLower (z : Space3) : ‖g z‖^2 ≤ 2*‖f z‖^2 + 2*‖f z-g z‖^2 := by
    simpa only [add_comm (f z), sub_add_cancel, norm_sub_rev (g z)] using
      launchMass_sq_add (f z) (g z-f z)
  have hG := hg.const_mul 2
  have hR := hr.const_mul 2
  have hF : Integrable (fun z => ‖f z‖^2) volume := by
    refine (hG.add hR).mono' (hf.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using hUpper z
  refine ⟨hF, ?_, ?_⟩
  · calc
      _ ≤ ∫ z, 2*‖g z‖^2 + 2*‖f z-g z‖^2 := integral_mono hF (hG.add hR) hUpper
      _ = _ := by rw [integral_add hG hR, integral_const_mul, integral_const_mul]
  · have hF₂ := hF.const_mul 2
    calc
      _ ≤ ∫ z, 2*‖f z‖^2 + 2*‖f z-g z‖^2 := integral_mono hg (hF₂.add hR) hLower
      _ = _ := by rw [integral_add hF₂ hR, integral_const_mul, integral_const_mul]

private theorem launchMass_symbol_upper {V w : ℝ} (hV : 0 ≤ V) (hw : 0 ≤ w)
    {y p : Space3} (hy : 0 < ‖y‖) (hp : 0 < ‖p‖) (hyV : ‖y‖ ≤ V) (hpV : ‖p‖ ≤ V)
    (hAngle : 1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2 ≤ V*w) :
    grazingFrobeniusSq (grazingCubicSymbol y p) ≤ (2 * V^12) * w^2 := by
  have hY := norm_pos_iff.mp hy
  have hEq : ‖grazingAngularPart y p‖^2 =
      ‖p‖^2 * (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2) := by
    rw [grazingAngularPart_norm_sq hY p, grazingUnitRadius, real_inner_smul_left]
    field_simp [hy.ne', hp.ne']
  have hAngular : ‖grazingAngularPart y p‖^2 ≤ V^3*w := by
    rw [hEq]
    calc
      _ ≤ ‖p‖^2 * (V*w) := mul_le_mul_of_nonneg_left hAngle (sq_nonneg _)
      _ ≤ V^2 * (V*w) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hpV _) (mul_nonneg hV hw)
      _ = _ := by ring
  rw [grazingCubicSymbol_frobenius_sq hY p]
  calc
    _ = 2 * ‖y‖^4 * ‖p‖^2 * (‖grazingAngularPart y p‖^2)^2 := by ring
    _ ≤ 2 * V^4 * V^2 * (V^3*w)^2 := by gcongr
    _ = _ := by ring

/-- The launch has mass comparable to the squared opening parameter
when the inverse launch scale is sufficiently small relative to that opening. -/
theorem pilotGrazingLaunchMass (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {c β V : ℝ} (hc' : 0 < c) (hβ : 0 < β) (hV : 1 ≤ V) :
    ∃ b > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ (l w : ℝ) (y p : Space3),
      1 ≤ l → 0 < w → K ≤ l*w → χ.rOut ≤ ‖y‖ → ‖y‖ ≤ V → a y = 1 →
      c ≤ ‖p‖ → ‖p‖ ≤ V →
      (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2) ∈ Set.Icc (β*w) (V*w) →
      let f := pilotGrazingLaunchTensor χ a (b:ℂ) l y p
      let m := ∑ i, ∑ j, ∫ z, ‖f i j z‖^2
      (∀ i j, Integrable (fun z => ‖f i j z‖^2) volume) ∧
        (w/K)^2 ≤ m ∧ m ≤ (K*w)^2 ∧
        ∀ i j, ‖grazingCubicSymbol y p i j‖ ≤ K*w := by
  obtain ⟨b, hb, _, _, _, hLaunch⟩ := pilotGrazingLaunch
  have hV₀ := zero_le_one.trans hV
  choose A hA hError using fun i j => launchMass_error χ a ha hc (b : ℂ) i j hV₀
  let A₀ : ℝ := max 1 (∑ i : Axis, ∑ j : Axis, A i j)
  have hAij (i j : Axis) : A i j ≤ A₀ := by
    have hApos (r t : Axis) : 0 ≤ A r t := zero_le_one.trans (hA r t)
    refine (Finset.single_le_sum (fun t _ => hApos i t) (Finset.mem_univ j)).trans ?_
    exact (Finset.single_le_sum
      (fun r _ => Finset.sum_nonneg fun t _ => hApos r t) (Finset.mem_univ i)).trans (le_max_right _ _)
  let L := 2 * χ.rOut^4 * c^6 * β^2
  have hL : 0 < L := by dsimp [L]; positivity [χ.rOut_pos]
  let α := Real.sqrt L / 2
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr hL) (by norm_num)
  have hLα : L = 4*α^2 := by
    dsimp [α]
    rw [div_pow, Real.sq_sqrt hL.le]
    ring
  let U := 2 * V^12
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let T := Real.sqrt (2*U + 2*α^2)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hT₂ : T^2 = 2*U + 2*α^2 := Real.sq_sqrt (by positivity)
  let K := max 1 (max (3*A₀/α) (max α⁻¹ T))
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKsmall : 3*A₀/α ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKinv : α⁻¹ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKT : T ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨b, hb, K, hK, ?_⟩
  intro l w y p hl₁ hw hScale hy hyV ha₁ hp hpV hAngle
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  have hSmall : A₀*l⁻¹ ≤ α*w/3 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hl).mpr
    have h := (div_le_iff₀ hα).mp (hKsmall.trans hScale)
    calc
      A₀ = (3*A₀)/3 := by ring
      _ ≤ (l*w*α)/3 := div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by ring
  let f := pilotGrazingLaunchTensor χ a (b:ℂ) l y p
  let m := ∑ i, ∑ j, ∫ z, ‖f i j z‖^2
  let S := grazingFrobeniusSq (grazingCubicSymbol y p)
  have hS₁ : L*w^2 ≤ S := by
    have h := grazingCubicSymbol_annular_lower (K := 1) χ.rOut_pos hc' hβ zero_lt_one hw.le hy
      (by simpa only [mul_one] using hp) hAngle.1
    simpa only [L, S, one_pow, one_mul] using h
  have hS₂ : S ≤ U*w^2 :=
    launchMass_symbol_upper hV₀ hw.le (χ.rOut_pos.trans_le hy) (hc'.trans_le hp) hyV hpV hAngle.2
  obtain ⟨g, hg, hgnorm, _⟩ := hLaunch l hl y p
  let g₀ := launchMassWave (b:ℂ) l y p
  have hg₀ : (g : Space3 → ℂ) = g₀ := funext hg
  have hgInt : Integrable (fun z => ‖g₀ z‖^2) volume := by
    rw [← hg₀]
    exact (g.memLp 2 (volume : Measure Space3)).integrable_norm_pow (by decide)
  have hgNorm : (∫ z, ‖g₀ z‖^2) = 1 := by rw [← hg₀, hgnorm]
  let lead (i j : Axis) : Space3 → ℂ := fun z => grazingCubicSymbol y p i j * g₀ z
  let E (i j : Axis) := ∫ z, ‖f i j z - lead i j z‖^2
  have hLead (i j : Axis) :
      Integrable (fun z => ‖lead i j z‖^2) volume ∧
        (∫ z, ‖lead i j z‖^2) = ‖grazingCubicSymbol y p i j‖^2 := by
    simp only [lead, norm_mul, mul_pow]
    exact ⟨hgInt.const_mul _, by rw [integral_const_mul, hgNorm, mul_one]⟩
  have hPair (i j : Axis) : Integrable (fun z => ‖f i j z‖^2) volume ∧
      (∫ z, ‖f i j z‖^2) ≤ 2*‖grazingCubicSymbol y p i j‖^2 + 2*E i j ∧
      ‖grazingCubicSymbol y p i j‖^2 ≤ 2*(∫ z, ‖f i j z‖^2) + 2*E i j := by
    have hWave : ContDiff ℝ ∞ g₀ := launchWave_smooth _ _ _ _ _
    have hF : Continuous (f i j) := continuous_const.mul
      (grazingCartesianTensor_smooth χ i j (ha.mul hWave)).continuous
    have h := launchMass_integral_pair (f i j) (lead i j) hF (hLead i j).1
      (hError i j l y p hl₁ hy ha₁ hpV).1
    dsimp only at h
    rwa [(hLead i j).2] at h
  let e := ∑ i : Axis, ∑ j : Axis, E i j
  have hErrorBound (i j : Axis) : E i j ≤ (α*w/3)^2 := by
    refine ((hError i j l y p hl₁ hy ha₁ hpV).2).trans ?_
    apply pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (hA i j)) (inv_nonneg.mpr hl.le)) _
    exact (mul_le_mul_of_nonneg_right (hAij i j) (inv_nonneg.mpr hl.le)).trans hSmall
  have he : e ≤ (α*w)^2 := by
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, (α*w/3)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hErrorBound i j
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  have hUpper : m ≤ 2*S + 2*e := by
    simp only [m, S, e, grazingFrobeniusSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hPair i j).2.1
  have hLower : S ≤ 2*m + 2*e := by
    simp only [m, S, e, grazingFrobeniusSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hPair i j).2.2
  have hLow : (α*w)^2 ≤ m := by
    rw [hLα] at hS₁
    nlinarith [hS₁, hLower, he]
  have hBound : (2*U + 2*α^2)*w^2 ≤ (K*w)^2 := by
    calc
      _ = (T*w)^2 := by rw [mul_pow, hT₂]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hT hw.le) (mul_le_mul_of_nonneg_right hKT hw.le) _
  refine ⟨fun i j => (hPair i j).1, ?_, ?_, ?_⟩
  · have hInv : K⁻¹ ≤ α := by
      rw [inv_le_comm₀ hKpos hα]
      exact hKinv
    rw [div_eq_mul_inv, mul_comm w]
    exact (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hKpos.le) hw.le)
      (mul_le_mul_of_nonneg_right hInv hw.le) _).trans hLow
  · refine hUpper.trans (le_trans ?_ hBound)
    nlinarith [hS₂, he]
  · intro i j
    have hEntry : ‖grazingCubicSymbol y p i j‖^2 ≤ S := by
      refine (Finset.single_le_sum (fun t _ => sq_nonneg ‖grazingCubicSymbol y p i t‖)
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum
        (fun r _ => Finset.sum_nonneg fun t _ => sq_nonneg ‖grazingCubicSymbol y p r t‖)
        (Finset.mem_univ i)
    apply le_of_sq_le_sq _ (mul_nonneg hKpos.le hw.le)
    refine hEntry.trans (hS₂.trans (le_trans ?_ hBound))
    gcongr
    linarith [sq_nonneg α]

end QG.Scalar.Measurements.Stations
