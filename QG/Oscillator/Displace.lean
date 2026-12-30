import QG.Oscillator.Schrodinger
import QG.Oscillator.Schwartz

/-! Weyl displacements on the Schwartz domain and their action on the canonical generators. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace LineDeriv

namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private def displacementPhase (hbar : ℝ) (q p : Coord n) (x : Coord n) : ℂ :=
  Complex.exp (Complex.I * (⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / hbar : ℝ))

private theorem displacementPhase_temperate (hbar : ℝ) (q p : Coord n) :
    (displacementPhase hbar q p).HasTemperateGrowth := by
  have h : (fun x : Coord n => ⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / hbar).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    fun_prop
  convert Complex.hasTemperateGrowth_exp_mul_I.comp h using 1
  funext x
  simp only [displacementPhase, Function.comp_apply, mul_comm Complex.I]

/-- The Weyl displacement on the Schwartz space. -/
def schwartzDisp (hbar : ℝ) (q p : Coord n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (displacementPhase hbar q p) (SchwartzMap.compSubConstCLM ℂ q f)

theorem schwartzDisp_apply (hbar : ℝ) (q p : Coord n) (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    schwartzDisp hbar q p f x =
      Complex.exp (Complex.I * (⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / hbar : ℝ)) * f (x - q) := by
  rw [schwartzDisp, SchwartzMap.smulLeftCLM_apply_apply (displacementPhase_temperate hbar q p),
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul]
  rfl

theorem schwartzDisp_toLp (hbar : ℝ) (q p : Coord n) (f : SchwartzMap (Coord n) ℂ) :
    (schwartzDisp hbar q p f).toLp 2 volume = weylCoord hbar q p (f.toLp 2 volume) := by
  apply Lp.ext
  have hshift : ∀ᵐ x ∂volume, f.toLp 2 volume (x - q) = f (x - q) :=
    Filter.EventuallyEq.comp_tendsto (f.coeFn_toLp 2 volume)
      (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
  filter_upwards [(schwartzDisp hbar q p f).coeFn_toLp 2 volume,
    weylCoord_apply hbar q p (f.toLp 2 volume), hshift] with x hf hw ht
  rw [hf, hw, ht, schwartzDisp_apply]

theorem schwartzDisp_add (hbar : ℝ) (q p : Coord n) (f g : SchwartzMap (Coord n) ℂ) :
    schwartzDisp hbar q p (f + g) = schwartzDisp hbar q p f + schwartzDisp hbar q p g := by
  simp only [schwartzDisp, map_add]

theorem schwartzDisp_smul (hbar : ℝ) (q p : Coord n) (c : ℂ) (f : SchwartzMap (Coord n) ℂ) :
    schwartzDisp hbar q p (c • f) = c • schwartzDisp hbar q p f := by
  simp only [schwartzDisp, map_smul]

theorem schwartzCanonical_add (hbar : ℝ) (v : Variable n) (f g : SchwartzMap (Coord n) ℂ) :
    schwartzCanonical hbar v (f + g) = schwartzCanonical hbar v f + schwartzCanonical hbar v g := by
  cases v with
  | inl i => simp only [schwartzCanonical, map_add]
  | inr i => simp only [schwartzCanonical, LineDeriv.lineDerivOp_add, smul_add]

theorem schwartzCanonical_smul (hbar : ℝ) (v : Variable n) (c : ℂ) (f : SchwartzMap (Coord n) ℂ) :
    schwartzCanonical hbar v (c • f) = c • schwartzCanonical hbar v f := by
  cases v with
  | inl i => simp only [schwartzCanonical, map_smul]
  | inr i =>
    simp only [schwartzCanonical, LineDeriv.lineDerivOp_smul]
    exact smul_comm _ _ _

/-- The real shift in one canonical coordinate contributed by the displacement. -/
def offset (q p : Coord n) (v : Variable n) : ℝ := Sum.elim (fun i => q i) (fun i => p i) v

private theorem displacementPhase_fderiv_single (hbar : ℝ) (q p x : Coord n) (i : Fin n) :
    fderiv ℝ (displacementPhase hbar q p) x (EuclideanSpace.single i 1) =
      displacementPhase hbar q p x * (Complex.I * ((p i : ℝ) / hbar : ℝ)) := by
  have hinner := ((innerSL ℝ p).hasFDerivAt.comp x
    (hasFDerivAt_sub_const (𝕜 := ℝ) ((2 : ℝ)⁻¹ • q))).mul_const hbar⁻¹
  have hphase := ((Complex.ofRealCLM.hasFDerivAt.comp x hinner).const_mul Complex.I).cexp
  have hf := hphase.fderiv
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply] at hf
  unfold displacementPhase
  simp only [div_eq_mul_inv]
  rw [hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul]
  rw [show (starRingEnd ℝ) (p i) = p i from rfl, mul_comm hbar⁻¹]

/-- Displacement conjugates each canonical generator to that generator plus its scalar shift. -/
theorem schwartzCanonical_disp (hh : 0 < hbar) (q p : Coord n) (v : Variable n)
    (f : SchwartzMap (Coord n) ℂ) :
    schwartzCanonical hbar v (schwartzDisp hbar q p f) =
      schwartzDisp hbar q p (schwartzCanonical hbar v f + (offset q p v : ℂ) • f) := by
  ext x
  rw [schwartzCanonical_apply, schwartzDisp_apply, add_apply, schwartzCanonical_apply, smul_apply, smul_eq_mul]
  cases v with
  | inl i =>
    simp only [canonical, schwartzDisp_apply, offset, Sum.elim_inl, PiLp.sub_apply, Complex.ofReal_sub]
    ring
  | inr i =>
    have hf : (schwartzDisp hbar q p f : Wave n) = displacementPhase hbar q p * ((f : Wave n) ∘ fun y => y - q) :=
      funext (schwartzDisp_apply hbar q p f)
    have hshift := (f.hasFDerivAt (x - q)).comp x (hasFDerivAt_sub_const (𝕜 := ℝ) q)
    have hd := (displacementPhase_temperate hbar q p).1.differentiable (by simp)
    change -Complex.I * (hbar : ℂ) * fderiv ℝ (schwartzDisp hbar q p f : Wave n) x (EuclideanSpace.single i 1) =
      displacementPhase hbar q p x * (-Complex.I * (hbar : ℂ) *
        fderiv ℝ (f : Wave n) (x - q) (EuclideanSpace.single i 1) + (p i : ℂ) * f (x - q))
    rw [hf, fderiv_mul (hd x) hshift.differentiableAt, add_apply, smul_apply, smul_apply,
      displacementPhase_fderiv_single, hshift.fderiv]
    simp only [smul_eq_mul, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    ring_nf
    rw [Complex.I_sq]
    ring

end QG.Oscillator
