import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

/-! Exact polar determinant on the original registered vacuum face. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (ModeIndex angular polarA dot2 Completion Seed)
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {D : QG.Canonical.Null.Diamond e b 0}

open QG.Canonical.Null (φr φu polarW polarC polarG polarM polarB polarJ Strict)

private theorem flatVacuum_angular_nonneg (j : ModeIndex) (hj : 2 ≤ j.degree) :
    0 ≤ angular j * (angular j - 2) := by
  have hjr : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have hdeg : 0 ≤ (j.degree : ℝ) := by positivity
  have hAngular : 2 ≤ angular j := by
    unfold angular
    nlinarith [mul_nonneg hdeg (sub_nonneg.mpr hjr)]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hAngular)

private theorem flatVacuum_polarMatrix {a r : ℝ} (ha : 0 ≤ a*(a-2))
    (hk : D.k (0,r) = 1) (hV : D.V (0,r) = r) (hφr : φr D r = 0) (hφu : φu D r = 0) :
    polarM D a r = !![(polarA c a)^2*r^2,(polarA c a)^2*r;
      -((polarA c a)^2*r),0] := by
  have hA : (polarA c a)^2 = a*(a-2)/c.gamma :=
    Real.sq_sqrt (div_nonneg ha (QG.Geometry.gamma_pos c).le)
  have hW : polarW D a r = (polarA c a)^2*r := by
    unfold polarW
    rw [hk,hV,hφr,hA]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarM,dot2,Fin.sum_univ_two,polarC,polarG,hφr,hφu,hW]
  ring

/-- The exact canonical determinant, with the actual vacuum Bondi values. -/
theorem flatVacuum_polarDet {a r : ℝ} (ha : 0 ≤ a*(a-2))
    (hk : D.k (0,r) = 1) (hV : D.V (0,r) = r) (hφr : φr D r = 0) (hφu : φu D r = 0) :
    (polarM D a r).det = (polarA c a)^4*r^2 := by
  rw [flatVacuum_polarMatrix ha hk hV hφr hφu,Matrix.det_fin_two_of]
  ring

/-- Derivatives of the original vacuum scalar coefficient vanish as
ordinary two-sided chart derivatives, including at the marked rim. -/
theorem SeedDiamondRawInputs.vacuum_bondiDerivatives {τ : ℝ} (P : SeedDiamondRawInputs e 0 τ b)
    {χ : Test} {shape : ℝ} (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let E := P.realize hχ hz
    ∀ r ∈ Ioc 0 E.rim, φr E r = 0 ∧ φu E r = 0 := by
  intro E r hr
  obtain ⟨δ,hδ,_,hFields,_⟩ := P.vacuum_incoming
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hs : r ∈ P.S := P.arc (Ioc_subset_Icc_self hr)
  have hR : (fun s => E.φ (0,s)) =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [(P.open_s.inter isOpen_Ioi).mem_nhds (show r ∈ P.S ∩ Ioi 0 from ⟨hs,hr.1⟩)]
      with s h
    exact (hFields 0 h0 s h.1 h.2.le).2.2.2
  have hU : (fun u => E.φ (u,r)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with u hu
    exact (hFields u hu r hs hr.1.le).2.2.2
  exact ⟨hR.deriv_eq.trans (deriv_const _ _),hU.deriv_eq.trans (deriv_const _ _)⟩

/-- The exact determinant permits the sharp constant one in the flat
canonical inverse, independently of angular degree and marked radius. -/
theorem SeedDiamondRawInputs.vacuum_strict {τ : ℝ} (P : SeedDiamondRawInputs e 0 τ b)
    {χ : Test} {shape : ℝ} (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    {C : ℝ} (hC : 1 ≤ C) :
    Strict (P.realize hχ hz) C false := by
  let E := P.realize hχ hz
  have hGeom := P.vacuum_face hχ hz
  refine ⟨hC,fun r hr => ⟨by simp,?_⟩⟩
  intro j hj
  have hr' : r ∈ Ioc 0 b := hGeom.rim ▸ hr
  obtain ⟨_,hk,hV,_,_⟩ := hGeom.incoming r (Ioc_subset_Icc_self hr')
  obtain ⟨hφr,hφu⟩ := P.vacuum_bondiDerivatives hχ hz r hr
  dsimp only
  rw [flatVacuum_polarDet (D := E) (flatVacuum_angular_nonneg j hj) hk hV hφr hφu]
  have h0 : 0 ≤ (polarA c (angular j))^4*r^2 := by positivity
  exact ⟨div_le_self h0 hC,by simpa only [mul_assoc] using le_mul_of_one_le_left h0 hC⟩

end QG.Scalar.Laboratory
