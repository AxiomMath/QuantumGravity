import QG.Scalar.Fields.Newton.Spin.NewtonSpinStone
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadHessian

/-! The Hessian commutator from the translation law of coherent matrix elements. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private spinStone_eq_of_annular_tests from QG.Scalar.Fields.Newton.Spin.NewtonSpinStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

local notation "CoreJ(" c ")" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
local notation "EndJ(" c ")" => Module.End ℂ CoreJ(c)

/-- For a symmetric joint-core operator the coherent translation law
determines the displaced action on the full core. -/
theorem high_spin_hessian (c : Constants) {Q : EndJ(c)}
    {F : ValidAmp → ValidAmp → ℂ}
    (hSym : ∀ v w, ⟪(Q v).val, w.val⟫_ℂ = ⟪v.val, (Q w).val⟫_ℂ)
    (hColumn : ∀ a b : ValidAmp, ∀ v : CoreJ(c), v.val = completedSectors.expVec b.val →
      ⟪completedSectors.expVec a.val, (Q v).val⟫_ℂ =
        F a b * Complex.exp (pairAmp a.val b.val))
    {x g : Amp} (hx : Amplitude x) (hg : Amplitude g)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) g))
    (hF : ∀ a b : ValidAmp,
      F ⟨a.val+x, amplitude_add a.2 hx⟩ ⟨b.val+x, amplitude_add b.2 hx⟩ - F a b =
        (-Complex.I) * (pairAmp a.val g - pairAmp g b.val) + (((pairAmp x g).im : ℝ) : ℂ)) :
    BroadHessian c x g Q := by
  obtain ⟨R, hR⟩ := broad_joint_line c hg hw
  refine ⟨R, hR, ?_⟩
  intro D hD
  obtain ⟨A, hA, hGraph⟩ := hR.action
  let S := completedSectors
  let U := S.displacement x
  let r := (pairAmp x g).im
  let P : EndJ(c) := Q + R + (r : ℂ) • 1
  let Y (v : CoreJ(c)) := U.symm (Q (D v)).val
  have hMove (u v : completedHilbert.E) : ⟪u, U.symm v⟫_ℂ = ⟪U u, v⟫_ℂ := by
    simpa only [U.apply_symm_apply] using (U.inner_map_map u (U.symm v)).symm
  have hMoveLeft (u v : completedHilbert.E) : ⟪U.symm u, v⟫_ℂ = ⟪u, U v⟫_ℂ := by
    simpa only [U.apply_symm_apply] using (U.inner_map_map (U.symm u) v).symm
  have hSymY (v w : CoreJ(c)) : ⟪Y v, w.val⟫_ℂ = ⟪v.val, Y w⟫_ℂ := by
    change ⟪U.symm (Q (D v)).val, w.val⟫_ℂ = ⟪v.val, U.symm (Q (D w)).val⟫_ℂ
    rw [hMoveLeft, hMove, ← hD v, ← hD w]
    exact hSym (D v) (D w)
  have hSymR (v w : CoreJ(c)) : ⟪(R v).val, w.val⟫_ℂ = ⟪v.val, (R w).val⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint (A.real id measurable_id)) (hGraph v) (hGraph w)
  have hP (v : CoreJ(c)) : (P v).val = (Q v).val + (R v).val + (r : ℂ) • v.val := rfl
  have hSymP (v w : CoreJ(c)) : ⟪(P v).val, w.val⟫_ℂ = ⟪v.val, (P w).val⟫_ℂ := by
    simp only [hP, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hSym, hSymR]
  let shifted (a : ValidAmp) : ValidAmp := ⟨a.val + x, amplitude_add a.2 hx⟩
  let phase (a : ValidAmp) := shiftCoeff x a.val
  have hU (a : ValidAmp) : U (S.expVec a.val) = phase a • S.expVec (shifted a).val := by
    simpa only [U, phase, shifted, add_comm x a.val] using S.ordinary hx a.2
  have hConj (a b : ValidAmp) (v : CoreJ(c)) (hv : v.val = S.expVec b.val) :
      ⟪S.expVec a.val, Y v⟫_ℂ = F (shifted a) (shifted b) * Complex.exp (pairAmp a.val b.val) := by
    have hDv : (D v).val = phase b • S.expVec (shifted b).val := by
      rw [hD, hv, hU]
    have hp : phase b ≠ 0 := Complex.exp_ne_zero _
    let v' : CoreJ(c) := (phase b)⁻¹ • D v
    have hv' : v'.val = S.expVec (shifted b).val := by
      change (phase b)⁻¹ • (D v).val = _
      rw [hDv, smul_smul, inv_mul_cancel₀ hp, one_smul]
    have hCore : D v = phase b • v' := by
      apply Subtype.ext
      change (D v).val = phase b • v'.val
      rw [hv']
      exact hDv
    have hImage : (Q (D v)).val = phase b • (Q v').val := by
      rw [hCore, map_smul]
      rfl
    have hOverlap : (conj (phase a) * phase b) *
        Complex.exp (pairAmp (shifted a).val (shifted b).val) = Complex.exp (pairAmp a.val b.val) := by
      have h := U.inner_map_map (S.expVec a.val) (S.expVec b.val)
      rwa [hU a, hU b, inner_smul_left, inner_smul_right, ← mul_assoc,
        S.coherent_pair (shifted a).2 (shifted b).2, S.coherent_pair a.2 b.2] at h
    change ⟪S.expVec a.val, U.symm (Q (D v)).val⟫_ℂ = _
    rw [hMove, hU a, hImage, inner_smul_left, inner_smul_right, hColumn _ _ v' hv']
    calc
      _ = F (shifted a) (shifted b) * ((conj (phase a) * phase b) *
          Complex.exp (pairAmp (shifted a).val (shifted b).val)) := by ring
      _ = _ := by rw [hOverlap]
  have hStone (a b : ValidAmp) (v : CoreJ(c)) (hv : v.val = S.expVec b.val) :
      ⟪S.expVec a.val, (R v).val⟫_ℂ = (-Complex.I) *
        (pairAmp a.val g - pairAmp g b.val) * Complex.exp (pairAmp a.val b.val) := by
    obtain ⟨y, hy, hyMat⟩ := ordinary_graph S hg b.2 hA
    have hRv := hGraph v
    rw [hv] at hRv
    rw [graphUnique hRv hy]
    exact hyMat a.2
  have hTest (b : ValidAmp) (v : CoreJ(c)) (hv : v.val = S.expVec b.val) : Y v = (P v).val := by
    apply spinStone_eq_of_annular_tests S c.quantum
    intro z _
    let a : ValidAmp := ⟨amplitude c.hbar z, amplitude_valid c.quantum z⟩
    change ⟪S.expVec a.val, Y v⟫_ℂ = ⟪S.expVec a.val, (P v).val⟫_ℂ
    have hDelta := hF a b
    change F (shifted a) (shifted b) - F a b =
      (-Complex.I) * (pairAmp a.val g - pairAmp g b.val) + (r : ℂ) at hDelta
    rw [hConj a b v hv, hP, inner_add_right, inner_add_right, inner_smul_right,
      hColumn a b v hv, hStone a b v hv, hv, S.coherent_pair a.2 b.2]
    linear_combination hDelta * Complex.exp (pairAmp a.val b.val)
  have hAll (v : CoreJ(c)) : Y v = (P v).val := by
    apply spinStone_eq_of_annular_tests S c.quantum
    intro z hz
    let a : ValidAmp := ⟨amplitude c.hbar z, amplitude_valid c.quantum z⟩
    let w : CoreJ(c) := ⟨S.expVec a.val, newton_spin_bounded_mem S c.quantum z hz⟩
    change ⟪w.val, Y v⟫_ℂ = ⟪w.val, (P v).val⟫_ℂ
    rw [← hSymY, hTest a w rfl, hSymP]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (Q (D v)).val = (D (P v)).val
  calc
    _ = U (Y v) := (U.apply_symm_apply _).symm
    _ = _ := by rw [hAll, hD]

end QG.Scalar.Fields
