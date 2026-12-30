import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

/-! Exact displacement and Wick factors of the pulled-back entrance. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private response_square_dilate_displacement from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

theorem relativeEntry_dilate_strength_norm {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (b : ℝ) :
    normAmp (dilate L (b • f)) = |b| * normAmp f := by
  have hp : dilate L (b • f) = (b : ℂ) • dilate L f := dilate_smul_amp L (b : ℂ) f
  have hd := dilate_valid hL hf
  rw [hp, ← ampLp_norm (amplitude_smul _ hd), ampLp_smul _ hd, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, ampLp_norm hd]
  simp only [normAmp, dilate_pair hL]

/-- In the ordinary comoving frame the cut defect is one displaced Wick
defect. Both the affine displacement and the complex scalar phase appear
in the same order as in the exact cut Weyl. -/
theorem relativeEntry_cut_factor {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) :
    let U := S.scaling L
    let τ := -1 / c.hbar
    let P := A.form (shift (dilate L f))
    let Q := P.quadraticPart.pullback (dilationFrame hL)
    U.symm (A.W S B (dilate L f) S.vac) - S.displacement f S.vac =
      S.displacement f (wave τ P.r • U.symm (S.M (P.drift τ)
        (U (Q.action S B τ S.vac))) - S.vac) := by
  intro U τ P Q
  have hUq : U (Q.action S B τ S.vac) = P.quadraticPart.action S B τ S.vac := by
    have h := WickForm.action_dilation S B hL Q P.quadraticPart
      (fun _ _ => rfl) (fun _ => rfl) rfl τ S.vac
    rwa [S.scaling_vac hL] at h
  have hLift (z : H.E) :
      U.symm (S.displacement (dilate L f) z) = S.displacement f (U.symm z) := by
    apply U.injective
    rw [U.apply_symm_apply]
    change _ = S.scaling L (S.displacement f (U.symm z))
    rw [response_square_dilate_displacement S hL hf]
    change _ = S.displacement (dilate L f) (U (U.symm z))
    rw [U.apply_symm_apply]
  rw [Shear.W_apply, hLift, ← map_sub, hUq]
  change S.displacement f (U.symm (P.action S B τ S.vac) - S.vac) = _
  rw [P.action_split S B τ, map_smul]

/-- Add the two successive vector defects and the scalar phase in the
same shifted-energy graph. -/
theorem relativeEntry_wick_factor_defect {H : Hilbert} (E : Spectrum H) (m : ℕ)
    {o q v : H.E} {a : ℂ} {D Q C : ℝ}
    (ho : Graph (E.power m) o o) (hoNorm : ‖o‖ = 1) (ha : ‖a‖ = 1)
    (hq : E.graphBound m (q-o) Q) (hv : E.graphBound m (v-q) D)
    (hPhase : ‖a-1‖ ≤ C) : E.graphBound m (a • v - o) (D+Q+C) := by
  obtain ⟨zq, hzq, hqNorm⟩ := hq
  obtain ⟨zv, hzv, hvNorm⟩ := hv
  let z := a • zv + a • zq + (a-1) • o
  refine ⟨z, ?_, ?_⟩
  · have hv' := (E.power m).graph.smul_mem a (graphMem.mp hzv)
    have hq' := (E.power m).graph.smul_mem a (graphMem.mp hzq)
    have ho' := (E.power m).graph.smul_mem (a-1) (graphMem.mp ho)
    have h := graphMem.mpr ((E.power m).graph.add_mem ((E.power m).graph.add_mem hv' hq') ho')
    change Graph (E.power m) (a • (v-q) + a • (q-o) + (a-1) • o) z at h
    have hVec : a • (v-q) + a • (q-o) + (a-1) • o = a • v - o := by
      simp only [sub_smul, smul_sub, one_smul]
      abel
    exact hVec ▸ h
  · calc
      ‖z‖ ≤ ‖a • zv‖ + ‖a • zq‖ + ‖(a-1) • o‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖zv‖ + ‖zq‖ + ‖a-1‖ := by
        rw [norm_smul, norm_smul, norm_smul, ha, hoNorm, one_mul, one_mul, mul_one]
      _ ≤ D+Q+C := add_le_add (add_le_add hvNorm hqNorm) hPhase

end QG.Scalar.Fields
