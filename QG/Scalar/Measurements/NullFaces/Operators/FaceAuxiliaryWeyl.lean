import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryOccupation
import QG.Scalar.Fields.Operators.Lines

/-! The copied Weyl line is the restriction of the ordinary Fock displacement. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

open private faceCoherentSpace faceSwap_map_mem_of_total from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

variable {H : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

private theorem faceSelected_exp_sectors (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    F.expVec f = (faceFockSectors F).expVec f := by
  apply (faceFockSectors F).ext
  intro n
  exact (F.exponential f hf n).trans ((faceFockSectors F).exponential hf n).symm

private theorem faceSelected_displacement_sectors (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    F.D f = (faceFockSectors F).displacement f := by
  apply unitaryOnTotal (faceFock_coherent_total F)
  rintro ⟨g,hg⟩
  change F.D f (F.expVec g) = (faceFockSectors F).displacement f (F.expVec g)
  calc
    _ = shiftCoeff f g • F.expVec (f + g) := F.ordinary f g hf hg
    _ = _ := by
      rw [faceSelected_exp_sectors F (amplitude_add hf hg), faceSelected_exp_sectors F hg,
        (faceFockSectors F).ordinary hf hg]

private theorem faceModeWave_add_single (c : s → ℂ) (i : s) (z : ℂ) :
    faceModeWave u s (Function.update c i (z + c i)) = z • u i + faceModeWave u s c := by
  have h : Function.update c i (z + c i) = fun j => (if j = i then z else 0) + c j := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [h, faceModeWave, faceModeWave]
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

variable (F : Fock H hbar) (hu : ∀ j, Amplitude (u j)) (i : s) (z : ℂ)

include hu in
private theorem faceAuxiliaryAmbient_mem (t : ℝ) (x : (faceSelectedFock F u s).E) :
    (faceFockSectors F).displacement (t • (z • u i)) (x : H.E) ∈
      faceCoherentSpace (fun c : s → ℂ => F.expVec (faceModeWave u s c)) := by
  let g := fun c : s → ℂ => F.expVec (faceModeWave u s c)
  let S := faceCoherentSpace g
  let f := t • (z • u i)
  have hf : Amplitude f := amplitude_smul (t : ℂ) (amplitude_smul z (hu i))
  apply faceSwap_map_mem_of_total (faceSelectedExp_total F u s)
    ((unitaryOp ((faceFockSectors F).displacement f)).comp S.subtypeL) S
    (Submodule.isClosed_topologicalClosure _) _ x
  intro c
  change (faceFockSectors F).displacement f (F.expVec (faceModeWave u s c)) ∈ S
  rw [← faceSelected_displacement_sectors F hf, F.ordinary _ _ hf (faceModeWave_valid hu c)]
  apply S.smul_mem
  have he : f + faceModeWave u s c = faceModeWave u s (Function.update c i ((t : ℂ) * z + c i)) := by
    rw [faceModeWave_add_single]
    change (t : ℂ) • (z • u i) + _ = _
    rw [smul_smul]
  rw [he]
  exact (faceSelectedExp F u s _).2

/-- Ordinary displacement along a single selected mode on the copied carrier. -/
def faceAuxiliaryWeyl (t : ℝ) : Unitary (faceSelectedFock F u s) (faceSelectedFock F u s) where
  toFun x := ⟨(faceFockSectors F).displacement (t • (z • u i)) (x : H.E),
    faceAuxiliaryAmbient_mem F hu i z t x⟩
  invFun x := ⟨(faceFockSectors F).displacement ((-t) • (z • u i)) (x : H.E),
    faceAuxiliaryAmbient_mem F hu i z (-t) x⟩
  left_inv x := Subtype.ext (by
    change (faceFockSectors F).displacement ((-t) • (z • u i))
      ((faceFockSectors F).displacement (t • (z • u i)) (x : H.E)) = _
    rw [QG.Scalar.Fields.ordinary_line _ (amplitude_smul z (hu i)), neg_add_cancel,
      zero_smul, (faceFockSectors F).displacement_zero])
  right_inv x := Subtype.ext (by
    change (faceFockSectors F).displacement (t • (z • u i))
      ((faceFockSectors F).displacement ((-t) • (z • u i)) (x : H.E)) = _
    rw [QG.Scalar.Fields.ordinary_line _ (amplitude_smul z (hu i)), add_neg_cancel,
      zero_smul, (faceFockSectors F).displacement_zero])
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul _ _ _)
  norm_map' x := ((faceFockSectors F).displacement (t • (z • u i))).norm_map (x : H.E)

theorem faceAuxiliaryWeyl_group (t r : ℝ) (x : (faceSelectedFock F u s).E) :
    faceAuxiliaryWeyl F hu i z t (faceAuxiliaryWeyl F hu i z r x) =
      faceAuxiliaryWeyl F hu i z (t + r) x :=
  Subtype.ext (QG.Scalar.Fields.ordinary_line _ (amplitude_smul z (hu i)) t r (x : H.E))

theorem faceAuxiliaryWeyl_continuous (x : (faceSelectedFock F u s).E) :
    Continuous (fun t => faceAuxiliaryWeyl F hu i z t x) := by
  exact (QG.Scalar.Fields.ordinary_continuous _ (amplitude_smul z (hu i)) (x : H.E)).subtype_mk _

/-- The canonical Stone spectrum of the copied one-mode Weyl line. -/
def faceAuxiliarySpectrum : Spectrum (faceSelectedFock F u s) :=
  (stone_exists _ (faceAuxiliaryWeyl_group F hu i z) (faceAuxiliaryWeyl_continuous F hu i z)).choose

theorem faceAuxiliarySpectrum_stone :
    Stone (faceAuxiliarySpectrum F hu i z) (faceAuxiliaryWeyl F hu i z) :=
  (stone_exists _ (faceAuxiliaryWeyl_group F hu i z) (faceAuxiliaryWeyl_continuous F hu i z)).choose_spec

theorem faceAuxiliaryWeyl_exp
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0) (t : ℝ) (c : s → ℂ) :
    faceAuxiliaryWeyl F hu i z t (faceSelectedExp F u s c) =
      Complex.exp (-(t : ℂ) ^ 2 * (conj z * z) / 2 - (t : ℂ) * conj z * c i) •
        faceSelectedExp F u s (Function.update c i ((t : ℂ) * z + c i)) := by
  apply Subtype.ext
  let q := (t : ℂ) * z
  have hf : Amplitude (q • u i) := amplitude_smul q (hu i)
  change (faceFockSectors F).displacement ((t : ℂ) • (z • u i)) (F.expVec (faceModeWave u s c)) =
    _ • F.expVec (faceModeWave u s _)
  rw [smul_smul, ← faceSelected_displacement_sectors F hf, F.ordinary _ _ hf (faceModeWave_valid hu c)]
  rw [faceModeWave_add_single]
  congr 2
  rw [pair_smul_left, pair_smul_right, pair_smul_left, hOrtho i i, ite_eq_left rfl, mul_one,
    faceModeWave_coord hu hOrtho]
  simp only [q, map_mul, Complex.conj_ofReal]
  ring

end QG.Scalar.Laboratory
