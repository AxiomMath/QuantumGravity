import QG.Scalar.BlackHoles.Records.OpticalTransport.PhysicalBeltLeg
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedWaveDifferential
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

/-! Exact Gram and normalization of the finite physical optical carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint_inner)
open QG.Scalar.Evaporation (mode_pair)
open QG.Scalar.Scattering (wave_extensionality)
open private beltLength_pos beltLegPoint positiveBand_memLp' from
  QG.Scalar.BlackHoles.Records.OpticalTransport.PhysicalBeltLeg
open private screened_amplitude from QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedWaveDifferential
open private occupationList occupationNormalization occupationWave
  occupationWave_representatives from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {c : Constants} {d : Mesh} {R : ℝ} {a : Aperture d R}

/-- Inner products preserve the radial Gram inside a harmonic and vanish
between distinct harmonics, for arbitrary columns of the installed belt. -/
theorem physicalBeltSynthesis_inner (c : Constants) (H : Harmonics)
    (O : Optics a) (i j : ModeIndex) (v w : (Dits O.n).E) :
    ⟪physicalBeltSynthesis c H i O v, physicalBeltSynthesis c H j O w⟫_ℂ =
      if i = j then ⟪v, w⟫_ℂ else 0 := by
  change ⟪beltLegPoint c H i (positiveBand_memLp' (O.unit v v).2),
    beltLegPoint c H j (positiveBand_memLp' (O.unit w w).2)⟫_ℂ = _
  rw [beltLegPoint, beltLegPoint, amplitudePoint_inner, dilate_pair (beltLength_pos c),
    mode_pair, (O.unit v w).1]

/-- The ordered tensor on the original Hilbert space gives precisely the
normalized pure occupation after multiplying by its occupation factorial.
This includes the empty occupation and repeated labels. -/
theorem normalizedOccupiedProduct_eq_visit (x : Realized c) {ι : Type} [DecidableEq ι]
    (v : ι → amplitudeSpace)
    (hv : ∀ i j, pairAmp (frameRep (v i)) (frameRep (v j)) = if i = j then 1 else 0)
    (b : ι →₀ ℕ) :
    occupationNormalization b • occupiedProduct x (occupationList b).length
      (fun j => v ((occupationList b).get j)) =
    QG.Scalar.Microscopic.visitOccupationVector (QG.Scalar.Microscopic.visitSectors x)
      (fun i => frameRep (v i)) (fun i => screened_amplitude (v i)) hv b := by
  let S := QG.Scalar.Microscopic.visitSectors x
  let f := fun i => frameRep (v i)
  let n := (occupationList b).length
  let V := occupiedProduct x n (fun j => v ((occupationList b).get j))
  let z := occupationNormalization b
  have h := occupiedProduct_wave x (fun j => v ((occupationList b).get j))
  have he := occupationWave_representatives S f (fun i => screened_amplitude (v i)) hv b
  change z • V = QG.Scalar.Microscopic.visitOccupationVector S f _ hv b
  apply wave_extensionality x.F
  intro m
  have hsm := S.wave_smul m z V
  change x.F.wave m (z • V) =ᵐ[volume] z • x.F.wave m V at hsm
  by_cases hm : m = n
  · subst m
    exact hsm.trans ((h.1.const_smul z).trans he.1.symm)
  · refine hsm.trans ?_
    have hz := (h.2 m (Ne.symm hm)).const_smul z
    rw [smul_zero] at hz
    exact hz.trans (he.2 m hm).symm

private theorem frameRep_pair (v w : amplitudeSpace) :
    pairAmp (frameRep v) (frameRep w) = ⟪v,w⟫_ℂ := by
  have repr (u : amplitudeSpace) :
      QG.Scalar.Geometry.amplitudePoint (screened_amplitude u) = u := by
    apply Subtype.ext
    exact frameRep_ext (frameRep_ampLp (screened_amplitude u))
  rw [← amplitudePoint_inner (screened_amplitude v) (screened_amplitude w),
    repr, repr]

/-- For orthonormal one-particle columns in the original Hilbert space,
the normalized physical occupations have exact Kronecker Gram. -/
theorem normalizedOccupiedProduct_inner (x : Realized c) {ι : Type} [DecidableEq ι]
    (v : ι → amplitudeSpace) (hv : Orthonormal ℂ v) (b e : ι →₀ ℕ) :
    ⟪occupationNormalization b • occupiedProduct x (occupationList b).length
        (fun j => v ((occupationList b).get j)),
      occupationNormalization e • occupiedProduct x (occupationList e).length
        (fun j => v ((occupationList e).get j))⟫_ℂ = if b = e then 1 else 0 := by
  have h (i j : ι) : pairAmp (frameRep (v i)) (frameRep (v j)) =
      if i = j then 1 else 0 := by
    rw [frameRep_pair]
    exact (orthonormal_iff_ite.mp hv) i j
  rw [normalizedOccupiedProduct_eq_visit x v h, normalizedOccupiedProduct_eq_visit x v h,
    QG.Scalar.Microscopic.visitOccupationVector_inner]

/-- The product of the physical harmonic list and the radial basis gives
an exact orthonormal one-particle family on the mounted carrier. -/
theorem physicalBeltBasis_orthonormal (c : Constants) (H : Harmonics)
    (O : Optics a) :
    Orthonormal ℂ (fun i : ModeIndex × Fin O.n => physicalBeltSynthesis c H i.1 O (ket i.2)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [physicalBeltSynthesis_inner]
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h]
    have hi := (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin O.n) ℂ).orthonormal) i.2 j.2
    exact hi.trans (if_congr ⟨fun h' => Prod.ext h h', congrArg Prod.snd⟩ rfl rfl)
  · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg Prod.fst e)]

end QG.Scalar.Records
