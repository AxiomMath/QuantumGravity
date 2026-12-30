import QG.Scalar.Measurements.Area.Modular.AreaMonopolePhysicalLogitPolar
import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand
import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

/-! Ordinary scalar Weyl and number columns in the installed physical Fock space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private faceCoherentHilbert faceCoherentVector faceCoherent_total from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private test_amplitude from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
open private faceCoherent_congr from QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseCoherent

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

abbrev AreaMonopoleOneBody (B : FlatInverse e H I) (t : ℝ) :=
  areaMonopolePhysicalLogitComplexSpan B t

theorem areaMonopoleFockAmp_valid (B : FlatInverse e H I) (t : ℝ) (u : AreaMonopoleOneBody B t) :
    Amplitude (frameRep (u : RealFrameAmbient)) := by
  have hs : (↑(areaMonopolePhysicalLogitComplexSpan B t) : Set RealFrameAmbient) ⊆
      faceOneBodyBand univ := by
    have hspan : Submodule.span ℂ (range (areaMonopoleLogitTestPhysical B t)) ≤ faceOneBodyBand univ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, rfl⟩
      exact (faceAmpOfBand (areaInteriorMonopoleOrbit B f.1 t) (test_amplitude B t f)
        (Eventually.of_forall fun _ h => (h (mem_univ _)).elim)).2
    exact closure_minimal hspan (faceOneBodyBand_closed univ)
  exact faceOneBodyBand_valid (S := univ) ⟨u, hs u.property⟩

/-- The scalar factor inside the original Fock carrier, using the closed complex
span of the installed scalar interior amplitudes as its one-particle space. -/
noncomputable abbrev areaMonopoleFock (B : FlatInverse e H I) (t : ℝ) : Hilbert :=
  faceCoherentHilbert (fun u : AreaMonopoleOneBody B t => x.F.expVec (frameRep u))

/-- The actual physical exponential vector for a scalar one-particle class. -/
def areaMonopoleFockExp (B : FlatInverse e H I) (t : ℝ) (u : AreaMonopoleOneBody B t) :
    (areaMonopoleFock B t).E :=
  faceCoherentVector (fun v : AreaMonopoleOneBody B t => x.F.expVec (frameRep v)) u

theorem areaMonopoleFockExp_total (B : FlatInverse e H I) (t : ℝ) :
    QG.Recognition.Total (areaMonopoleFockExp B t) :=
  faceCoherent_total _

theorem areaMonopoleFockExp_inner (B : FlatInverse e H I) (t : ℝ) (u v : AreaMonopoleOneBody B t) :
    ⟪areaMonopoleFockExp B t u, areaMonopoleFockExp B t v⟫_ℂ = Complex.exp ⟪u, v⟫_ℂ := by
  change ⟪x.F.expVec (frameRep u), x.F.expVec (frameRep v)⟫_ℂ = _
  have hu := areaMonopoleFockAmp_valid B t u
  have hv := areaMonopoleFockAmp_valid B t v
  rw [faceFock_exp_pair x.F hu hv, ← ampLp_inner hu hv,
    frameRep_ext (frameRep_ampLp hu), frameRep_ext (frameRep_ampLp hv)]
  rfl

private theorem ordinary_vacuum_exp {f : Amp} (hf : Amplitude f) :
    x.F.D f x.F.o = Complex.exp (-pairAmp f f / 2) • x.F.expVec f := by
  rw [Fock.o, x.F.ordinary f 0 hf zero_amplitude, add_zero]
  simp [pairAmp]

private theorem ordinary_vacuum_inverse {f : Amp} (hf : Amplitude f) :
    (x.F.D f).symm x.F.o = x.F.D (-f) x.F.o := by
  apply (x.F.D f).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ordinary_vacuum_exp (amplitude_neg hf), map_smul,
    x.F.ordinary f (-f) hf (amplitude_neg hf), smul_smul, ← Complex.exp_add, add_neg_cancel]
  have hself : pairAmp (-f) (-f) = pairAmp f f := by
    rw [← ampLp_inner (amplitude_neg hf) (amplitude_neg hf), ampLp_neg hf, inner_neg_neg,
      ampLp_inner hf hf]
  have hcross : pairAmp f (-f) = -(pairAmp f f) := by
    rw [← ampLp_inner hf (amplitude_neg hf), ampLp_neg hf, inner_neg_right, ampLp_inner hf hf]
  rw [hself, hcross, show -pairAmp f f / 2 + (-pairAmp f f / 2 - -pairAmp f f) = 0 by ring,
    Complex.exp_zero, one_smul]
  rfl

/-- The real labels of the closed scalar span are precisely fixed by the
one-body Tomita graph. -/
theorem areaMonopoleFockRealLabel_fixed (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    ((u : AreaMonopoleOneBody B t), (u : AreaMonopoleOneBody B t)) ∈
      areaMonopolePhysicalLogitTomitaGraph B t := by
  rw [areaMonopolePhysicalLogitTomitaGraph_eq]
  refine ⟨((u : AreaMonopoleOneBody B t), 0), ⟨u.property, Submodule.zero_mem _⟩, ?_⟩
  change ((u : AreaMonopoleOneBody B t) + Complex.I • 0,
    (u : AreaMonopoleOneBody B t) - Complex.I • 0) = _
  simp

/-- With the manuscript's displacement convention, the adjoint column is
an exponential of the negative one-body label, with the same real normalizer. -/
theorem areaMonopoleFockWeyl_columns (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    let p : AreaMonopoleOneBody B t := u
    let f := frameRep p
    let a := Complex.exp (-pairAmp f f / 2)
    x.F.D f x.F.o = a • (areaMonopoleFockExp B t p : x.H.E) ∧
      (x.F.D f).symm x.F.o = a • (areaMonopoleFockExp B t (-p) : x.H.E) := by
  intro p f a
  have hf := areaMonopoleFockAmp_valid B t p
  refine ⟨ordinary_vacuum_exp hf, ?_⟩
  rw [ordinary_vacuum_inverse hf, ordinary_vacuum_exp (amplitude_neg hf)]
  have hp := (ampLp_neg hf)
  have hneg := areaMonopoleFockAmp_valid B t (-p)
  have hrep : frameRep ((-p : AreaMonopoleOneBody B t) : RealFrameAmbient) =ᵐ[volume] -f := by
    change frameRep (-(p : RealFrameAmbient)) =ᵐ[volume] -f
    calc
      _ =ᵐ[volume] frameRep (ampLp (-f)) := by rw [hp, frameRep_ext (frameRep_ampLp hf)]
      _ =ᵐ[volume] -f := frameRep_ampLp (amplitude_neg hf)
  have hself : pairAmp (-f) (-f) = pairAmp f f := by
    rw [← ampLp_inner (amplitude_neg hf) (amplitude_neg hf), ampLp_neg hf, inner_neg_neg,
      ampLp_inner hf hf]
  change _ = a • x.F.expVec (frameRep (-p : AreaMonopoleOneBody B t))
  rw [hself, ← faceCoherent_congr x.F hneg (amplitude_neg hf) hrep]

/-- Occupation projection of an exponential on the physical ambient Fock space. -/
def areaMonopoleFockOccupation (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : AreaMonopoleOneBody B t) : x.H.E :=
  x.F.number.P ({(n : ℝ)} : Set ℝ) (areaMonopoleFockExp B t u : x.H.E)

theorem areaMonopoleFockOccupation_wave (B : FlatInverse e H I) (t : ℝ) (n m : ℕ)
    (u : AreaMonopoleOneBody B t) :
    x.F.wave m (areaMonopoleFockOccupation B t n u) =ᵐ[volume]
      if m = n then exponentialSector (frameRep u) m else 0 := by
  have h := x.F.exponential (frameRep u) (areaMonopoleFockAmp_valid B t u) m
  filter_upwards [x.F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m
    (areaMonopoleFockExp B t u : x.H.E), h] with k hk hExp
  unfold areaMonopoleFockOccupation
  rw [hk, mem_singleton_iff, Nat.cast_inj]
  change x.F.wave m (x.F.expVec (frameRep u)) k = _ at hExp
  by_cases hmn : m = n
  · rw [ite_eq_left hmn, ite_eq_left hmn]
    exact hExp
  · rw [ite_eq_right hmn, ite_eq_right hmn]
    rfl

/-- The physical occupation vectors have the exact symmetric-power Gram
including the usual Fock factorial. -/
theorem areaMonopoleFockOccupation_inner (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u v : AreaMonopoleOneBody B t) :
    ⟪areaMonopoleFockOccupation B t n u, areaMonopoleFockOccupation B t n v⟫_ℂ =
      ⟪u, v⟫_ℂ ^ n / n.factorial := by
  rw [← (x.F.inner (areaMonopoleFockOccupation B t n u)
    (areaMonopoleFockOccupation B t n v)).tsum_eq]
  trans sectorInner (x.F.wave n (areaMonopoleFockOccupation B t n u))
    (x.F.wave n (areaMonopoleFockOccupation B t n v))
  · apply tsum_eq_single n
    intro m hm
    have hu := areaMonopoleFockOccupation_wave B t n m u
    have hv := areaMonopoleFockOccupation_wave B t n m v
    rw [ite_eq_right hm] at hu hv
    rw [sectorInner_congr hu hv]
    simp [sectorInner]
  · have hu := areaMonopoleFockOccupation_wave B t n n u
    have hv := areaMonopoleFockOccupation_wave B t n n v
    rw [ite_eq_left rfl] at hu hv
    rw [sectorInner_congr hu hv, exponential_inner,
      ← ampLp_inner (areaMonopoleFockAmp_valid B t u) (areaMonopoleFockAmp_valid B t v),
      frameRep_ext (frameRep_ampLp (areaMonopoleFockAmp_valid B t u)),
      frameRep_ext (frameRep_ampLp (areaMonopoleFockAmp_valid B t v))]
    rfl

theorem areaMonopoleFockOccupation_neg (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : AreaMonopoleOneBody B t) :
    areaMonopoleFockOccupation B t n (-u) = (-1 : ℂ) ^ n • areaMonopoleFockOccupation B t n u := by
  apply (faceFockSectors x.F).ext
  intro m
  have hNeg := frameRep_smul (-1 : ℂ) (u : RealFrameAmbient)
  simp only [neg_one_smul] at hNeg
  have hp : exponentialSector (frameRep (-(u : RealFrameAmbient))) m =ᵐ[volume]
      exponentialSector (-frameRep u) m := by
    have hae : ∀ᵐ k : Shell m ∂volume, ∀ j, frameRep (-(u : RealFrameAmbient)) (k j) =
        (-frameRep (u : RealFrameAmbient)) (k j) :=
      ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin m => (volume : Measure Space3)) j).ae hNeg
    filter_upwards [hae] with k hk
    funext i
    simp only [exponentialSector, hk]
  have hMul := (faceFockSectors x.F).wave_smul m ((-1 : ℂ) ^ n) (areaMonopoleFockOccupation B t n u)
  filter_upwards [areaMonopoleFockOccupation_wave B t n m (-u),
    areaMonopoleFockOccupation_wave B t n m u, hMul, hp] with k hl hr hs hParity
  change x.F.wave m (areaMonopoleFockOccupation B t n (-u)) k =
    x.F.wave m (_ • areaMonopoleFockOccupation B t n u) k
  change x.F.wave m (_ • areaMonopoleFockOccupation B t n u) k =
    (-1 : ℂ) ^ n • x.F.wave m (areaMonopoleFockOccupation B t n u) k at hs
  change x.F.wave m (areaMonopoleFockOccupation B t n u) k = _ at hr
  rw [hl, hs, hr]
  by_cases hm : m = n
  · subst m
    simp only [ite_true]
    rw [show ((-u : AreaMonopoleOneBody B t) : RealFrameAmbient) = -(u : RealFrameAmbient) from rfl,
      hParity, ← neg_one_smul ℂ (frameRep (u : RealFrameAmbient)), exponential_scale, Pi.smul_apply]
  · simp [hm]

/-- Each occupied component of the adjoint Weyl column has the parity
required by the second quantization of the negative one-particle Tomita map. -/
theorem areaMonopoleFockWeyl_occupation (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    let f := frameRep (u : AreaMonopoleOneBody B t)
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    P ((x.F.D f).symm x.F.o) = (-1 : ℂ) ^ n • P (x.F.D f x.F.o) := by
  intro f P
  obtain ⟨hin, hout⟩ := areaMonopoleFockWeyl_columns B t u
  rw [hout, hin, map_smul, map_smul]
  change _ • areaMonopoleFockOccupation B t n (-(u : AreaMonopoleOneBody B t)) = _
  rw [areaMonopoleFockOccupation_neg, smul_comm]
  rfl

end QG.Scalar.Laboratory
