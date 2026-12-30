import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryAccess
import QG.Scalar.Measurements.Stations.QuantumFields.StationDoubledPlane
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! The ordinary screen of a real incident profile family and its exterior. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open private screenAmp screenAmp_valid screenAmp_pair fockWeyl_eq from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private mem_generated_of_mem generated_strong_limit from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

set_option autoImplicit false

/-- Completing the real incident screen retains its ordinary Weyl generators,
and its symplectic complement consists of exterior labels. -/
theorem stationIncidentScreen {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b C : ℝ} {z : Label}
    {D : Diamond e b z} {H : Harmonics} {positive : Bool}
    (V : Inverse H D positive C) (A : Set Profile) (hA : realClosed D.B A) :
    ∃ K : ClosedSubmodule ℝ dialScreen,
      (∀ u ∈ K, unitaryOp (screenWeyl x.F u) ∈
        generated (unitaryOp '' (x.F.D '' (V.f '' A)))) ∧
      ∀ u ∈ K.symplComp, unitaryOp (screenWeyl x.F u) ∈
        unitaryOp '' (x.F.D '' stationExterior (V.f '' A)) := by
  let valid (p : A) : Amplitude (V.f p.1) := (V.norm p.1 (hA.1 p.1 p.2)).1
  let label (p : A) : dialScreen := dialScreenPoint (V.f p.1) (valid p)
  let p0 : A := ⟨0, hA.2.1⟩
  have hZero : label p0 = 0 := by
    have hCompleted : completed D.B (0 : Profile) := hA.1 _ p0.2
    have hZeroAmp : V.f 0 =ᵐ[volume] (0 : Amp) := by
      simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using
        V.realLinear 0 0 hCompleted hCompleted (-1)
    apply Subtype.ext
    change ampLp (V.f 0) = 0
    rw [ampLp_congr (valid p0) zero_amplitude hZeroAmp, ampLp_zero]
  have hCombine (p q : A) (r : ℝ) :
      label ⟨r • p.1 + q.1, hA.2.2.1 p.1 p.2 q.1 q.2 r⟩ = r • label p + label q := by
    let s : A := ⟨r • p.1 + q.1, hA.2.2.1 p.1 p.2 q.1 q.2 r⟩
    have he := V.realLinear p.1 q.1 (hA.1 p.1 p.2) (hA.1 q.1 q.2) r
    rw [Geometry.DifferenceProof.real_smul_amp] at he
    apply Subtype.ext
    change ampLp (V.f s.1) = (r : ℂ) • ampLp (V.f p.1) + ampLp (V.f q.1)
    rw [ampLp_congr (valid s) (amplitude_add (amplitude_smul _ (valid p)) (valid q)) he,
      ampLp_add (amplitude_smul _ (valid p)) (valid q), ampLp_smul _ (valid p)]
  let S : Submodule ℝ dialScreen :=
    { carrier := range label
      zero_mem' := ⟨p0, hZero⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        refine ⟨⟨1 • p.1 + q.1, hA.2.2.1 p.1 p.2 q.1 q.2 1⟩, ?_⟩
        simpa only [one_smul] using hCombine p q 1
      smul_mem' := by
        rintro r _ ⟨p, rfl⟩
        refine ⟨⟨r • p.1 + p0.1, hA.2.2.1 p.1 p.2 p0.1 p0.2 r⟩, ?_⟩
        rw [hCombine, hZero, add_zero] }
  let : ContinuousSMul ℝ dialScreen := ⟨by
    change Continuous (fun p : ℝ × dialScreen => (p.1 : ℂ) • p.2)
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  let K : ClosedSubmodule ℝ dialScreen := ⟨S.topologicalClosure, S.isClosed_topologicalClosure⟩
  have hLabelMem (p : A) : label p ∈ K := S.le_topologicalClosure (mem_range_self p)
  have hRep (p : A) : screenAmp (label p) =ᵐ[volume] V.f p.1 := frameRep_ampLp (valid p)
  have hWeyl (p : A) : screenWeyl x.F (label p) = x.F.D (V.f p.1) := by
    rw [screenWeyl, fockWeyl_eq x.F (screenAmp_valid _), fockWeyl_eq x.F (valid p)]
    exact (sectors x.F).displacement_congr (screenAmp_valid _) (valid p) (hRep p)
  refine ⟨K, ?_, ?_⟩
  · intro u hu
    change u ∈ closure (range label) at hu
    obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp hu
    apply generated_strong_limit (Tn := fun n => unitaryOp (screenWeyl x.F (a n)))
    · intro n
      obtain ⟨p, hp⟩ := ha n
      rw [← hp, hWeyl p]
      exact mem_generated_of_mem ⟨_, ⟨_, ⟨p.1, p.2, rfl⟩, rfl⟩, rfl⟩
    · intro v
      exact ((stationScreenContinuous x.F v).tendsto u).comp ht
  · intro u hu
    refine ⟨_, ⟨screenAmp u, ⟨screenAmp_valid u, ?_⟩, rfl⟩, rfl⟩
    rintro f ⟨p, hp, rfl⟩
    let q : A := ⟨p, hp⟩
    have hIm : (⟪label q, u⟫_ℂ).im = 0 :=
      ClosedSubmodule.mem_symplComp_iff.mp hu _ (hLabelMem q)
    have hPair : pairAmp (V.f p) (screenAmp u) = ⟪label q, u⟫_ℂ :=
      (realFrame_pair_congr (hRep q).symm EventuallyEq.rfl).trans (screenAmp_pair (label q) u)
    rw [← pair_conj (V.f p) (screenAmp u), Complex.conj_im, hPair, hIm, neg_zero]


end QG.Scalar.Measurements.Stations
