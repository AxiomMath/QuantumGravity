import QG.Scalar.Measurements.Stations.QuantumFields.StationTightIncident

/-! The incident Wick operators span a unital star subalgebra on the original carrier. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open private weyl_zero from QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic
open private faceExteriorAlgebra_eq from QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

private theorem stationWickProfile_zero (B : ℝ) : completed B (0 : Profile) := by
  have hhalf : halfSq (0 : Profile) = 0 := by simp [halfSq]
  refine ⟨fun _ => ⟨measurable_const, fun _ _ => rfl⟩, hhalf ▸ ENNReal.zero_lt_top, ?_⟩
  intro ε hε
  refine ⟨0, ⟨⟨∅, isCompact_empty, empty_subset _, by simp⟩, fun _ _ => contDiff_const,
    by simp⟩, ?_⟩
  rw [sub_zero, hhalf]
  exact ENNReal.ofReal_pos.mpr hε

private theorem stationWickIncident_zero (V : Inverse H D positive C) :
    V.f 0 =ᵐ[volume] (0 : Amp) := by
  have hzero := stationWickProfile_zero D.B
  simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using
    V.realLinear 0 0 hzero hzero (-1)

private theorem stationWick_weyl_congr (A : FaceWickCubic) (S : Sectors x.H) (white : WhiteBasis)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    A.weyl c.hbar S white f = A.weyl c.hbar S white g := by
  simp only [FaceWickCubic.weyl, shift_congr hf hg he, S.displacement_congr hf hg he]

private theorem stationWick_weyl_symm (A : FaceWickCubic) (S : Sectors x.H) (white : WhiteBasis)
    {f : Amp} (hf : Amplitude f) :
    (A.weyl c.hbar S white f).symm = A.weyl c.hbar S white (-f) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (A.weyl c.hbar S white f).injective
  have hphase : ordinaryPhase f (-f) = 1 := real_phase (by simp [pairAmp])
  rw [LinearIsometryEquiv.apply_symm_apply, A.weyl_mul c.hbar S white hf (amplitude_neg hf),
    hphase, one_smul, add_neg_cancel, weyl_zero]

private def stationWickGenerators (V : Inverse H D positive C)
    (A : FaceWickCubic) (S : Sectors x.H) (white : WhiteBasis) : Set (Op x.H) :=
  unitaryOp '' ((fun f => A.weyl c.hbar S white f) '' stationIncidentImage V)

private theorem stationWickGenerator_of_profile (V : Inverse H D positive C)
    (A : FaceWickCubic) (S : Sectors x.H) (white : WhiteBasis) {F : Profile}
    (hF : completed D.B F) : unitaryOp (A.weyl c.hbar S white (V.f F)) ∈
      stationWickGenerators V A S white :=
  ⟨_, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩

/-- The complex linear span of the Wick operators of the incident amplitudes. -/
def stationWickSpan (V : Inverse H D positive C) (A : FaceWickCubic)
    (S : Sectors x.H) (white : WhiteBasis) : StarSubalgebra ℂ (Op x.H) := by
  let G := stationWickGenerators V A S white
  let P := Submodule.span ℂ G
  have hzero := stationWickProfile_zero D.B
  have hOne : (1 : Op x.H) ∈ P := by
    have hmem := Submodule.subset_span (R := ℂ) (stationWickGenerator_of_profile V A S white hzero)
    have hEq : unitaryOp (A.weyl c.hbar S white (V.f 0)) = 1 := by
      rw [stationWick_weyl_congr A S white (V.norm _ hzero).1 zero_amplitude
        (stationWickIncident_zero V)]
      exact ContinuousLinearMap.ext (weyl_zero A c.hbar S white)
    exact hEq ▸ hmem
  have hMul : ∀ U T, U ∈ P → T ∈ P → U * T ∈ P := by
    intro U T hU hT
    induction hU, hT using Submodule.span_induction₂ with
    | mem_mem U T hU hT =>
      rcases hU with ⟨_, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩
      rcases hT with ⟨_, ⟨_, ⟨J, hJ, rfl⟩, rfl⟩, rfl⟩
      have hSum : completed D.B (F + J) := by
        simpa only [zero_sub, sub_neg_eq_add] using
          completed_sub_profiles hF (completed_sub_profiles hzero hJ)
      have hf := (V.norm F hF).1
      have hg := (V.norm J hJ).1
      have hLin : V.f (F + J) =ᵐ[volume] V.f F + V.f J := by
        simpa only [one_smul] using V.realLinear F J hF hJ 1
      have hW := stationWick_weyl_congr A S white (V.norm _ hSum).1 (amplitude_add hf hg) hLin
      have hProd : unitaryOp (A.weyl c.hbar S white (V.f F)) *
          unitaryOp (A.weyl c.hbar S white (V.f J)) =
          ordinaryPhase (V.f F) (V.f J) • unitaryOp (A.weyl c.hbar S white (V.f (F + J))) := by
        rw [hW]
        exact ContinuousLinearMap.ext (A.weyl_mul c.hbar S white hf hg)
      rw [hProd]
      exact P.smul_mem _ (Submodule.subset_span (stationWickGenerator_of_profile V A S white hSum))
    | zero_left T _ => simpa only [zero_mul] using P.zero_mem
    | zero_right U _ => simpa only [mul_zero] using P.zero_mem
    | add_left _ _ _ _ _ _ h₁ h₂ => simpa only [add_mul] using P.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => simpa only [mul_add] using P.add_mem h₁ h₂
    | smul_left r _ _ _ _ h => simpa only [smul_mul_assoc] using P.smul_mem r h
    | smul_right r _ _ _ _ h => simpa only [mul_smul_comm] using P.smul_mem r h
  refine ⟨P.toSubalgebra hOne hMul, ?_⟩
  intro U hU
  change star U ∈ P
  induction hU using Submodule.span_induction with
  | mem U hU =>
    rcases hU with ⟨_, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩
    have hNeg : completed D.B (-F) := by
      simpa only [zero_sub] using completed_sub_profiles hzero hF
    have hf := (V.norm F hF).1
    have hLin : V.f (-F) =ᵐ[volume] -V.f F := by
      have he : V.f (-F) =ᵐ[volume] -V.f F + V.f 0 := by
        simpa only [neg_one_smul, add_zero] using V.realLinear F 0 hF hzero (-1)
      simpa only [add_zero] using he.trans (EventuallyEq.rfl.add (stationWickIncident_zero V))
    have hW := stationWick_weyl_congr A S white (V.norm _ hNeg).1 (amplitude_neg hf) hLin
    have hAdj : (unitaryOp (A.weyl c.hbar S white (V.f F))).adjoint =
        unitaryOp (A.weyl c.hbar S white (V.f (-F))) := by
      rw [hW, ← stationWick_weyl_symm A S white hf]
      exact (A.weyl c.hbar S white (V.f F)).adjoint_eq_symm
    rw [ContinuousLinearMap.star_eq_adjoint, hAdj]
    exact Submodule.subset_span (stationWickGenerator_of_profile V A S white hNeg)
  | zero => simpa only [star_zero] using P.zero_mem
  | add _ _ _ _ h₁ h₂ => simpa only [star_add] using P.add_mem h₁ h₂
  | smul r _ _ h => simpa only [star_smul] using P.smul_mem (star r) h

theorem stationWickSpan_toSubmodule (V : Inverse H D positive C) (A : FaceWickCubic)
    (S : Sectors x.H) (white : WhiteBasis) :
    (stationWickSpan V A S white).toSubalgebra.toSubmodule =
      Submodule.span ℂ (unitaryOp '' ((fun f => A.weyl c.hbar S white f) '' stationIncidentImage V)) :=
  rfl

theorem stationWickSpan_generator_mem (V : Inverse H D positive C) (A : FaceWickCubic)
    (S : Sectors x.H) (white : WhiteBasis) {f : Amp} (hf : f ∈ stationIncidentImage V) :
    unitaryOp (A.weyl c.hbar S white f) ∈ stationWickSpan V A S white :=
  Submodule.subset_span (R := ℂ) (show _ ∈ stationWickGenerators V A S white from
    ⟨_, ⟨f, hf, rfl⟩, rfl⟩)

theorem stationWickSpan_generated (V : Inverse H D positive C) (A : FaceWickCubic)
    (S : Sectors x.H) (white : WhiteBasis) :
    generated (stationWickSpan V A S white : Set (Op x.H)) =
      generated (unitaryOp '' ((fun f => A.weyl c.hbar S white f) '' stationIncidentImage V)) := by
  let G := stationWickGenerators V A S white
  let P := stationWickSpan V A S white
  have hcent : StarSubalgebra.centralizer ℂ (P : Set (Op x.H)) =
      StarSubalgebra.centralizer ℂ G := by
    apply le_antisymm
    · exact StarSubalgebra.centralizer_le ℂ G (P : Set (Op x.H)) (Submodule.subset_span (R := ℂ))
    · intro T hT
      rw [StarSubalgebra.mem_centralizer_iff] at hT ⊢
      have hspan : Submodule.span ℂ G ≤ (Subalgebra.centralizer ℂ ({T} : Set (Op x.H))).toSubmodule := by
        apply Submodule.span_le.mpr
        intro U hU
        apply (Subalgebra.mem_centralizer_iff ℂ).mpr
        intro B hB
        rw [Set.mem_singleton_iff.mp hB]
        exact (hT U hU).1.symm
      intro U hU
      have hComm (B : Op x.H) (hB : B ∈ P) : B * T = T * B :=
        ((Subalgebra.mem_centralizer_iff ℂ).mp (hspan hB) T (mem_singleton T)).symm
      exact ⟨hComm U hU, hComm (star U) (P.star_mem' hU)⟩
  change generated (P : Set (Op x.H)) = generated G
  simpa only [faceExteriorAlgebra_eq, generated] using
    congrArg (fun Q : StarSubalgebra ℂ (Op x.H) => commutant (Q : Set (Op x.H))) hcent

end QG.Scalar.Measurements.Stations
