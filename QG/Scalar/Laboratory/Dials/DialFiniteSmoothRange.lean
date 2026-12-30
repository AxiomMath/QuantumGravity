import QG.Scalar.Laboratory.Dials.DialFockSectorRead
import QG.Scalar.Laboratory.Dials.DialTensorTotal
import QG.Scalar.Laboratory.Dials.DialTensorSmoothing
import Mathlib.RingTheory.TensorProduct.Finite

/-! Actual finite smooth range in the original zero-clock packet span. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set UniformSpace
open scoped InnerProductSpace TensorProduct Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private AmbientSector sectorRep from QG.Boson.Completion
open private ambient_eq InnerSpace InnerSpace.mk InnerSpace.E tensorPower tensorPoint tensorMap tensorMap_point
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private span_dialTensorAlgebraic from QG.Scalar.Laboratory.Dials.DialTensorTotal
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private visitRemainderSubmodule from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

private theorem dialAlgebraicTensor_finite (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Module.Finite ℂ E] (n : ℕ) : Module.Finite ℂ (dialAlgebraicTensor E n) := by
  induction n with
  | zero => exact (inferInstance : Module.Finite ℂ ℂ)
  | succ n ih =>
    let : Module.Finite ℂ (dialAlgebraicTensor E n) := ih
    exact (inferInstance : Module.Finite ℂ (E ⊗[ℂ] dialAlgebraicTensor E n))

private def dialFiniteSymSynthesis (W : Submodule ℂ dialScreen) (n : ℕ) :
    dialAlgebraicTensor W n →L[ℂ] dialOrderedSpace n :=
  let I : dialAlgebraicTensor dialScreen n →L[ℂ] DialTensorPower dialScreen n := Completion.toComplL
  let T : dialAlgebraicTensor W n →L[ℂ] dialAlgebraicTensor dialScreen n :=
    tensorMap (V := InnerSpace.mk W) (W := InnerSpace.mk dialScreen) W.subtypeL n
  (dialOrderedSym n).comp ((dialOrderedChart n).toLinearIsometry.toContinuousLinearMap.comp (I.comp T))

private theorem dialFiniteSymSynthesis_point (W : Submodule ℂ dialScreen) (n : ℕ) (f : Fin n → W) :
    dialFiniteSymSynthesis W n (tensorPoint (V := InnerSpace.mk W) n f) =
      dialOrderedSym n (dialOrderedPoint n (fun j => (f j : dialScreen))) := by
  let g (j : Fin n) := (f j : dialScreen)
  have hT := tensorMap_point (V := InnerSpace.mk W) (W := InnerSpace.mk dialScreen) W.subtypeL n f
  change dialOrderedSym n (dialOrderedChart n (↑(tensorMap (V := InnerSpace.mk W)
    (W := InnerSpace.mk dialScreen) W.subtypeL n (tensorPoint (V := InnerSpace.mk W) n f)) :
      DialTensorPower dialScreen n)) = _
  rw [hT]
  change dialOrderedSym n (dialOrderedChart n (dialTensorPoint n g)) = _
  exact congrArg (dialOrderedSym n) (dialOrderedChart_point n g)

variable {c : Constants} (x : Realized c) {ι : Type} (e : ι → Amp)

private def dialSinglePacketSpace (n : ℕ) : Submodule ℂ x.H.E where
  carrier := {v | v ∈ dialPhysicalPacketSpace x e ∧ ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0}
  zero_mem' := ⟨(dialPhysicalPacketSpace x e).zero_mem, fun m _ => Fields.wave_zero (visitSectors x) m⟩
  add_mem' := by
    intro v w hv hw
    refine ⟨(dialPhysicalPacketSpace x e).add_mem hv.1 hw.1, fun m hm => ?_⟩
    have h := (visitSectors x).wave_add m v w
    change x.F.wave m (v + w) =ᵐ[volume] x.F.wave m v + x.F.wave m w at h
    exact h.trans (by simpa only [add_zero] using (hv.2 m hm).add (hw.2 m hm))
  smul_mem' := by
    intro z v hv
    refine ⟨(dialPhysicalPacketSpace x e).smul_mem z hv.1, fun m hm => ?_⟩
    have h := (visitSectors x).wave_smul m z v
    change x.F.wave m (z • v) =ᵐ[volume] z • x.F.wave m v at h
    exact h.trans (by simpa only [smul_zero] using (hv.2 m hm).const_smul z)

set_option maxHeartbeats 3000000 in
private theorem dialFiniteSymSynthesis_range (W : Submodule ℂ dialScreen) (he : ∀ i, Amplitude (e i))
    (hW : ∀ u : W, ∃ f : RemainderAmplitude e, Annular f.val.val ∧
      ampLp f.val.val = ((u : dialScreen) : RealFrameAmbient)) (n : ℕ) :
    (dialFiniteSymSynthesis W n).toLinearMap.range ≤
      (dialSinglePacketSpace x e n).map (dialFockSectorRead (visitSectors x) n).toLinearMap := by
  let B := dialFiniteSymSynthesis W n
  let V := (dialSinglePacketSpace x e n).map (dialFockSectorRead (visitSectors x) n).toLinearMap
  change B.toLinearMap.range ≤ V
  rw [← Submodule.map_top]
  apply (Submodule.map_le_iff_le_comap).mpr
  rw [← span_dialTensorAlgebraic (E := W) n]
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  have hSelected (i : Fin n) := hW (f i)
  choose g hg hG using hSelected
  obtain ⟨w, hw, hwave, hZero⟩ := exists_dialMixedSector x e he n g hg
  have hColumn : productSector (fun j => frameRep ((f j : dialScreen) : RealFrameAmbient)) =ᵐ[volume]
      productSector (fun j => (g j).val.val) := by
    have hLeg (j : Fin n) := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) j).ae (frameRep_ampLp (g j).val.property)
    filter_upwards [ae_all_iff.mpr hLeg] with k hk
    funext i
    apply Finset.prod_congr rfl
    intro j _
    have h := hk j
    change frameRep (ampLp (g j).val.val) (k j) = _ at h
    rw [hG j] at h
    exact congrFun h (i j)
  change B (tensorPoint (V := InnerSpace.mk W) n f) ∈ V
  refine ⟨w, ⟨hw, hZero⟩, ?_⟩
  change dialFockSectorRead (visitSectors x) n w = B (tensorPoint (V := InnerSpace.mk W) n f)
  rw [dialFiniteSymSynthesis_point]
  apply Subtype.ext
  apply ambient_eq
  let u := dialOrderedPoint n (fun j => (f j : dialScreen))
  have hu := (dialOrderedPoint_rep n fun j => (f j : dialScreen)).trans hColumn
  have hPerm (σ : Equiv.Perm (Fin n)) := (shell_perm_preserving σ).quasiMeasurePreserving.ae hu
  filter_upwards [dialFockSectorRead_rep (visitSectors x) n w, hwave,
    dialOrderedSym_rep n u, ae_all_iff.mpr hPerm] with k hwR hwS hS hPerm
  rw [hwR]
  change x.F.wave n w k = sectorRep (dialOrderedSym n u : AmbientSector n) k
  rw [hwS, hS]
  funext i
  simp only [symmetrize]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => (congrFun (hPerm σ) (i ∘ σ)).symm

/-- A repeated one-leg operation with a common finite smooth zero-clock image
lands in the original exact packet span on every vector in the closed coherent remainder. -/
theorem dialMappedSector_mem_originalPackets (W : Submodule ℂ dialScreen) [Module.Finite ℂ W]
    (he : ∀ i, Amplitude (e i)) (hW : ∀ u : W, ∃ f : RemainderAmplitude e, Annular f.val.val ∧
      ampLp f.val.val = ((u : dialScreen) : RealFrameAmbient))
    (A : dialScreen →L[ℂ] dialScreen)
    (hA : ∀ f : RemainderAmplitude e, A (dialScreenPoint f.val.val f.val.property) ∈ W)
    (n : ℕ) (v w : x.H.E) (hv : v ∈ dialOrthogonalCoherentSpan (visitSectors x) e)
    (hWave : dialFockSectorRead (visitSectors x) n w =
      dialOrderedMap A n (dialFockSectorRead (visitSectors x) n v))
    (hZero : ∀ m, m ≠ n → x.F.wave m w =ᵐ[volume] 0) :
    w ∈ dialPhysicalPacketSpace x e := by
  let B := dialFiniteSymSynthesis W n
  let T := (dialOrderedMap A n).comp (dialFockSectorRead (visitSectors x) n)
  let V := B.toLinearMap.range
  let : Module.Finite ℂ (dialAlgebraicTensor W n) := dialAlgebraicTensor_finite W n
  let : Module.Finite ℂ V := Module.Finite.range B.toLinearMap
  have hClosed : IsClosed (V.comap T.toLinearMap : Set x.H.E) :=
    V.closed_of_finiteDimensional.preimage T.continuous
  let H₀ := Submodule.span ℂ (range (fun f : RemainderAmplitude e => (visitSectors x).expVec f.val.val))
  have hSpan : H₀ ≤ V.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    let g := dialScreenPoint f.val.val f.val.property
    let u : W := ⟨A g, hA f⟩
    let z : ℂ := (Real.sqrt n.factorial : ℂ)⁻¹
    refine ⟨z • tensorPoint (V := InnerSpace.mk W) n (fun _ => u), ?_⟩
    change B (z • tensorPoint (V := InnerSpace.mk W) n (fun _ => u)) =
      dialOrderedMap A n (dialFockSectorRead (visitSectors x) n ((visitSectors x).expVec f.val.val))
    rw [map_smul, dialFiniteSymSynthesis_point W n, dialFockSectorRead_coherent _ n f.val.property,
      map_smul, dialOrderedMap_point]
    apply congrArg (fun a : dialOrderedSpace n => z • a)
    apply dialOrderedSym_fixed
    intro σ
    rw [dialOrderedPerm_point]
    rfl
  have hV : T v ∈ V := by
    change v ∈ closure (H₀ : Set x.H.E) at hv
    exact closure_minimal (show (H₀ : Set x.H.E) ⊆ V.comap T.toLinearMap from hSpan) hClosed hv
  obtain ⟨u, hu, huEq⟩ := dialFiniteSymSynthesis_range x e W he hW n hV
  change u ∈ dialPhysicalPacketSpace x e ∧ ∀ m, m ≠ n → x.F.wave m u =ᵐ[volume] 0 at hu
  have hEq : w = u := by
    apply (visitSectors x).ext
    intro m
    by_cases hm : m = n
    · subst m
      change dialFockSectorRead (visitSectors x) n w = T v at hWave
      change dialFockSectorRead (visitSectors x) n u = T v at huEq
      have hRead := dialFockSectorRead_rep (visitSectors x) n u
      rw [huEq.trans hWave.symm] at hRead
      exact (dialFockSectorRead_rep (visitSectors x) n w).symm.trans hRead
    · exact (hZero m hm).trans (hu.2 m hm).symm
  exact hEq.symm ▸ hu.1

end QG.Scalar.Laboratory
