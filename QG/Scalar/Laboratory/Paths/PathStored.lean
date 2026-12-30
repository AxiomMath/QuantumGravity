import QG.Scalar.Laboratory.Paths.PathPacket
import QG.Scalar.Laboratory.Paths.PathTensorSwap
import QG.Canonical.StoredPaths
import QG.Scalar.Laboratory.Paths.PathSpectator
import QG.Scalar.Laboratory.Paths.PathFactor

/-! The four-slot state obtained by exchanging the actual field plane
and a normalized fresh Schrödinger memory. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Recognition

open private pathCoordinates pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket

private theorem pathMemoryWeyl_commutant (T : Op pathMemory)
    (ht : ∀ a b, Commute T (unitaryOp (pathMemoryWeyl a b))) :
    ∃ s : ℂ, ∀ v : pathMemory.E, T v = s • v := by
  have hcoords : Function.Surjective pathCoordinates := by
    intro u
    refine ⟨fun i => u (pathSlotIndex.symm i), ?_⟩
    ext i
    change u (pathSlotIndex.symm (pathSlotIndex i)) = u i
    rw [Equiv.symm_apply_apply]
  apply weylCoord_commutant T
  intro q p v
  obtain ⟨b,rfl⟩ := hcoords q
  obtain ⟨a,rfl⟩ := hcoords p
  exact DFunLike.congr_fun (ht a b).eq v

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  (w : Field x) (R : Reset l r c)
  {S Y : Hilbert} (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)

private def pathSwapVector : Y.E :=
  pathTensorSwap F J (J.pair x.o (pathPacketVector R))

private theorem pathSwapVector_norm : ‖pathSwapVector R F J‖ = 1 := by
  have hvac : ‖x.o‖ = 1 := by
    have h := congrArg Complex.re x.D.S.normalized
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
    change ‖x.o‖ ^ 2 = 1 at h
    nlinarith [norm_nonneg x.o]
  rw [pathSwapVector, LinearIsometryEquiv.norm_map, Witness.pairNorm,
    hvac, pathPacketVector_norm, one_mul]

private theorem pathSwapDensity_read (A : Op Y) :
    (Density.pure (pathSwapVector R F J) (pathSwapVector_norm R F J)).read A =
      ev (pathSwapVector R F J) A := by
  simp [Density.pure, Density.read, ev, apply_ite]

/-- Complete stored algebra and its exact exchanged state for a field factor intersecting
the four physical reset modes through the given split. -/
def pathStored_of_field_split
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b)) : Canonical.Paths.Stored w R L where
  memory := pathMemory
  H := Y
  J := J
  blank := Density.pure (pathSwapVector R F J) (pathSwapVector_norm R F J)
  old := pathMemoryWeyl
  regular := pathMemoryWeyl_regular
  weyl := pathMemoryWeyl_mul
  complete := pathMemoryWeyl_complete
  swap a b u v C hC := by
    have hc (i : (Paths.Slot → ℝ) × (Paths.Slot → ℝ)) :
        Commute C (F.left.pull (unitaryOp (pathMemoryWeyl i.1 i.2))) := by
      rw [he]
      exact hC _ _
    obtain ⟨D,rfl⟩ := pathSpectator_of_commutes F
      (fun i : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) => unitaryOp (pathMemoryWeyl i.1 i.2))
      (fun T ht => pathMemoryWeyl_commutant T (fun a b => ht (a,b)))
      (pathPacketVector R) (pathPacketVector_norm R) C hc
    rw [pathSwapDensity_read, ← he a b, ← he u v]
    change ev (pathTensorSwap F J (J.pair x.o (pathPacketVector R))) _ = _
    rw [pathTensorSwap_read]
    exact congrArg (fun q : ℂ => q * _) (pathPacketVector_coefficient R a b)

/-- The canonical stored family exists for every actual reset and positive
scale. Its field factor comes from the physical Weyl action itself. -/
theorem physicalPathStored (hL : 0 < L) : Nonempty (Canonical.Paths.Stored w R L) := by
  obtain ⟨S,F,hF⟩ := physicalPath_split w R hL
  obtain ⟨Y,⟨J⟩⟩ := Witness.hasSplit x.H pathMemory
  exact ⟨pathStored_of_field_split w R F J hF⟩

end QG.Scalar.Laboratory
