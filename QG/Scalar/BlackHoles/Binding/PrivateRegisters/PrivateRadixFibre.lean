import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadix
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

/-! Transport of the physical split and release fibre under a positive radix change. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical
open QG.Canonical.MovingProduct (Cell)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PrivateRadixFibre

open MovingCellInternal (Allowed basis split split_pair_apply)
open MovingCellCoefficients (Base State)
open MovingCellSections (product curry)
open MovingReleaseFibre (extension)
open PrivateRadix (labels)
open private lpReindex lpReindex_apply from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadix
open private extension_pair from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

variable {N M : ℕ} (hN : 0 < N) (hM : 0 < M)

/-- The complementary Hilbert spaces are identified by reindexing their scalar copies. -/
def complement : (MovingCellInternal.complement N).E ≃ₗᵢ[ℂ] (MovingCellInternal.complement M).E :=
  lpReindex (labels hN hM) (fun _ => ℂ)

theorem complement_apply (u : (MovingCellInternal.complement N).E) (i : Allowed N) :
    complement hN hM u (labels hN hM i) = u i :=
  lpReindex_apply (labels hN hM) (fun _ => ℂ) u i

private theorem basis_coordinate (k : ℕ) (u : (MovingCellInternal.complement k).E) (i : Allowed k) :
    ⟪basis k i, u⟫_ℂ = u i :=
  ((basis k).repr_apply_apply u i).symm

/-- The radix change sends each actual complementary basis vector to its new label. -/
theorem complement_basis (i : Allowed N) :
    complement hN hM (basis N i) = basis M (labels hN hM i) := by
  apply lp.ext
  funext j
  obtain ⟨k, rfl⟩ := (labels hN hM).surjective j
  rw [complement_apply, ← basis_coordinate N (basis N i) k,
    ← basis_coordinate M (basis M (labels hN hM i)) (labels hN hM k)]
  simp only [orthonormal_iff_ite.mp (basis N).orthonormal,
    orthonormal_iff_ite.mp (basis M).orthonormal, Equiv.apply_eq_iff_eq]
  by_cases h : k = i <;> simp only [h, ite_true, ite_false] <;> rfl

/-- Reindexing an actual split pair transports only its complementary vector. -/
theorem internal_pair (H : Hilbert) (t : H.E) (u : (MovingCellInternal.complement N).E) :
    PrivateRadix.internal H hN hM ((split H N).pair t u) =
      (split H M).pair t (complement hN hM u) := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := (labels hN hM).surjective j
  rw [PrivateRadix.internal_apply, split_pair_apply, split_pair_apply,
    basis_coordinate, basis_coordinate, complement_apply]

/-- The completed release extension agrees after inverse reindexing of its complementary read. -/
theorem extension_internal {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {H D L : Hilbert} (S : Split D H L)
    (V : (MovingCellInternal.complement N).E →ₗᵢ[ℂ] Lp D.E 2 μ)
    (u : (MovingCellInternal.internal H N).E) :
    extension (split H M) S (V.comp (complement hN hM).symm.toLinearIsometry)
        (PrivateRadix.internal H hN hM u) = extension (split H N) S V u := by
  let T := extension (split H N) S V
  let T' := extension (split H M) S (V.comp (complement hN hM).symm.toLinearIsometry)
  let R := PrivateRadix.internal H hN hM
  have he : T'.toContinuousLinearMap.comp R.toLinearIsometry.toContinuousLinearMap =
      T.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (split H N).full
    rintro _ ⟨t, f, rfl⟩
    change T' (PrivateRadix.internal H hN hM ((split H N).pair t f)) = T ((split H N).pair t f)
    rw [internal_pair]
    dsimp only [T', T]
    rw [extension_pair, extension_pair]
    congr 1
    change V ((complement hN hM).symm (complement hN hM f)) = V f
    rw [LinearIsometryEquiv.symm_apply_apply]
  exact DFunLike.congr_fun he u

set_option maxHeartbeats 900000 in
/-- The two literal product fibres have the same release extension almost everywhere
in the physical base. -/
theorem extension_fibre_ae {c : Constants} (x : Realized c) (a : Cell) (first : ℕ)
    (S : Split x.H x.H x.H) {μ : Measure (QG.ScalarModel.BH.Front.Fine × ℝ)}
    (V : (MovingCellInternal.complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 μ) (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure Base),
      extension (split x.H M) S (V.comp (complement hN hM).symm.toLinearIsometry)
          ((product x hM).fibre (PrivateRadix.state a c first hN hM v) z.1 z.2) =
        extension (split x.H N) S V ((product x hN).fibre v z.1 z.2) := by
  filter_upwards [MovingSectionSupport.product_fibre_ae x hM (PrivateRadix.state a c first hN hM v),
    MovingSectionSupport.product_fibre_ae x hN v, PrivateRadix.curry_ae x a first hN hM v]
    with z hnew hold hchange
  let T := extension (split x.H N) S V
  let T' := extension (split x.H M) S (V.comp (complement hN hM).symm.toLinearIsometry)
  exact (congrArg T' (hnew.trans hchange)).trans
    ((extension_internal hN hM S V (curry x v z)).trans (congrArg T hold.symm))


end QG.Scalar.Binding.PrivateRadixFibre
