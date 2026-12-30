import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction
import QG.Canonical.BlackHoles.EmissionCovariance

/-! The raw, two-sided put geometry implies the full covariance of the
occupied head, before any physical law or binding has been selected. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.EmissionCovariance (Data)
open private commute_iff_invariant_both momentum_factors
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction
open private boost_adjoint from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable (Z : RegisteredClockBlocks) {j : ℕ}

def cutRange (j : ℕ) : Set completedHilbert.E :=
  Set.range (fun u => Z.put j (Z.cut j u))

private theorem invariant (V : Unitary completedHilbert completedHilbert)
    (hj : Z.s.floor ≤ j) {T : completedHilbert.E → completedHilbert.E}
    (hV : Function.Commute V T) (h : MapsTo T (Z.cutRange j) (Z.cutRange j)) :
    MapsTo T (Set.range (Z.Q V j)) (Set.range (Z.Q V j)) := by
  rw [Z.range_Q V hj]
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, hw⟩ := h (show Z.put j (Z.cut j u) ∈ Z.cutRange j from ⟨u, rfl⟩)
  refine ⟨w, V.injective ?_⟩
  change V (V.symm (Z.put j (Z.cut j w))) = V (T (V.symm (Z.put j (Z.cut j u))))
  rw [hV, V.apply_symm_apply, V.apply_symm_apply]
  exact hw

private theorem reduced (V : Unitary completedHilbert completedHilbert)
    (hj : Z.s.floor ≤ j) {T : Op completedHilbert}
    (hV : Function.Commute V T) (h : MapsTo T (Z.cutRange j) (Z.cutRange j)) :
    ∀ v, Z.Q V j (T (Z.Q V j v)) = T (Z.Q V j v) := by
  intro v
  obtain ⟨u, hu⟩ := Z.invariant V hj hV h (show Z.Q V j v ∈ Set.range (Z.Q V j) from ⟨v, rfl⟩)
  rw [← hu]
  exact DFunLike.congr_fun (Z.project V j).2 u

variable {c : Constants} (P : FactorMap (elementaryBoundary c))
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

structure PutActions (Z : RegisteredClockBlocks) (c : Constants) (j : ℕ) : Prop where
  momentum : ∀ U : Set Space3, MeasurableSet U →
    MapsTo ((elementaryInputs c).witness.F.charge.P (Prod.snd ⁻¹' U)) (Z.cutRange j) (Z.cutRange j)
  scalar : MapsTo ((elementaryInputs c).witness.θ.boundary.symmetry.sign) (Z.cutRange j) (Z.cutRange j)
  mate : MapsTo (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.cutRange j) (Z.cutRange j)
  rotation : ∀ A : Lorentz, A.L (1, 0) = (1, 0) →
    MapsTo ((elementaryInputs c).witness.F.boost A) (Z.cutRange j) (Z.cutRange j)

theorem covariance (j : ℕ) (h : Z.s.floor ≤ j → Z.PutActions c j) :
    Data (x := X) (Z.Q P.map j) := by
  by_cases hj : Z.s.floor ≤ j
  · have ha := h hj
    have hp := Z.project P.map j
    refine ⟨?_, ?_, QG.Scalar.Binding.RowMate.projection_commutes (X).θ.boundary.symmetry _
      ⟨hp.2, hp.1⟩ (Z.invariant P.map hj P.symmetry.2.2.1 ha.mate), ?_⟩
    · intro U hU
      have hred := Z.reduced P.map hj (T := (X).F.charge.P (Prod.snd ⁻¹' U))
        (momentum_factors (x := X) U hU P.map P.symmetry) (ha.momentum U hU)
      exact ((commute_iff_invariant_both _ _ hp).mpr
        ⟨hred, by erw [((X).F.charge.symm _ (measurable_snd hU)).adjoint_eq]; exact hred⟩).symm
    · let S := unitaryOp (X).θ.boundary.symmetry.sign
      have hred := Z.reduced P.map hj (T := S) P.symmetry.2.1 ha.scalar
      have hS : S.adjoint = S := (QG.Scalar.Binding.RowSign.sign_selfAdjoint _).adjoint_eq
      exact DFunLike.congr_fun ((commute_iff_invariant_both S _ hp).mpr
        ⟨hred, by rw [hS]; exact hred⟩).eq.symm
    · have hred (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) := Z.reduced P.map hj
        (T := unitaryOp ((X).F.boost A)) (P.symmetry.2.2.2.2 A hA) (ha.rotation A hA)
      intro A hA
      exact DFunLike.congr_fun ((commute_iff_invariant_both (unitaryOp ((X).F.boost A)) _ hp).mpr
        ⟨hred A hA, by rw [boost_adjoint (x := X) A]; exact hred _ (vacancyInverse_rest A hA)⟩).eq.symm
  · erw [Q, ite_eq_right hj]
    exact ⟨fun _ _ => Commute.zero_left _, fun _ => (map_zero _).symm,
      fun _ => (map_zero (QG.Scalar.Binding.RowMate.mateOp (X).θ.boundary.symmetry)).symm, fun _ _ _ => (map_zero _).symm⟩

/-- The closed recoil bound is tested on the original put itself. -/
theorem recoil (j : ℕ)
    (h : Z.s.floor ≤ j → ∀ u, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50))
      (Z.put j u) = Z.put j u) (v : completedHilbert.E) :
    QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (Z.Q P.map j v) = Z.Q P.map j v := by
  let A := Metric.closedBall (0 : Space3) (r j / 50)
  apply Z.on_Q P.map (p := fun w => QG.Scalar.Binding.RowMomentum.cut X A w = w) (map_zero _)
  intro hj u
  let w : (X).H.E := Z.put j (Z.cut j u)
  change QG.Scalar.Binding.RowMomentum.cut X A (P.map.symm w) = P.map.symm w
  exact (QG.Scalar.Microscopic.momentumCut_equivariant (x := X) P.map.symm P.inverse.symmetry
    (A := A) Metric.isClosed_closedBall.measurableSet w).symm.trans
    (congrArg P.map.symm (h hj (Z.cut j u)))

end QG.Scalar.Integration.RegisteredClockBlocks
