import QG.Scalar.Integration.Shapes.RegisteredShapeRawJoined
import QG.Scalar.Integration.Shapes.RegisteredShapeRawSeedGram
import QG.Scalar.Integration.Shapes.RegisteredShapeRawMovingBudget
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitCoherentBudget

/-! Amplify the joint visit by the original old field. The old
orientations add coherently before taking any norm. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open QG.Scalar.Microscopic.PhysicalVisitCoherentBudget (tensor_read_sq_le)
open private op_le_apply free_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

variable (hexit : ∀ i, Body.project (exit i))
    (apart : Pairwise fun i j => exit i * exit j = 0)
    (high : threshold s < mass s m)
    (joint : ∀ (t : ℝ) (v : T.K.E), (∑ i : Fin 2, ‖T.ongoing openingTurn t i v‖ ^ 2) +
      (∑ i : Fin 3, ‖T.lastSector openingTurn t i v‖ ^ 2) = ‖v‖ ^ 2)

include hexit apart high joint in
/-- The two legs together use exactly the one-sign allowance across
all slots and stored labels, at every real age and proper frame. -/
theorem rawJoined_budget {g : Mat3} (hg : spinFrame g) (a : Signs)
    (t : ℝ) (U : Finset Slot) (v : Fin n → x.H.E) :
    (∑ z ∈ U, ∑ l, ‖rawJoined A T exit g a z l t v‖ ^ 2) ≤
      (1 / 4 : ℝ) * ∑ j, ‖v j‖ ^ 2 := by
  let b := t - opens s
  let W := (physicalHistoryAxes P).rotate g a
  let M (i : Slot × Option D.Index) : Op x.H := W.toLinearIsometry.toContinuousLinearMap.comp
    ((rawMovingMap T exit i.1 b i.2).comp T.out.symm.toLinearIsometry.toContinuousLinearMap)
  let old (j : Fin n) := x.F.free (c.length * t) (v j)
  let fresh (j : Fin n) := T.out (PartnerEntry.seed A T g a (ket j))
  have hM (i : Slot × Option D.Index) (u : x.H.E) :
      M i u = W (rawMoving T exit i.1 b i.2 (T.out.symm u)) := by
    change W (rawMovingMap T exit i.1 b i.2 (T.out.symm u)) = _
    rw [rawMovingMap_apply]
  have bound (u : x.H.E) : ∑ i ∈ U ×ˢ Finset.univ, ‖M i u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [Finset.sum_product]
    simp only [hM, LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using
      rawMoving_budget T exit hexit apart b (joint b) U (T.out.symm u)
  have gram (j k : Fin n) :
      ⟪fresh j, fresh k⟫_ℂ = if j = k then ((1 / 4 : ℝ) : ℂ) else 0 := by
    dsimp only [fresh]
    rw [T.out.inner_map_map, rawSeed_inner A T high hg a,
      show (ket j : (Dits n).E) = EuclideanSpace.basisFun _ ℂ j from rfl,
      show (ket k : (Dits n).E) = EuclideanSpace.basisFun _ ℂ k from rfl,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun _ ℂ).orthonormal]
    split_ifs <;> norm_num
  have mixed (z : Slot) (l : Option D.Index) :
      rawJoined A T exit g a z l t v =
        (J).mix b (∑ j, (J).joint.pair (old j) (M (z,l) (fresh j))) := by
    simp only [map_sum, hM, fresh, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have h := tensor_read_sq_le (J).joint (J).joint M (U ×ˢ Finset.univ) bound
    old fresh (1 / 4) gram
  rw [Finset.sum_product] at h
  refine le_trans ?_ (le_trans h ?_)
  · refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l _ => ?_
    rw [mixed]
    exact pow_le_pow_left₀ (norm_nonneg _) (op_le_apply _ ((J).Γ b).1 _) 2
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (free_le _ _) 2) (by norm_num)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
