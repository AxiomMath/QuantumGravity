import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxisTest
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

/-! Momentum covariance of the packed coefficient on the installed release field. -/

noncomputable section

open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedMomentum

open OccupiedExtract (MeasureAxis Read embed coefficient recover readSection_ae)
open OccupiedFourier (Carrier JointMeasure)
open OccupiedSection (sectionMap section_ae)
open private ae_sections from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSection
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
open private shifted_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

/-- Both physical cuts multiply the same realized Fock wave by sector indicators. -/
theorem travel_cut_commute {c : Constants} (x : Realized c) (a : Cell) (d : ℝ) (P : Space3)
    {S : Set Space3} (hS : MeasurableSet S) :
    Commute (OccupiedTravel.cut x a d P) (RowMomentum.cut x S) := by
  let A := OccupiedTravel.cut x a d P
  let Q := RowMomentum.cut x S
  apply ContinuousLinearMap.ext
  intro v
  change A (Q v) = Q (A v)
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [OccupiedTravel.wave x a d P n (Q v), RowMomentum.cut_wave x hS n v,
    RowMomentum.cut_wave x hS n (A v), OccupiedTravel.wave x a d P n v] with k h₁ h₂ h₃ h₄
  change x.F.wave n (A (Q v)) k = x.F.wave n (Q (A v)) k
  rw [h₁, h₂, h₃, h₄]
  by_cases hA : a.enlarged d P n k c <;> by_cases hQ : Body.momentum c k ∈ S <;>
    simp only [hA, hQ, ite_true, ite_false]

private theorem right_pull_commute {H K L : Hilbert} (R : Split H K L) {A Q : Op K}
    (h : Commute A Q) : Commute (R.right.pull A) (R.right.pull Q) := by
  apply onTotal (QG.Witness.pairTotal R)
  rintro ⟨d, t⟩
  simp only [mul_apply_eq_comp, R.second]
  exact congrArg (R.pair d) (DFunLike.congr_fun h.eq t)

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)

local notation "residual" => (Placement.residual (I.released.placement (r j)))

/-- The adjoint of the release embedding carries a self-adjoint right pull
to the action of the same operator on each internal coordinate. -/
theorem adjoint_right_pull_axis {N : ℕ} (read : Read I j N) (A : Op x.H)
    (hA : IsSelfAdjoint A) (v : Lp x.H.E 2 (MeasureAxis I j)) (i : MovingCellInternal.Allowed N) :
    (embed I j read).adjoint (((residual).right.pull A).compLpL 2 (MeasureAxis I j) v) i =
      A ((embed I j read).adjoint v i) := by
  let Q := (residual).right.pull A
  have hQ : Q.adjoint = Q := by
    change ((residual).right.pull A).adjoint = (residual).right.pull A
    rw [← QG.Witness.pullAdjoint (residual).right.toOperation, hA.adjoint_eq]
  apply ext_inner_left ℂ
  intro t
  conv_rhs => rw [← hA.adjoint_eq, A.adjoint_inner_right]
  rw [OccupiedAxisTest.adjoint_axis_test, OccupiedAxisTest.adjoint_axis_test]
  apply integral_congr_ae
  filter_upwards [Q.coeFn_compLpL v] with e he
  change (Q.compLpL 2 (MeasureAxis I j) v) e = Q (v e) at he
  rw [he, ← (residual).second]
  exact (Q.adjoint_inner_left _ _).symm.trans (by rw [hQ])

variable [SFinite (I.released.placement (r j)).labelMeasure]

/-- Charge the actual screened section by the translated momentum event
at its fixed centre momentum. -/
theorem sectionMap_momentum (a : Cell) (ha : a.dyad = j) (b : ℝ)
    (u u' : Carrier I j) {S : Set Space3} (hS : MeasurableSet S)
    (hu : ∀ᵐ p : JointIndex ∂JointMeasure I j,
      u' p = (residual).right.pull (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' S)) (u p)) :
    ∀ᵐ z : ℝ × Space3 ∂(volume : Measure (ℝ × Space3)),
      sectionMap I j a b u' z =
        ((residual).right.pull (RowMomentum.cut x ((z.2 + ·) ⁻¹' S))).compLpL
          2 (MeasureAxis I j) (sectionMap I j a b u z) := by
  filter_upwards [section_ae I j a b ha u, section_ae I j a b ha u', ae_sections I j hu]
    with z h₁ h₂ hcharge
  let A := (residual).right.pull (OccupiedTravel.cut x a z.1 z.2)
  let Q := (residual).right.pull (RowMomentum.cut x ((z.2 + ·) ⁻¹' S))
  have hcomm : Commute A Q :=
    right_pull_commute residual (travel_cut_commute x a z.1 z.2 (shifted_measurable z.2 hS))
  apply Lp.ext
  filter_upwards [h₁, h₂, hcharge, Q.coeFn_compLpL (sectionMap I j a b u z)]
    with e hp hp' he hQ
  change a.phase b z.1 • sectionMap I j a b u z e =
    (if e.1.1.1 = j ∧ a.good z.1 e.2 then A (u (e.1, z.1, e.2, z.2)) else 0) at hp
  change a.phase b z.1 • sectionMap I j a b u' z e =
    (if e.1.1.1 = j ∧ a.good z.1 e.2 then A (u' (e.1, z.1, e.2, z.2)) else 0) at hp'
  change u' (e.1, z.1, e.2, z.2) = Q (u (e.1, z.1, e.2, z.2)) at he
  change (Q.compLpL 2 (MeasureAxis I j) (sectionMap I j a b u z)) e =
    Q (sectionMap I j a b u z e) at hQ
  rw [hQ]
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • sectionMap I j a b u' z e = a.phase b z.1 • Q (sectionMap I j a b u z e)
  rw [← Q.map_smul, hp', hp, he]
  by_cases hg : e.1.1.1 = j ∧ a.good z.1 e.2
  · simp only [ite_eq_left hg]
    exact DFunLike.congr_fun hcomm.eq _
  · simp only [ite_eq_right hg, map_zero]

set_option maxHeartbeats 600000 in
/-- The actual packed coefficient takes the charged joint Fourier input
to the total-momentum cut of the original moving-cell state. -/
theorem coefficient_momentum {N : ℕ} (read : Read I j N) (a : Cell) (ha : a.dyad = j)
    (b : ℝ) (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (u u' : Carrier I j) {S : Set Space3} (hS : MeasurableSet S)
    (hu : ∀ᵐ p : JointIndex ∂JointMeasure I j,
      u' p = (residual).right.pull (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' S)) (u p)) :
    coefficient I j read b a first u' =
      MovingAttachmentMomentum.input hS (coefficient I j read b a first u) := by
  let v := coefficient I j read b a first u
  let v' := coefficient I j read b a first u'
  have hRead (g : Carrier I j) : ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      MovingCellSections.curry x (coefficient I j read b a first g) z =
        (embed I j read).adjoint (sectionMap I j a b g z) := by
    rw [recover I j read b a first hfirst hband g]
    exact readSection_ae I j read b a g
  apply (curryIsometry x a first N).injective
  change MovingCellSections.curry x v' = MovingCellSections.curry x (MovingAttachmentMomentum.input hS v)
  apply Lp.ext
  filter_upwards [hRead u, hRead u', sectionMap_momentum I j a ha b u u' hS hu,
    MovingAttachmentMomentum.curry_input x hS v] with z hv hv' hs hc
  change MovingCellSections.curry x v' z =
    MovingCellSections.curry x (MovingAttachmentMomentum.input hS v) z
  apply lp.ext
  funext i
  let Q := RowMomentum.cut x ((z.2 + ·) ⁻¹' S)
  let eval (t : (MovingCellInternal.internal x.H N).E) := t i
  change MovingCellSections.curry x v z = (embed I j read).adjoint (sectionMap I j a b u z) at hv
  change MovingCellSections.curry x v' z = (embed I j read).adjoint (sectionMap I j a b u' z) at hv'
  calc
    _ = (embed I j read).adjoint (sectionMap I j a b u' z) i := congrArg eval hv'
    _ = Q ((embed I j read).adjoint (sectionMap I j a b u z) i) := by
      rw [hs]
      exact adjoint_right_pull_axis I j read Q
        (RowMomentum.cut_projection x (shifted_measurable z.2 hS)).isSelfAdjoint _ i
    _ = _ := by
      rw [hc i, hv]
      rfl

end QG.Scalar.Binding.OccupiedMomentum
