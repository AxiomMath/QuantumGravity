import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingAttachment
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellMate

/-! Reflection at the same digit and quotient after the physical
pullback and full Bose symmetrization. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base raw
open scoped Classical ENNReal ComplexConjugate

namespace QG.Scalar.Binding.PrivateMovingReflection

open MovingFillingFamilies (ActiveCell mate)
open MovingCellCoefficients (State)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical ae_shell_iff)
open MovingBlockSymmetrization
open MovingGraphMate (internalMate baseNeg baseNeg_preserving sectionMate sectionMate_ae
  orderedNeg physical_neg activeGraphNeg tripleNeg)
open private shellNeg_preserving tripleNeg_preserving occupationSector_mate
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate
open MovingCellMate (input)
open PrivateSchedule (Schedule digits positive)
open PrivateMovingAttachment (attach admissible)
open PrivateMovingBridge (bridge raw raw_ae)

set_option maxHeartbeats 1000000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)
    (v : State a.val c S.first (digits S m))

private theorem reflected_input :
    MovingCellSections.curry x (input v) =
      sectionMate x (digits S m) (MovingCellSections.curry x v) := by
  apply Lp.ext
  have h := MovingCellMate.curry_input x (positive S m) v
  filter_upwards [baseNeg_preserving.quasiMeasurePreserving.ae h,
    sectionMate_ae x (digits S m) (MovingCellSections.curry x v)] with z hz he
  rw [he]
  apply lp.ext
  funext i
  have hz' : baseNeg (baseNeg z) = z := by simp [baseNeg]
  exact (congrArg (fun w => MovingCellSections.curry x (input v) w i) hz').symm.trans (hz i)

theorem raw_mate (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        raw S hm (mate a) (input v) n l (tripleNeg q) t f =
          conj (raw S hm a v n l q t f) := by
  have h := (bridge S hm a).physicalLaw.quasiMeasurePreserving.ae
    (PrivateMovingMate.graph_read_mate S hm a (MovingCellSections.curry x v))
  rw [← reflected_input S a v] at h
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  have hr := (tripleNeg_preserving n a.val.hardCount l).quasiMeasurePreserving.ae
    (raw_ae S hm (mate a) (input v) t f)
  filter_upwards [ae_shell_iff.mp h n l t f,raw_ae S hm a v t f,hr] with q he hl hr
  let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
  let F := (bridge S hm (mate a)).read (MovingCellSections.curry x (input v))
  have hm' : physical c (mate a).val (orderedNeg a.val e) = activeGraphNeg a (physical c a.val e) :=
    physical_neg c a.val e
  exact hr.trans ((congrArg (fun z => F z) hm').trans
    (he.trans (congrArg (conj : ℂ → ℂ) hl.symm)))

theorem attach_mate : attach S hm (mate a) (input v) =
    x.θ.boundary.symmetry.mate (attach S hm a v) := by
  let w := attach S hm a v
  let w' := attach S hm (mate a) (input v)
  let T := x.θ.boundary.symmetry
  apply (RowTableSpectrum.sectors x).ext
  intro d
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (raw S hm a v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) (admissible S hm a v) d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (raw S hm (mate a) (input v)) d :=
    attachOccupations_wave x.F (movingBands_disjoint c (mate a).val.scale)
      (admissible S hm (mate a) (input v)) d
  have hneg := (shellNeg_preserving d).quasiMeasurePreserving
  have ho := occupationSector_mate (raw_mate S hm a v) d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (T.mate w)
  filter_upwards [hneg.ae hL, hR, hneg.ae ho, vacancyFock_wave_mate x.F T w d] with k hl hr he hw
  funext σ
  have hσ := he σ
  simp only [neg_neg] at hσ
  exact (congrFun hr σ).trans (hσ.trans
    ((congrArg (conj : ℂ → ℂ) (congrFun hl σ).symm).trans (congrFun hw σ).symm))

end QG.Scalar.Binding.PrivateMovingReflection
