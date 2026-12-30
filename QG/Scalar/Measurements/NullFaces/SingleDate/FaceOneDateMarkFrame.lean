import QG.Scalar.Measurements.NullFaces.Operators.FaceAtMark
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFrame
import QG.Scalar.Fields.Operators.Extension
import QG.Witness.Frames
import QG.Witness.MatrixEntries

/-! Pull the original physical mark through the full field identification,
keeping its actual cut shear and the original momentum units. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Witness
open MeasureTheory
open scoped ENNReal

variable {H : Hilbert}

private theorem markPull_mul (U : Unitary H H) (A B : Op H) :
    pullOp U (A * B) = pullOp U A * pullOp U B := by
  ext v
  change U.symm (A (B (U v))) = U.symm (A (U (U.symm (B (U v)))))
  rw [U.apply_symm_apply]

private theorem markPull_commute (U : Unitary H H) {A B : Op H} (h : Commute A B) :
    Commute (pullOp U A) (pullOp U B) := by
  show pullOp U A * pullOp U B = pullOp U B * pullOp U A
  rw [← markPull_mul, ← markPull_mul, h.eq]

private theorem markPull_adjoint (U : Unitary H H) (A : Op H) :
    pullOp U A.adjoint = (pullOp U A).adjoint := by
  rw [← rotationPull U A.adjoint, ← rotationPull U A]
  exact pullAdjoint (rotation U).toOperation A

theorem markPull_commutant (U : Unitary H H) (M : Algebra H) :
    pullOp U '' commutant M = commutant (pullOp U '' M) := by
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩ _ ⟨A, hA, rfl⟩
    exact markPull_commute U (hS A hA)
  · intro hT
    refine ⟨pullOp U.symm T, ?_, cancelPull U T⟩
    intro A hA
    have ha : pullOp U.symm (pullOp U A) = A := cancelPull U.symm A
    simpa only [ha] using
      markPull_commute U.symm (hT _ ⟨A, hA, rfl⟩)

theorem markPull_generated (U : Unitary H H) (M : Algebra H) :
    pullOp U '' generated M = generated (pullOp U '' M) := by
  have hAdj : pullOp U '' ((fun A : Op H => A.adjoint) '' M) =
      (fun A : Op H => A.adjoint) '' (pullOp U '' M) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    exact funext (markPull_adjoint U)
  simp only [generated, markPull_commutant, Set.image_union, hAdj]

open QG.Canonical.Null

variable {c : Constants} {x : Realized c}
  {e : QG.Canonical.Background x} {b C : ℝ} {z : Label}
  {D : Diamond e b z} {Harm : QG.ScalarModel.Null.Harmonics} {positive : Bool}

/-- The cut-frame algebra at the transported mark includes the full
cut Weyls on the observed profiles. -/
def oneDateMarkCutAlgebra (J : Inverse Harm D positive C) (S : History → Tangent)
    (L t : ℝ) (A : Set QG.ScalarModel.Null.Profile) (a : Shear c) (T : Sectors x.H)
    (basis : WhiteBasis) : Algebra x.H :=
  generated ((fun F => unitaryOp (a.W T basis (dilate L ((S [(z,t)]).direct (J.f F))))) '' A)

/-- At the same mark and on the same completed profiles, conjugation
removes the entire physical field identification. The exact cubic Weyl
uses the original physically dilated argument. -/
theorem oneDateMark_inCutFrame (w : Field x) (J : Inverse Harm D positive C)
    (S : History → Tangent) (L t : ℝ) (A : Set QG.ScalarModel.Null.Profile)
    (a : Shear c) (T : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T basis)
    (hValid : ∀ F ∈ A, Amplitude (dilate L ((S [(z,t)]).direct (J.f F)))) :
    pullOp x.J '' atMark w J S L t A =
      oneDateMarkCutAlgebra J S L t A a T basis := by
  rw [atMark, oneDateMarkCutAlgebra, markPull_generated, Set.image_image]
  congr 1
  apply Set.image_congr
  intro F hF
  ext v
  change x.J.symm (w.W (dilate L ((S [(z,t)]).direct (J.f F))) (x.J v)) = _
  rw [QG.Scalar.Fields.field_action x a T basis hBoundary w (hValid F hF),
    x.J.symm_apply_apply]
  rfl

/-- The one-date upper bound at the canonical fixed mark, with one
constant for every scale, date, and eligible physical input. -/
theorem oneDateMark_informationBound (G : OneDateOrdinaryGuard)
    (w : Field x) (J : Inverse Harm D positive C) (S : History → Tangent)
    (A : Set QG.ScalarModel.Null.Profile) (a : Shear c) (T : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T basis)
    (ratio K Kinfo : ℝ) (hratio : 1 ≤ ratio) (hK : 0 ≤ K) (hInfo : 1 ≤ Kinfo) :
    ∃ C₀ ≥ 0, ∀ {L t B m : ℝ},
      (∀ F ∈ A, Amplitude (dilate L ((S [(z,t)]).direct (J.f F)))) →
      1 ≤ B → 1 ≤ m → B ≤ ratio * m →
      let U := x.J.symm
      (∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂(G.lowerSpectrum x.F).law (U v)) ≤
        ENNReal.ofReal K * (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law v)) →
      (∀ ρ : State x.H, MeanBound ρ x.D.energy (m * c.mass) →
        ∀ j : Bool × ℕ, 0 < dyadMass (inFrame U ρ) (G.gridDyad x.F j.1 j.2) →
        ∀ (ρ' : State x.H) (I' : ℝ≥0∞),
        (∀ P, dyadRead (inFrame U ρ) (G.gridDyad x.F j.1 j.2) P =
          (dyadMass (inFrame U ρ) (G.gridDyad x.F j.1 j.2) : ℂ) * ρ'.read P) →
        Comm.referenceTest (oneDateMarkCutAlgebra J S L t A a T basis) ρ' I' →
        I' ≤ ENNReal.ofReal (Kinfo * oneDateComponentProfile B m j.1 ((2 : ℝ)^j.2))) →
      ∀ {qu : Bool} {I : ℝ≥0∞}, Comm.information x (atMark w J S L t A) qu m I →
        I ≤ ENNReal.ofReal (C₀ * m ^ (65/32 : ℝ)) := by
  obtain ⟨C₀, hC₀, hBound⟩ := G.gridInformationBound_inFrame (x := x) ratio K Kinfo hratio hK hInfo
  refine ⟨C₀, hC₀, ?_⟩
  intro L t B m hValid hB hm hBm U hForm hComponent qu I hI
  have hAlg : pullOp U.symm '' atMark w J S L t A = oneDateMarkCutAlgebra J S L t A a T basis :=
    oneDateMark_inCutFrame w J S L t A a T basis hBoundary hValid
  apply hBound U (M := atMark w J S L t A) (N := _) rfl hB hm hBm hForm _ hI
  rw [hAlg]
  exact hComponent

end QG.Scalar.Laboratory
