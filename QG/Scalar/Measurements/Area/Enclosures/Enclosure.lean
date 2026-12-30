import QG.Scalar.Measurements.Area.Enclosures.White
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport

/-! The physical interval on the ordinary carrier after undoing the dilation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement

namespace QG.Scalar.Measurements.Area.Physical

open private generated_mem_adjoint from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeReadTransport
open private undilated_configuration_support from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H H' : Harmonics} {I I' : Band}

def intervalTransport (x : Realized c) (L : ℝ) : Unitary x.H x.H :=
  (x.F.scaling L).trans x.J

private theorem undilated_white_mem (B' : FlatInverse e H' I') (t : ℝ)
    (a : Shear c) {L R : ℝ} (hL : 0 < L) (hR : L * shearRadius a ≤ R)
    (u : realFrameSpace) (hu : ∀ᵐ k ∂volume, shearRadius a < ‖k‖ → frameRep u k = 0) :
    unitaryOp (x.F.D (configuration ((dilationFrame hL).symm u))) ∈
      generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)) := by
  have hCut : ∀ᵐ k ∂volume,
      ¬((0 : ℝ)/L ≤ ‖k‖ ∧ ‖k‖ ≤ (L * shearRadius a)/L) → frameRep u k = 0 := by
    filter_upwards [hu] with k hk hOutside
    apply hk
    apply lt_of_not_ge
    intro hLe
    apply hOutside
    have hEq : (L * shearRadius a) / L = shearRadius a := by field_simp
    rw [hEq, zero_div]
    exact ⟨norm_nonneg _, hLe⟩
  have hv := undilated_configuration_support hL hCut
  apply physical_enlargedWeyl_white_mem B' t R
  filter_upwards [hv] with k hk hOut
  exact hk fun h => (not_lt_of_ge (h.2.trans hR)) hOut

private theorem pulled_twist_mem (B' : FlatInverse e H' I') (t : ℝ)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {L R : ℝ} (hL : 0 < L) (hR : L * shearRadius a ≤ R)
    (d : realFrameSpace) :
    pullOp (S.scaling L) (unitaryOp (a.twist S b d)) ∈
      generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)) := by
  let G := screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)
  intro T hT
  have hM : T ∈ commutant (generated G) := fun _ h => (h _ hT).symm
  let T' := pullOp (S.scaling L).symm T
  have hComm (u : realFrameSpace) (hu : ∀ᵐ k ∂volume, shearRadius a < ‖k‖ → frameRep u k = 0)
      (v : x.H.E) : T' (S.M u v) = S.M u (T' v) := by
    let u' := (dilationFrame hL).symm u
    have hWhite := undilated_white_mem B' t a hL hR u hu
    have hWhite' : unitaryOp (S.displacement (configuration u')) ∈ generated G := by
      simpa only [hF, Sectors.fock, u', G] using hWhite
    have hOp := DFunLike.congr_fun (hM _ hWhite').eq ((S.scaling L).symm v)
    have h1 (q : x.H.E) : S.M u' q = (S.scaling L).symm (S.M u (S.scaling L q)) := by
      apply (S.scaling L).injective
      rw [S.scaling_M hL, show dilationFrame hL u' = u from (dilationFrame hL).apply_symm_apply u,
        (S.scaling L).apply_symm_apply]
    change T (S.M u' ((S.scaling L).symm v)) = S.M u' (T ((S.scaling L).symm v)) at hOp
    rw [h1, (S.scaling L).apply_symm_apply, h1] at hOp
    change S.scaling L (T ((S.scaling L).symm (S.M u v))) =
      S.M u (S.scaling L (T ((S.scaling L).symm v)))
    rw [hOp, (S.scaling L).apply_symm_apply]
  have hTwist := shearTwist_commutes_of_white a S b d T' hComm (-1 / c.hbar)
  show Commute _ _
  apply ContinuousLinearMap.ext
  intro v
  have h := hTwist (S.scaling L v)
  change (S.scaling L (T ((S.scaling L).symm (a.twist S b d (S.scaling L v))))) =
    a.twist S b d (S.scaling L (T ((S.scaling L).symm (S.scaling L v)))) at h
  rw [(S.scaling L).symm_apply_apply] at h
  change (S.scaling L).symm (a.twist S b d (S.scaling L (T v))) =
    T ((S.scaling L).symm (a.twist S b d (S.scaling L v)))
  rw [← h, (S.scaling L).symm_apply_apply]

/-- Once the ordinary displacement is in the chosen enlarged algebra,
the original physical Weyl belongs after precisely the installed transport. -/
theorem intervalRead_enlarged (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {L R : ℝ} (hL : 0 < L) (hR : L * shearRadius a ≤ R) {Y : Profile}
    (hY : smoothList Y I.range)
    (hOrd : unitaryOp (x.F.D (B.test Y)) ∈
      generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) :
    pullOp (intervalTransport x L) (intervalRead w B L Y) ∈
      generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)) := by
  have hF := fock_eq a S b hBoundary
  have hf : Amplitude (B.test Y) := (B.finite Y hY).1
  let d := shift (dilate L (B.test Y))
  have hPull : pullOp (intervalTransport x L) (intervalRead w B L Y) =
      unitaryOp (x.F.D (B.test Y)) * pullOp (S.scaling L) (unitaryOp (a.twist S b d)) := by
    ext v
    change (x.F.scaling L).symm (x.J.symm
      (w.W (dilate L (B.test Y)) (x.J (x.F.scaling L v)))) =
      x.F.D (B.test Y) ((S.scaling L).symm (a.twist S b d ((S.scaling L) v)))
    rw [field_action x a S b hBoundary w (dilate_valid hL hf), x.J.symm_apply_apply, hF]
    change (S.scaling L).symm (a.W S b (dilate L (B.test Y)) (S.scaling L v)) =
      S.displacement (B.test Y) ((S.scaling L).symm (a.twist S b d (S.scaling L v)))
    rw [a.W_apply]
    apply (S.scaling L).injective
    rw [(S.scaling L).apply_symm_apply, S.scaling_displacement hL hf, (S.scaling L).apply_symm_apply]
  rw [hPull]
  intro T hT
  exact (hOrd T hT).mul_left (pulled_twist_mem B' t a S b hF hL hR d T hT)

/-- All the transported interval observables lie in the same enlarged
algebra, provided its interval component contains the ordinary generators. -/
theorem intervalAlgebra_enlarged (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {L R : ℝ} (hL : 0 < L) (hR : L * shearRadius a ≤ R) (species : Set Species)
    (hOrd : ∀ Y, chosen species Y → smoothList Y I.range →
      unitaryOp (x.F.D (B.test Y)) ∈
        generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) :
    pullOp (intervalTransport x L) '' intervalAlgebra w B species L ⊆
      generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)) := by
  let J : Algebra x.H := {A | ∃ Y, chosen species Y ∧ smoothList Y I.range ∧ A = intervalRead w B L Y}
  let G := screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)
  change pullOp (intervalTransport x L) '' generated J ⊆ generated G
  rw [markPull_generated]
  intro A hA T hT
  apply hA T
  rintro _ (⟨_, ⟨Y, hY, hs, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨Y, hY, hs, rfl⟩, rfl⟩, rfl⟩)
  · exact (intervalRead_enlarged w B B' t a S b hBoundary hL hR hs (hOrd Y hY hs) T hT).symm
  · have hAdj := (intervalRead_enlarged w B B' t a S b hBoundary hL hR hs (hOrd Y hY hs))
    exact ((generated_mem_adjoint hAdj) T hT).symm

end QG.Scalar.Measurements.Area.Physical
