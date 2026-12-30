import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation

/-! The original finite signed admission on proper frames and the
continued fields on the installed opening's Haar measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed fieldContinued seed travelling)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalSignedAdmissionMeasurable

set_option maxHeartbeats 500000

open private partnerSpinFrame_closed from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private signed_continuous from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot


private abbrev ProperFrame := {g : Mat3 // spinFrame g}

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b}

section Admission

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {O : QG.Canonical.BH.IdleLaw.Opening B s} (G : Feed p O)

private theorem forward_continuous_of_full (a : PartnerFrame.Signs)
    (h : ∀ v : x.H.E, Continuous (fun g : ProperFrame => O.axes.full g.val a v))
    (u : (Dits O.orient).E) :
    Continuous (fun g : ProperFrame => G.admission.rotate g.val a u) := by
  let I : (Dits O.orient).E →L[ℂ] x.H.E := G.sections.pre.toContinuousLinearMap
  have he (g : ProperFrame) : G.admission.rotate g.val a u =
      I.adjoint (O.axes.full g.val a (I u)) := by
    change G.admission.rotate g.val a u =
      I.adjoint (O.axes.full g.val a (G.sections.pre u))
    rw [G.admission.action g.val g.property a u]
    exact (DFunLike.congr_fun G.sections.pre.adjoint_comp_self _).symm
  simp only [he]
  exact I.adjoint.continuous.comp (h (I u))

private theorem inverse_continuous_of_forward (a : PartnerFrame.Signs)
    (h : ∀ v : (Dits O.orient).E, Continuous (fun g : ProperFrame => G.admission.rotate g.val a v))
    (u : (Dits O.orient).E) : Continuous (fun g : ProperFrame => (G.admission.rotate g.val a).symm u) := by
  let U (g : ProperFrame) : Unitary (Dits O.orient) (Dits O.orient) := G.admission.rotate g.val a
  change Continuous (fun g => (U g).symm u)
  refine continuous_iff_continuousAt.mpr fun g => ?_
  let v := (U g).symm u
  have hf := ((h v).continuousAt (x := g)).tendsto
  change Tendsto (fun h => U h v) (𝓝 g) (𝓝 (U g v)) at hf
  have hconst : Tendsto (fun _ : ProperFrame => u) (𝓝 g) (𝓝 u) := tendsto_const_nhds
  have hd : Tendsto (fun h => dist u (U h v)) (𝓝 g) (𝓝 0) := by
    simpa only [v, LinearIsometryEquiv.apply_symm_apply, dist_self] using hconst.dist hf
  change Tendsto (fun h => (U h).symm u) (𝓝 g) (𝓝 v)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine hd.congr fun h => ?_
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (U h).isometry.dist_eq ((U h).symm u) v

private def measurableAdmission : PartnerEntry.Admission O.axes G.sections where
  rotate g a := if spinFrame g then G.admission.rotate g a else LinearIsometryEquiv.refl ℂ _
  unsigned g hg := by simpa only [hg, ite_true] using G.admission.unsigned g hg
  action g hg a u := by simpa only [hg, ite_true] using G.admission.action g hg a u
  reproduce := G.admission.reproduce

private def measurableFeed : Feed p O :=
  { G with admission := measurableAdmission G }

private theorem measurableAdmission_eq {g : Mat3} (hg : spinFrame g) (a : PartnerFrame.Signs) :
    (measurableFeed G).admission.rotate g a = G.admission.rotate g a := by
  simp only [measurableFeed, measurableAdmission, hg, ite_true]

private theorem measurableFeed_admission (a : PartnerFrame.Signs) (j : Fin O.orient)
    (h : Continuous (fun g : ProperFrame => (G.admission.rotate g.val a).symm (ket j))) :
    StronglyMeasurable (fun g : Mat3 => ((measurableFeed G).admission.rotate g a).symm (ket j)) := by
  let : BorelSpace Mat3 := inferInstanceAs (BorelSpace (Axis → Axis → ℝ))
  borelize (Dits O.orient).E
  apply Measurable.stronglyMeasurable
  apply measurable_of_restrict_of_restrict_compl partnerSpinFrame_closed.measurableSet
  · have he (g : ProperFrame) :
        ((measurableFeed G).admission.rotate g.val a).symm (ket j) =
          (G.admission.rotate g.val a).symm (ket j) := by
      rw [measurableAdmission_eq G g.property a]
    change Measurable (fun g : ProperFrame => ((measurableFeed G).admission.rotate g.val a).symm (ket j))
    simp only [he]
    exact h.measurable
  · have he (g : ({g : Mat3 | spinFrame g}ᶜ : Set Mat3)) :
        ((measurableFeed G).admission.rotate g.val a).symm (ket j) = ket j := by
      have hrot : (measurableFeed G).admission.rotate g.val a =
          LinearIsometryEquiv.refl ℂ (Dits O.orient).E :=
        ite_eq_right (show ¬ spinFrame g.val from g.property)
      exact congrArg (fun U : Unitary (Dits O.orient) (Dits O.orient) => U.symm (ket j)) hrot
    change Measurable (fun g : ({g : Mat3 | spinFrame g}ᶜ : Set Mat3) =>
      ((measurableFeed G).admission.rotate g.val a).symm (ket j))
    simp only [he]
    exact measurable_const

private theorem fieldContinued_eq_of_proper (v : x.H.E) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (z : Slot) (k : Four) :
    fieldContinued (measurableFeed G) v g a z k = fieldContinued G v g a z k := by
  simp only [fieldContinued, Feed.place, travelling, seed, PartnerEntry.seed, measurableFeed,
    measurableAdmission, hg, ite_true]

private theorem inverse_ae_of_continuous (a : PartnerFrame.Signs) (j : Fin O.orient)
    (h : Continuous (fun g : ProperFrame => (G.admission.rotate g.val a).symm (ket j))) :
    AEStronglyMeasurable (fun g : Mat3 => (G.admission.rotate g a).symm (ket j)) O.frame.μ := by
  refine ((measurableFeed_admission G a j h).aestronglyMeasurable).congr ?_
  filter_upwards [O.frame.uniform.2.1] with g hg
  rw [measurableAdmission_eq G hg a]

private theorem memLp_of_measurableFeed (v : x.H.E) (a : PartnerFrame.Signs) (z : Slot)
    (h : MemLp (fun k : Mat3 × Four => fieldContinued (measurableFeed G) v k.1 a z k.2)
      2 (O.frame.μ.prod volume)) :
    MemLp (fun k : Mat3 × Four => fieldContinued G v k.1 a z k.2) 2 (O.frame.μ.prod volume) := by
  refine (memLp_congr_ae ?_).1 h
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := O.frame.μ)
    (ν := (volume : Measure Four))).ae O.frame.uniform.2.1] with k hk
  exact fieldContinued_eq_of_proper G v hk a z k.2

end Admission

section Opening

variable {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
    (E : PhysicalStationaryOpening.Inputs B l.val.val)

local notation "P" => (PhysicalStationaryOpening.opening D q l E)

/-- The finite original admission on proper frames is the compression
of the specified signed field action through its old pre-isometry. -/
theorem forward_continuous (G : Feed p P) (a : PartnerFrame.Signs) (u : (Dits (P).orient).E) :
    Continuous (fun g : ProperFrame => G.admission.rotate g.val a u) :=
  forward_continuous_of_full (O := P) G a (signed_continuous x a) u

/-- Inversion preserves the strong continuity of the original unitary
admission on proper frames. -/
theorem inverse_continuous (G : Feed p P) (a : PartnerFrame.Signs) (u : (Dits (P).orient).E) :
    Continuous (fun g : ProperFrame => (G.admission.rotate g.val a).symm u) :=
  inverse_continuous_of_forward (O := P) G a (forward_continuous D q l E G a) u

private theorem openingAdmissionMeasurable (G : Feed p P) :
    PhysicalOpeningContinuation.SignedAdmissionMeasurable D q l E (measurableFeed G) :=
  fun a j => measurableFeed_admission G a j (inverse_continuous D q l E G a (ket j))

/-- The finite inverse orbit of the original admission is strongly
measurable almost everywhere for the opening's Haar law. -/
theorem inverse_aestronglyMeasurable (G : Feed p P) (a : PartnerFrame.Signs) (j : Fin (P).orient) :
    AEStronglyMeasurable (fun g : Mat3 => (G.admission.rotate g a).symm (ket j)) (P).frame.μ :=
  inverse_ae_of_continuous (O := P) G a j (inverse_continuous D q l E G a (ket j))

/-- The literal continued field of the original feed is square integrable
on the opening's own Haar probability times the original recoil volume. -/
theorem fieldContinued_memLp (G : Feed p P) (v : x.H.E) (a : PartnerFrame.Signs) (z : Slot) :
    MemLp (fun k : Mat3 × Four => fieldContinued G v k.1 a z k.2)
      2 ((P).frame.μ.prod volume) :=
  memLp_of_measurableFeed (O := P) G v a z
    (PhysicalOpeningContinuation.fieldContinued_memLp D q l E (measurableFeed G)
      (openingAdmissionMeasurable D q l E G) v a z)

/-- The exact per-frame L² witnesses for the original travelling read. -/
theorem fieldContinued_sections (G : Feed p P) (v : x.H.E) (z : Slot) :
    ∀ᵐ g ∂(P).frame.μ, ∀ a : PartnerFrame.Signs, MemLp (fieldContinued G v g a z) 2 volume :=
  PhysicalPackedContinuationL2.fieldContinued_sections («P» := P) G v z
    (fun a => fieldContinued_memLp D q l E G v a z)

/-- Bare coefficient synthesis for the original supplied feed with its
original admission and packed radial keys. -/
theorem exists_packedCoefficient (G : Feed p P) (v : x.H.E) (z : Slot) :
    ∃ V : PhysicalPolygonRead.Coefficients P,
      PhysicalPolygonResidualCoefficients.CoefficientIdentity G v z V :=
  PhysicalPackedCoefficientSynthesis.exists_coefficient («P» := P) G v z
    (fun a => fieldContinued_memLp D q l E G v a z)
    (PhysicalOpeningContinuation.packed_key_memLp D q l E)

end Opening

end QG.Scalar.Microscopic.PhysicalSignedAdmissionMeasurable
