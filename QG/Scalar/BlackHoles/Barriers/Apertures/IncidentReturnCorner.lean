import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCoordinates

/-! Upgrade the fixed-parameter vacuum corner when its actual coefficient
representatives have the requisite continuity almost everywhere. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

private theorem incidentCorner_dropAge (μ : Measure Front.Fine) {P : Front.Fine × Space3 → Prop}
    (h : ∀ᵐ q ∂μ.prod volume, P q) : ∀ᵐ p : ReleaseIndex ∂μ.prod volume, P (p.1, p.2.2) := by
  obtain ⟨N, hN, hMeas, hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hAvoid : ∀ᵐ q ∂μ.prod (volume : Measure Space3), q ∉ N := by
    apply ae_iff.mpr
    convert hNull using 2
    ext q
    simp
  have hPre : MeasurableSet {p : ReleaseIndex | (p.1, p.2.2) ∉ N} :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hMeas.compl
  have hLift : ∀ᵐ p : ReleaseIndex ∂μ.prod volume, (p.1, p.2.2) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hPre).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hAvoid] with q hq
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Space3))).ae hq
  exact hLift.mono (fun _ hmem => not_not.mp fun hp => hmem (hN hp))

private theorem ae_all_of_continuous_zero {ι X E : Type*} [MeasurableSpace X]
    [TopologicalSpace ι] [SeparableSpace ι] [Nonempty ι] [TopologicalSpace E] [T2Space E] [Zero E]
    {μ : Measure X} {L : X → ι → E} {P : X → Prop}
    (hZero : ∀ i, ∀ᵐ p ∂μ, P p → L p i = 0)
    (hContinuous : ∀ᵐ p ∂μ, P p → Continuous (L p)) :
    ∀ᵐ p ∂μ, P p → ∀ i, L p i = 0 := by
  have hDense : ∀ᵐ p ∂μ, ∀ n : ℕ, P p → L p (denseSeq ι n) = 0 :=
    ae_all_iff.mpr fun n => hZero (denseSeq ι n)
  filter_upwards [hDense, hContinuous] with p hz hc hp i
  exact congrFun ((denseRange_denseSeq ι).equalizer (hc hp) continuous_const
    (funext fun n => hz n hp)) i

/-- The mismatch of the two vacuum-corner representatives at one spatial
index, for fixed regular-energy parameters and input vector. -/
def incidentVacuumCornerDifference (a : QG.Canonical.BH.Inputs B)
    (j : ℕ) (b z : ℝ) (u : x.H.E) (p : Front.Fine × Space3) : x.H.E :=
  a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o) (a.released.spatial.full j b z u p) -
    a.released.spatial.split.pair (a.released.spatial.read j b z (a.read.vac u) p) x.o

private theorem incidentCorner_fixed_ae (R : ℝ) (j : ℕ) (b z : ℝ) (u : x.H.E) :
    ∀ᵐ p : Front.Fine × Space3 ∂(a.released.placement R).labelMeasure.prod volume,
      p.1.1.2.2.2.2.2.1 = true → incidentVacuumCornerDifference a j b z u p = 0 :=
  (a.released.vacuumCorner R j b z u).mono (fun _ hp hLive => sub_eq_zero.mpr (hp hLive))

/-- If the discrepancy is jointly continuous in the mass, fraction and
input at almost every live spatial index, the fixed-parameter corner gives
the required identity for the actual varying input and labels. -/
theorem incidentReturnAgreement_of_continuous_vacuumCorner {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hContinuous : ∀ᵐ p : Front.Fine × Space3 ∂(a.released.placement R).labelMeasure.prod volume,
      p.1.1.2.2.2.2.2.1 = true → ∀ j, Continuous (fun u : ℝ × ℝ × x.H.E =>
        incidentVacuumCornerDifference a j u.1 u.2.1 u.2.2 p)) : incidentReturnAgreement C v := by
  apply incidentReturnAgreement_of_diagonal_vacuumCorner C v hMeasure
  have hAll : ∀ᵐ p : Front.Fine × Space3 ∂(a.released.placement R).labelMeasure.prod volume,
      ∀ j (u : ℝ × ℝ × x.H.E), p.1.1.2.2.2.2.2.1 = true →
        incidentVacuumCornerDifference a j u.1 u.2.1 u.2.2 p = 0 := by
    apply ae_all_iff.mpr
    intro j
    have h := ae_all_of_continuous_zero (fun u : ℝ × ℝ × x.H.E =>
      incidentCorner_fixed_ae (a := a) R j u.1 u.2.1 u.2.2)
      (hContinuous.mono fun _ hp hL => hp hL j)
    exact h.mono fun _ hp u hL => hp hL u
  have hLift := incidentCorner_dropAge (a.released.placement R).labelMeasure hAll
  filter_upwards [hLift] with p hp hAdmit
  have hLive : p.1.1.2.2.2.2.2.1 = true := congrArg Prod.fst hAdmit.1.2.2
  dsimp only
  apply sub_eq_zero.mp
  exact hp (labelAt t p).1 ((BH.total (labelAt t p)), (labelAt t p).2.2.1, _) hLive

/-- On a countable set of admitted mass and fraction pairs, continuity in
the Hilbert vector on each row suffices. `rows` enumerates the pairs on the
actual product carrier rather than the pushforward law of a chosen input. -/
theorem incidentReturnAgreement_of_countable_vacuumCorner {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E) (rows : ℕ → ℝ × ℝ)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hRows : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      (BH.total (labelAt t p), (labelAt t p).2.2.1) ∈ range rows)
    (hContinuous : ∀ᵐ p : Front.Fine × Space3 ∂(a.released.placement R).labelMeasure.prod volume,
      p.1.1.2.2.2.2.2.1 = true → ∀ j k, Continuous (fun u : x.H.E =>
        incidentVacuumCornerDifference a j (rows k).1 (rows k).2 u p)) :
    incidentReturnAgreement C v := by
  apply incidentReturnAgreement_of_diagonal_vacuumCorner C v hMeasure
  have hAll : ∀ᵐ p : Front.Fine × Space3 ∂(a.released.placement R).labelMeasure.prod volume,
      ∀ j k (u : x.H.E), p.1.1.2.2.2.2.2.1 = true →
        incidentVacuumCornerDifference a j (rows k).1 (rows k).2 u p = 0 := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    have h := ae_all_of_continuous_zero (incidentCorner_fixed_ae (a := a) R j (rows k).1 (rows k).2)
      (hContinuous.mono fun _ hp hL => hp hL j k)
    exact h.mono fun _ hp u hL => hp hL u
  have hLift := incidentCorner_dropAge (a.released.placement R).labelMeasure hAll
  filter_upwards [hRows, hLift] with p hRow hp hAdmit
  have hLive : p.1.1.2.2.2.2.2.1 = true := congrArg Prod.fst hAdmit.1.2.2
  obtain ⟨k, hk⟩ := hRow hAdmit
  dsimp only
  apply sub_eq_zero.mp
  let l := labelAt t p
  let u := Canonical.BH.analysed B.clock B.Y.Z l.1 (BH.total l) l.2.2.1 (a.released.line R t v l.1) p.2.1
  change incidentVacuumCornerDifference a l.1 (BH.total l) l.2.2.1 u (p.1,p.2.2) = 0
  have h := hp l.1 k u hLive
  rw [hk] at h
  exact h

end QG.Scalar.Barriers
