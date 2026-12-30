import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnCorner
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnRecovery

/-! Use the product of the physical age and spatial placement measures to
evaluate the fixed-input corner on countably many mass and fraction rows. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Barriers

private theorem returnSection_swap {A U X : Type*}
    [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace X]
    (μ : Measure A) (η : Measure U) (ν : Measure X) [SFinite μ] [SFinite η] [SFinite ν] :
    MeasurePreserving (fun p : A × U × X => (p.2.1, p.1, p.2.2))
      (μ.prod (η.prod ν)) (η.prod (μ.prod ν)) :=
  (measurePreserving_prodAssoc η μ ν).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := η)).prod
      (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc μ η ν).symm MeasurableEquiv.prodAssoc))

private theorem ae_returnSection_of_age_space {A U X : Type*}
    [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace X]
    (μ : Measure A) (η : Measure U) (ν : Measure X) [SFinite μ] [SFinite η] [SFinite ν]
    {P : A × U × X → Prop} (hP : NullMeasurableSet {p | P p} (μ.prod (η.prod ν)))
    (h : ∀ᵐ u ∂η, ∀ᵐ p ∂μ.prod ν, P (p.1, u, p.2)) :
    ∀ᵐ p ∂μ.prod (η.prod ν), P p := by
  have hForward := returnSection_swap η μ ν
  have hBackward := returnSection_swap μ η ν
  obtain ⟨S, hS, hEq⟩ := hP
  have hSwapped := hForward.quasiMeasurePreserving.ae hEq
  have hSlices := Measure.ae_ae_of_ae_prod hSwapped
  have hAll : ∀ᵐ p : U × A × X ∂η.prod (μ.prod ν), (p.2.1, p.1, p.2.2) ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae (hForward.measurable hS)).2
    filter_upwards [h, hSlices] with u hu hEqU
    filter_upwards [hu, hEqU] with p hp he
    exact he.mp hp
  have hOut := hBackward.quasiMeasurePreserving.ae hAll
  filter_upwards [hOut, hEq] with p hp he
  exact he.mpr hp

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- For each fixed age the entering vector is fixed on each mass and fraction
row. The transfer input supplies joint measurability on the original measure. -/
theorem incidentReturnAgreement_of_countable_rows {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E) {ι : Type*} [Countable ι] (rows : ι → ℝ × ℝ)
    [SFinite (a.released.placement R).labelMeasure]
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hRows : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      (BH.total (labelAt t p), (labelAt t p).2.2.1) ∈ range rows)
    (hInput : AEStronglyMeasurable (incidentTransferInput a R t v) (sectionMeasure a R)) :
    incidentReturnAgreement C v := by
  apply (incidentReturnAgreement_iff C v).2
  let μ := (a.released.placement R).labelMeasure
  let admitted := incidentReturnAdmission B t
  let returned := C.pre (T.decode R t v)
  let input := incidentTransferInput a R t v
  let V := classified a true true
  have hAdmit : MeasurableSet admitted := measurableSet_incidentReturnAdmission t
  have hV := V.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable returned)
  have hP : NullMeasurableSet {p | p ∈ admitted → input p = V (returned p)} (sectionMeasure a R) := by
    have he : {p | p ∈ admitted → input p = V (returned p)} =
        admittedᶜ ∪ {p | input p = V (returned p)} := by
      ext p
      exact imp_iff_not_or
    rw [he]
    exact hAdmit.compl.nullMeasurableSet.union (hInput.nullMeasurableSet_eq_fun hV)
  apply ae_returnSection_of_age_space μ (volume : Measure ℝ) (volume : Measure Space3) hP
  have hSwap := (returnSection_swap (volume : Measure ℝ) μ
    (volume : Measure Space3)).quasiMeasurePreserving
  have hSupport := Measure.ae_ae_of_ae_prod (hSwap.ae hRows)
  have hFull := Measure.ae_ae_of_ae_prod (hSwap.ae (incidentReturn_originalSection C v hMeasure))
  filter_upwards [hSupport, hFull] with u hRowsU hFullU
  let entered (j : ℕ) (k : ι) :=
    Canonical.BH.analysed B.clock B.Y.Z j (rows k).1 (rows k).2 (a.released.line R t v j) u
  have hFixed : ∀ᵐ p : Front.Fine × Space3 ∂μ.prod volume,
      ∀ j k, p.1.1.2.2.2.2.2.1 = true →
        a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
            (a.released.spatial.full j (rows k).1 (rows k).2 (entered j k) p) =
          a.released.spatial.split.pair
            (a.released.spatial.read j (rows k).1 (rows k).2 (a.read.vac (entered j k)) p) x.o :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      a.released.vacuumCorner R j (rows k).1 (rows k).2 (entered j k)
  filter_upwards [hRowsU, hFullU, hFixed] with p hp hf hCorner hGate
  let q : ReleaseIndex := (p.1, u, p.2)
  let l := labelAt t q
  have hAge : t - shift l = u := by
    change t - (t-u) = u
    ring
  have hDelay : u ∈ aboveDelay B.clock.s l.1 := by
    rw [← hAge]
    exact hGate.1.2.1
  have hLive : p.1.1.2.2.2.2.2.1 = true := congrArg Prod.fst hGate.1.2.2
  obtain ⟨k, hk⟩ := hp hGate
  have hb : (rows k).1 = BH.total l := congrArg Prod.fst hk
  have hz : (rows k).2 = l.2.2.1 := congrArg Prod.snd hk
  have hRow := hCorner l.1 k hLive
  simp only [entered, hb, hz] at hRow
  change input q = V (returned q)
  rw [show returned q = _ from hf hGate]
  dsimp only [input, incidentTransferInput, V, classified]
  rw [ite_eq_left ⟨hGate.1.1, hDelay, hGate.1.2.2, hGate.2⟩,
    a.released.residualCoordinates R]
  exact hRow.symm

private theorem incidentTransferCut_coefficients {R t : ℝ}
    (hR : 0 < R) (v : x.H.E) (N : ℕ) :
    (transferCut N).indicator (fun p => (a.released.releasedField R hR t true).fibre p
      (incidentTransferInput a R t v p)) = fun p : ReleaseIndex =>
      let q := p.1
      let u := p.2.1
      let X := p.2.2
      let l := atAge q t u X
      if QG.Canonical.BH.valid B.clock.s l ∧ 3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u ∧
          selected l ∧ q.2.1 = true ∧ |u| ≤ N ∧ ‖X‖ ≤ N then
        let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (a.released.line R t v l.1) u
        (a.released.releasedField R hR t true).fibre p ((a.released.placement R).residual.pair
          (a.released.spatial.read l.1 (total l) l.2.2.1 (a.read.vac entered) (q, X)) x.o)
      else 0 := by
  funext p
  dsimp only
  by_cases hp : p ∈ transferCut N
  · rw [indicator_of_mem hp]
    simp only [incidentTransferInput, hp.1, hp.2, and_true]
    split <;> simp
  · rw [indicator_of_notMem hp]
    rw [ite_eq_right (fun h => hp ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]

private theorem transferCut_stabilizes {E : Type*} [TopologicalSpace E] [Zero E]
    (g : ReleaseIndex → E) (p : ReleaseIndex) :
    Tendsto (fun N => (transferCut N).indicator g p) atTop (𝓝 (g p)) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max |p.2.1| ‖p.2.2‖)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop M] with N hN
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast hN
  have hp : p ∈ transferCut N :=
    ⟨(le_max_left ..).trans (hM.trans hMN), (le_max_right ..).trans (hM.trans hMN)⟩
  exact (indicator_of_mem hp g).symm

/-- The transfer test makes each compact section measurable after the
installed isometry. The isometry recovers the input's Hilbert coordinates. -/
theorem incidentInput_aestronglyMeasurable_of_transfers {R t : ℝ}
    (hR : 0 < R) (v : x.H.E) (m : ℕ) (hTransfer : a.released.transfers R hR t v m) :
    AEStronglyMeasurable (incidentTransferInput a R t v) (sectionMeasure a R) := by
  let ν := sectionMeasure a R
  let W := a.released.releasedField R hR t true
  let input := incidentTransferInput a R t v
  let g (p : ReleaseIndex) := W.fibre p (input p)
  obtain ⟨_, _, hCompact, _, _⟩ := hTransfer
  have hg : AEStronglyMeasurable g ν := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N => (transferCut N).indicator g)
    · intro N
      rw [show (transferCut N).indicator g = _ from incidentTransferCut_coefficients (a := a) (t := t) hR v N]
      exact (hCompact N).2.aestronglyMeasurable
    · exact ae_of_all _ fun p => transferCut_stabilizes g p
  borelize x.H.E
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ x.H.E
  let : Countable ι := by
    apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/3))
    · intro i j hij
      apply Metric.ball_disjoint_ball
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1, b.orthonormal.1, b.orthonormal.2 hij]
        norm_num
      nlinarith only [hsq, norm_nonneg (b i - b j)]
    · exact fun _ => Metric.isOpen_ball
    · intro i
      exact ⟨b i, Metric.mem_ball_self (by norm_num)⟩
  have hSeries (p : ReleaseIndex) : input p = ∑' i, ⟪W.fibre p (b i), g p⟫_ℂ • b i := by
    simpa only [b.repr_apply_apply, g, (W.fibre p).inner_map_map] using
      (b.hasSum_repr (input p)).tsum_eq.symm
  change AEStronglyMeasurable input ν
  have hMeas : AEMeasurable (fun p => ∑' i, ⟪W.fibre p (b i), g p⟫_ℂ • b i) ν :=
    AEMeasurable.tsum fun i =>
      (((W.apply_measurable (v := fun _ => b i)
        aestronglyMeasurable_const).inner hg).aemeasurable).smul aemeasurable_const
  exact hMeas.aestronglyMeasurable.congr (ae_of_all _ fun p => (hSeries p).symm)

/-- With countable support of the admitted raw placement, the existing
physical transfer bound yields recovery at the advertised inverse power. -/
theorem returnChart_recovers_of_countable_rows {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 5 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (m : ℕ) {ι : Type*} [Countable ι] (rows : ι → ℝ × ℝ) [SFinite (a.released.placement R).labelMeasure]
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hRows : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      (BH.total (labelAt t p), (labelAt t p).2.2.1) ∈ range rows)
    (hTransfer : a.released.transfers R hR t v (4*(m+2))) : C.recovers hR v m := by
  apply returnChart_recovers_of_incidentReturnAgreement C hR hLarge v hv m _ hTransfer
  exact incidentReturnAgreement_of_countable_rows C v rows hMeasure hRows
    (incidentInput_aestronglyMeasurable_of_transfers hR v _ hTransfer)

/-- The original two partition outcomes, including the two clipped
fraction endpoints, before the signed prompt and spatial analysis. -/
def incidentPartitionRow (s : Schedule) (k : ℕ × ℤ × ℤ) : ℝ × ℝ :=
  ((k.2.1 : ℝ) * BH.weight s k.1, min (max ((k.2.2 : ℝ) * s.ζ k.1) 0) (1/8))

/-- The age and centre redating leaves the two original partition outcomes
unchanged. A witness on the raw label measure therefore supplies the
support premise of the recovery theorem. -/
theorem incidentReturn_rows_of_raw_partition {R t : ℝ}
    (hRaw : ∀ᵐ q : Front.Fine ∂(a.released.placement R).labelMeasure,
      (BH.total q.1, q.1.2.2.1) ∈ range (incidentPartitionRow B.clock.s)) :
    ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      (BH.total (labelAt t p), (labelAt t p).2.2.1) ∈ range (incidentPartitionRow B.clock.s) :=
  ((Measure.quasiMeasurePreserving_fst
    (μ := (a.released.placement R).labelMeasure)
    (ν := (volume : Measure (ℝ × Space3)))).ae hRaw).mono fun _ h _ => h

end QG.Scalar.Barriers
