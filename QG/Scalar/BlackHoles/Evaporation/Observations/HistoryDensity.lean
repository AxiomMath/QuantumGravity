import QG.Scalar.BlackHoles.Evaporation.Observations.RecordPrice
import QG.Witness.Dilation

/-! Raw age and Fourier-distance density on the actual sorted old leg. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexOrder ENNReal InnerProductSpace Topology

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.BH.IdleLaw

private theorem history_ev_nonneg {H : Hilbert} {Q : Op H} (hQ : 0 ≤ Q) (u : H.E) :
    0 ≤ (ev u Q).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).re_inner_nonneg_right u

private theorem history_ev_bound {H : Hilbert} {Q : Op H} {M : ℝ} (hQ : ‖Q‖ ≤ M) (u : H.E) :
    ‖(ev u Q).re‖ ≤ M * ‖u‖ ^ 2 :=
  (Complex.abs_re_le_norm _).trans (QG.Recognition.diagonalBound hQ u)

private theorem history_ev_continuous {H K : Hilbert} (L : Channel H K) {P : ℝ → Op K}
    (hP : Continuous P) : Continuous (fun z : H.E × ℝ => (ev z.1 (L.pull (P z.2))).re) :=
  Complex.continuous_re.comp (continuous_fst.inner
    ((L.pull.continuous.comp (hP.comp continuous_snd)).clm_apply continuous_fst))

private theorem history_ev_summable {H : Hilbert} (Q : Op H) {u : ℕ → H.E}
    (hu : Summable fun n => ‖u n‖ ^ 2) : Summable fun n => ev (u n) Q :=
  (hu.mul_left ‖Q‖).of_norm_bounded fun n => QG.Recognition.diagonalBound le_rfl (u n)

/-- Normality passes both the whole-line estimate and every measurable
distance-event identity through the same channel, for each input vector. -/
theorem historyChannel_integrals {H K : Hilbert} (L : Channel H K) (P : ℝ → Op K)
    (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d) {C : ℝ} (hC : 0 ≤ C)
    (hwhole : ∀ u, Integrable (fun d => (ev u (P d)).re) ∧
      (∫ d, (ev u (P d)).re) ≤ C * ‖u‖ ^ 2) (w : H.E) :
    (∀ d, 0 ≤ (ev w (L.pull (P d))).re) ∧
    Integrable (fun d => (ev w (L.pull (P d))).re) ∧
    (∫ d, (ev w (L.pull (P d))).re) ≤ C * ‖w‖ ^ 2 ∧
    ∀ U : Set ℝ, MeasurableSet U → ∀ Q : Op K,
      (∀ u, (ev u Q).re = ∫ d in U, (ev u (P d)).re) →
      (ev w (L.pull Q)).re = ∫ d in U, (ev w (L.pull (P d))).re := by
  obtain ⟨u, hu, hmass, hnormal⟩ := QG.Witness.vectorNormal L.toOperation w
  have hseries (Q : Op K) : (ev w (L.pull Q)).re = ∑' n, (ev (u n) Q).re := by
    change (⟪w, L.pull Q w⟫_ℂ).re = _
    rw [hnormal Q]
    exact Complex.re_tsum (history_ev_summable Q hu)
  let f (n : ℕ) (d : ℝ) := (ev (u n) (P d)).re
  have hpos (n d) : 0 ≤ f n d := history_ev_nonneg (hP d) (u n)
  have hpull (d : ℝ) : 0 ≤ (ev w (L.pull (P d))).re := by
    rw [hseries]
    exact tsum_nonneg fun n => hpos n d
  have hint (n : ℕ) : Integrable (f n) := (hwhole (u n)).1
  have hbudget (n : ℕ) : (∫ d, f n d) ≤ C * ‖u n‖ ^ 2 := (hwhole (u n)).2
  have hsum : Summable (fun n => ∫ d, f n d) :=
    (hu.mul_left C).of_nonneg_of_le (fun n => integral_nonneg (hpos n)) hbudget
  have hsumNorm (U : Set ℝ) : Summable (fun n => ∫ d in U, ‖f n d‖) := by
    have hdom (n : ℕ) : (∫ d in U, ‖f n d‖) ≤ C * ‖u n‖ ^ 2 := by
      simp_rw [Real.norm_of_nonneg (hpos n _)]
      exact (setIntegral_le_integral (hint n) (.of_forall (hpos n))).trans (hbudget n)
    exact (hu.mul_left C).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hdom
  have hmeas : AEStronglyMeasurable (fun d => (ev w (L.pull (P d))).re) volume :=
    ((history_ev_continuous L hPcont).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hfin : Integrable (fun d => (ev w (L.pull (P d))).re) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas (.of_forall hpull)).mp
    have he (d : ℝ) : ENNReal.ofReal (ev w (L.pull (P d))).re =
        ∑' n, ENNReal.ofReal (f n d) := by
      rw [hseries]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => hpos n d)
        (Complex.reCLM.summable (history_ev_summable (P d) hu))
    simp_rw [he]
    rw [lintegral_tsum (fun n => (hint n).aemeasurable.ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall (hpos _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hpos n)) hsum]
    exact ENNReal.ofReal_ne_top
  have hinter (U : Set ℝ) : (∫ d in U, (ev w (L.pull (P d))).re) =
      ∑' n, ∫ d in U, f n d := by
    simp_rw [hseries]
    exact (integral_tsum_of_summable_integral_norm (fun n => (hint n).integrableOn)
      (hsumNorm U)).symm
  refine ⟨hpull, hfin, ?_, ?_⟩
  · rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), hinter]
    simp only [Measure.restrict_univ]
    calc
      _ ≤ ∑' n, C * ‖u n‖ ^ 2 := hsum.tsum_le_tsum hbudget (hu.mul_left C)
      _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hmass hC
  · intro U _ Q hQ
    rw [hseries, hinter]
    exact tsum_congr fun n => hQ (u n)


section Raw

variable {H K : Hilbert} {E : Type*} [MeasurableSpace E]
  {μ : Measure E} [SFinite μ]
  (L : Channel H K) (P : ℝ → Op K) (ψ : ℝ × E → H.E)

private def historyKernel (z : (ℝ × E) × ℝ) : ℝ :=
  (ev (ψ z.1) (L.pull (P z.2))).re

private theorem historyKernel_measurable (hψ : StronglyMeasurable ψ) (hP : Continuous P) :
    StronglyMeasurable (historyKernel L P ψ) :=
  (history_ev_continuous L hP).comp_stronglyMeasurable
    ((hψ.comp_measurable measurable_fst).prodMk measurable_snd.stronglyMeasurable)

omit [SFinite μ] in
private theorem historyKernel_integrable (hψ : StronglyMeasurable ψ)
    (hψsq : Integrable (fun z => ‖ψ z‖ ^ 2) ((volume : Measure ℝ).prod μ))
    (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d) {C : ℝ} (hC : 0 ≤ C)
    (hwhole : ∀ u, Integrable (fun d => (ev u (P d)).re) ∧
      (∫ d, (ev u (P d)).re) ≤ C * ‖u‖ ^ 2) :
    Integrable (historyKernel L P ψ) (((volume : Measure ℝ).prod μ).prod volume) := by
  refine (integrable_prod_iff (historyKernel_measurable L P ψ hψ hPcont).aestronglyMeasurable).mpr
    ⟨.of_forall fun z => (historyChannel_integrals L P hPcont hP hC hwhole (ψ z)).2.1, ?_⟩
  apply (hψsq.const_mul C).mono'
    (historyKernel_measurable L P ψ hψ hPcont).norm.integral_prod_right'.aestronglyMeasurable
  exact .of_forall fun z => by
    have h := historyChannel_integrals L P hPcont hP hC hwhole (ψ z)
    simp only [historyKernel, Real.norm_of_nonneg (h.1 _)]
    simpa only [Real.norm_of_nonneg (integral_nonneg fun d => h.1 d)] using h.2.2.1

private def historyMiddleSwap : ((ℝ × ℝ) × E) ≃ᵐ ((ℝ × E) × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem historyMiddleSwap_preserving :
    MeasurePreserving (historyMiddleSwap (E := E))
      (((volume : Measure ℝ).prod volume).prod μ)
      (((volume : Measure ℝ).prod μ).prod volume) :=
  ((measurePreserving_prodAssoc volume μ volume).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc volume volume μ))

omit [MeasurableSpace E] in
private theorem historyKernel_bound {M₀ : ℝ} (hM : ∀ d, ‖P d‖ ≤ M₀) (p : ℝ × E) (d : ℝ) :
    ‖historyKernel L P ψ (p, d)‖ ≤ M₀ * ‖ψ p‖ ^ 2 :=
  history_ev_bound ((QG.Witness.pullNorm L.toOperation (P d)).trans (hM d)) (ψ p)

private theorem historyKernel_fibre_event (a : ℝ)
    (hK : Integrable (fun z : E × ℝ => historyKernel L P ψ ((a, z.1), z.2))
      (μ.prod volume)) (U : Set ℝ) (_hU : MeasurableSet U) (Q : Op K)
    (he : ∀ w : H.E, (ev w (L.pull Q)).re = ∫ d in U, (ev w (L.pull (P d))).re) :
    (∫ d in U, ∫ y, historyKernel L P ψ ((a, y), d) ∂μ) =
      ∫ y, (ev (ψ (a, y)) (L.pull Q)).re ∂μ := by
  have hi : Integrable (fun z : E × ℝ => historyKernel L P ψ ((a, z.1), z.2))
      (μ.prod (volume.restrict U)) :=
    hK.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun y => (he (ψ (a, y))).symm)

end Raw

section Sorted

open QG.ScalarModel.BH (Barrier Radius Letters)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : QG.ScalarModel.BH.Body.Calibration b} {Y : QG.ScalarModel.BH.Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L₀ : Chart D} {N : Link D L₀}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ} {h : R ≥ A.first}
  (Z : Sorted N A i h) (s : Live B) (v : Letters.E)

private abbrev HistoryFibre := Space3 × Mat3 × QG.Canonical.PartnerFrame.Signs

private def historyFibreMeasure (ν : Measure Mat3) : Measure HistoryFibre :=
  volume.prod (ν.prod Measure.count)

private theorem historyAgeAssoc (ν : Measure Mat3) [SFinite ν] :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc : (Four × Mat3 × QG.Canonical.PartnerFrame.Signs) ≃ᵐ
        ℝ × HistoryFibre)
      (terminalMeasure ν) ((volume : Measure ℝ).prod (historyFibreMeasure ν)) :=
  measurePreserving_prodAssoc volume volume (ν.prod Measure.count)

private def historyViewRep : ℝ × HistoryFibre → (T.atKey s).join.total.E :=
  (Lp.aestronglyMeasurable (Z.view s (Z.state v))).mk (Z.view s (Z.state v)) ∘
    MeasurableEquiv.prodAssoc.symm

private theorem historyViewRep_measurable : StronglyMeasurable (historyViewRep Z s v) :=
  (Lp.aestronglyMeasurable (Z.view s (Z.state v))).stronglyMeasurable_mk.comp_measurable
    MeasurableEquiv.prodAssoc.symm.measurable

private theorem historyViewRep_ae :
    historyViewRep Z s v =ᵐ[(volume : Measure ℝ).prod (historyFibreMeasure (T.atKey s).frame.μ)]
      (fun z => Z.view s (Z.state v) ((z.1, z.2.1), z.2.2)) := by
  let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
  exact ((historyAgeAssoc (T.atKey s).frame.μ).symm
    MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae
      (Lp.aestronglyMeasurable (Z.view s (Z.state v))).ae_eq_mk.symm

private theorem historyViewRep_sq :
    Integrable (fun z => ‖historyViewRep Z s v z‖ ^ 2)
      ((volume : Measure ℝ).prod (historyFibreMeasure (T.atKey s).frame.μ)) := by
  let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
  have hV := (Lp.memLp (Z.view s (Z.state v))).integrable_norm_pow (p := 2) (by decide)
  have hI := ((historyAgeAssoc (T.atKey s).frame.μ).symm
    MeasurableEquiv.prodAssoc).integrable_comp_of_integrable hV
  exact hI.congr ((historyViewRep_ae Z s v).mono fun _ hz =>
    (congrArg (fun z : (T.atKey s).join.total.E => ‖z‖ ^ 2) hz).symm)

/-- The undated energy density at age and Fourier distance for the actual
sorted view. The Hilbert-valued view is represented by a strongly measurable function. -/
def historyRawDensity (P : ℝ → Op x.H) (a d : ℝ) : ℝ :=
  ∫ y, historyKernel (T.atKey s).join.joint.left P (historyViewRep Z s v) ((a, y), d)
    ∂historyFibreMeasure (T.atKey s).frame.μ

/-- A uniform-in-distance age envelope, controlled by the squared sorted-view norm
on the offset, Haar frame and sign fibre. -/
def historyRawEnvelope (M₀ : ℝ) (a : ℝ) : ℝ :=
  M₀ * ∫ y, ‖historyViewRep Z s v (a, y)‖ ^ 2 ∂historyFibreMeasure (T.atKey s).frame.μ

/-- The exact sorted old-leg density has the regularity required for optical
retiming, with no continuity assumption on the sorted view itself. -/
theorem historyRawDensity_regular (P : ℝ → Op x.H) (hPcont : Continuous P)
    (hP : ∀ d, 0 ≤ P d) {M₀ C : ℝ} (hM : ∀ d, ‖P d‖ ≤ M₀)
    (hC : 0 ≤ C) (hwhole : ∀ u, Integrable (fun d => (ev u (P d)).re) ∧
      (∫ d, (ev u (P d)).re) ≤ C * ‖u‖ ^ 2) :
    (∀ a d, 0 ≤ historyRawDensity Z s v P a d) ∧
    Measurable (Function.uncurry (historyRawDensity Z s v P)) ∧
    Integrable (Function.uncurry (historyRawDensity Z s v P)) ∧
    (∀ᵐ a ∂volume, Continuous (historyRawDensity Z s v P a)) ∧
    Integrable (historyRawEnvelope Z s v M₀) ∧
    ∀ᵐ a ∂volume, ∀ d, ‖historyRawDensity Z s v P a d‖ ≤ historyRawEnvelope Z s v M₀ a := by
  let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
  let μ := historyFibreMeasure (T.atKey s).frame.μ
  let ψ := historyViewRep Z s v
  let L := (T.atKey s).join.joint.left
  have : SFinite μ := by unfold μ historyFibreMeasure; infer_instance
  have hψ := historyViewRep_measurable Z s v
  have hψsq := historyViewRep_sq Z s v
  have hm := (historyKernel_measurable L P ψ hψ hPcont).comp_measurable
    (historyMiddleSwap (E := HistoryFibre)).measurable
  have hi := (historyMiddleSwap_preserving (μ := μ)).integrable_comp_of_integrable
    (historyKernel_integrable L P ψ hψ hψsq hPcont hP hC hwhole)
  have hage : ∀ᵐ a ∂volume, Integrable (fun y => ‖ψ (a, y)‖ ^ 2) μ := hψsq.prod_right_ae
  refine ⟨?_, hm.integral_prod_right'.measurable, hi.integral_prod_left, ?_, ?_, ?_⟩
  · intro a d
    exact integral_nonneg fun y => (historyChannel_integrals L P hPcont hP hC hwhole (ψ (a, y))).1 d
  · filter_upwards [hage] with a ha
    apply continuous_of_dominated (bound := fun y => M₀ * ‖ψ (a, y)‖ ^ 2)
    · intro d
      exact ((history_ev_continuous L hPcont).comp_stronglyMeasurable
        ((hψ.comp_measurable measurable_prodMk_left).prodMk stronglyMeasurable_const)).aestronglyMeasurable
    · intro d
      exact .of_forall fun y => historyKernel_bound L P ψ hM (a, y) d
    · exact ha.const_mul _
    · exact .of_forall fun y => (history_ev_continuous L hPcont).comp
        (continuous_const (y := ψ (a, y)) |>.prodMk continuous_id)
  · exact hψsq.integral_prod_left.const_mul _
  · filter_upwards [hage] with a ha
    intro d
    apply (norm_integral_le_integral_norm _).trans
    rw [historyRawEnvelope, ← integral_const_mul]
    have hmeas : AEStronglyMeasurable (fun y => historyKernel L P ψ ((a, y), d)) μ :=
      ((history_ev_continuous L hPcont).comp_stronglyMeasurable
        ((hψ.comp_measurable measurable_prodMk_left).prodMk stronglyMeasurable_const)).aestronglyMeasurable
    have hb : ∀ᵐ y ∂μ, ‖historyKernel L P ψ ((a, y), d)‖ ≤ M₀ * ‖ψ (a, y)‖ ^ 2 :=
      .of_forall fun y => historyKernel_bound L P ψ hM (a, y) d
    exact integral_mono_ae ((ha.const_mul M₀).mono' hmeas hb).norm (ha.const_mul M₀) hb

/-- One full-measure set of ages works for every measurable distance event and
every operator with the matching original vector expectations. Thus the event
and its operator can depend on the age. -/
theorem historyRawDensity_event (P : ℝ → Op x.H) (hPcont : Continuous P)
    (hP : ∀ d, 0 ≤ P d) {C : ℝ} (hC : 0 ≤ C)
    (hwhole : ∀ u, Integrable (fun d => (ev u (P d)).re) ∧
      (∫ d, (ev u (P d)).re) ≤ C * ‖u‖ ^ 2) :
    ∀ᵐ a ∂volume, ∀ U : Set ℝ, MeasurableSet U → ∀ Q : Op x.H,
      (∀ u, (ev u Q).re = ∫ d in U, (ev u (P d)).re) →
      (∫ d in U, historyRawDensity Z s v P a d) =
        ∫ X, ∫ g, ∫ h, (ev (Z.view s (Z.state v) ((a, X), g, h))
          ((T.atKey s).join.joint.left.pull Q)).re
          ∂Measure.count ∂(T.atKey s).frame.μ ∂volume := by
  let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
  let μ := historyFibreMeasure (T.atKey s).frame.μ
  let ψ := historyViewRep Z s v
  let L := (T.atKey s).join.joint.left
  have : SFinite μ := by unfold μ historyFibreMeasure; infer_instance
  have hψ := historyViewRep_measurable Z s v
  have hψsq := historyViewRep_sq Z s v
  have hwholeK := historyKernel_integrable L P ψ hψ hψsq hPcont hP hC hwhole
  have hKA := (measurePreserving_prodAssoc volume μ volume).symm
    MeasurableEquiv.prodAssoc |>.integrable_comp_of_integrable hwholeK
  filter_upwards [hKA.prod_right_ae, hψsq.prod_right_ae,
    Measure.ae_ae_of_ae_prod (historyViewRep_ae Z s v)] with a ha hsq hrep
  intro U hU Q hQ
  have he (z : (T.atKey s).join.total.E) := (historyChannel_integrals
    L P hPcont hP hC hwhole z).2.2.2 U hU Q hQ
  have hfun : AEStronglyMeasurable (fun y => (ev (ψ (a, y)) (L.pull Q)).re) μ :=
    ((history_ev_continuous L (continuous_const (y := Q))).comp_stronglyMeasurable
      ((hψ.comp_measurable measurable_prodMk_left).prodMk
        (stronglyMeasurable_const (b := (0 : ℝ))))).aestronglyMeasurable
  have hi : Integrable (fun y => (ev (ψ (a, y)) (L.pull Q)).re) μ :=
    (hsq.const_mul ‖Q‖).mono' hfun (.of_forall fun y =>
      history_ev_bound (QG.Witness.pullNorm L.toOperation Q) (ψ (a, y)))
  let G (y : HistoryFibre) := (ev (Z.view s (Z.state v) ((a, y.1), y.2))
    (L.pull Q)).re
  have heq : (fun y => (ev (ψ (a, y)) (L.pull Q)).re) =ᵐ[μ] G := by
    filter_upwards [hrep] with y hy
    exact congrArg (fun v : (T.atKey s).join.total.E => (ev v (L.pull Q)).re) hy
  have hG : Integrable G μ := hi.congr heq
  calc
    _ = ∫ y, (ev (ψ (a, y)) (L.pull Q)).re ∂μ :=
      historyKernel_fibre_event L P ψ a ha U hU Q he
    _ = ∫ y, G y ∂μ := integral_congr_ae heq
    _ = _ := by
      rw [show μ = (volume : Measure Space3).prod ((T.atKey s).frame.μ.prod Measure.count) from rfl,
        integral_prod _ hG]
      apply integral_congr_ae
      filter_upwards [hG.prod_right_ae] with X hX
      exact integral_prod _ hX

end Sorted

end QG.Scalar.Evaporation
