import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnFubini
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! The physical return on countable mass and fraction rows for arbitrary
raw label measures. Fubini is used on finite restrictions of that measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Barriers

open private returnSection_swap ae_returnSection_of_age_space
  incidentTransferCut_coefficients transferCut_stabilizes from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnFubini

private def level (n : ℕ) : ℝ≥0∞ := (↑(n + 1) : ℝ≥0∞)⁻¹

private theorem level_ne_zero (n : ℕ) : level n ≠ 0 := by
  simp [level]

private theorem exists_level_le {b : ℝ≥0∞} (hb : b ≠ 0) : ∃ n, level n ≤ b := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (r := b⁻¹) (by simp [hb])
  refine ⟨n, ENNReal.inv_le_iff_inv_le.mpr (hn.le.trans ?_)⟩
  simp

/-- A finite product-measure set can be tested by restricting the outside
measure to the finite-measure positive level sets of its section masses. -/
private theorem prod_null_of_finite_label_restrictions {A Y : Type*}
    [MeasurableSpace A] [MeasurableSpace Y] (μ : Measure A) (ν : Measure Y) [SFinite ν]
    {E : Set (A × Y)} (hE : MeasurableSet E) (hFin : μ.prod ν E < ∞)
    (h : ∀ s, MeasurableSet s → μ s < ∞ → (μ.restrict s).prod ν E = 0) :
    μ.prod ν E = 0 := by
  let mass (q : A) := ν (Prod.mk q ⁻¹' E)
  have hMass : Measurable mass := measurable_measure_prodMk_left hE
  have hIntegral : (∫⁻ q, mass q ∂μ) < ∞ := by
    rw [Measure.prod_apply hE] at hFin
    exact hFin
  have hNull (n : ℕ) : μ {q | level n ≤ mass q} = 0 := by
    let s := {q | level n ≤ mass q}
    have hs : MeasurableSet s := measurableSet_le measurable_const hMass
    have hBound : level n * μ s ≤ ∫⁻ q, mass q ∂μ :=
      mul_meas_ge_le_lintegral hMass (level n)
    have hFinite : μ s < ∞ := by
      by_contra! hTop
      have : μ s = ∞ := top_le_iff.mp hTop
      have hMul : level n * (∞ : ℝ≥0∞) = ∞ := ENNReal.mul_top (level_ne_zero n)
      rw [this, hMul] at hBound
      exact hIntegral.not_ge hBound
    have hZero : (∫⁻ q, mass q ∂μ.restrict s) = 0 := by
      rw [← Measure.prod_apply hE]
      exact h s hs hFinite
    have hRestricted : level n * (μ.restrict s) s ≤ 0 :=
      (mul_meas_ge_le_lintegral hMass (level n)).trans_eq hZero
    rw [Measure.restrict_apply_self, nonpos_iff_eq_zero, mul_eq_zero] at hRestricted
    exact hRestricted.resolve_left (level_ne_zero n)
  apply Measure.measure_prod_null_of_ae_null hE
  have hLevels : ∀ᵐ q ∂μ, ∀ n, ¬level n ≤ mass q := ae_all_iff.mpr fun n => ae_iff.mpr (by simpa using hNull n)
  filter_upwards [hLevels] with q hq
  by_contra hNonzero
  obtain ⟨n, hn⟩ := exists_level_le hNonzero
  exact hq n hn

private theorem ae_zero_of_finite_label_restrictions {A Y E : Type*}
    [MeasurableSpace A] [MeasurableSpace Y] [NormedAddCommGroup E]
    (μ : Measure A) (ν : Measure Y) [SFinite ν]
    {g : A × Y → E} (hg : MemLp g 2 (μ.prod ν))
    (h : ∀ s, MeasurableSet s → μ s < ∞ → g =ᵐ[(μ.restrict s).prod ν] 0) :
    g =ᵐ[μ.prod ν] 0 := by
  let g' := hg.aestronglyMeasurable.mk g
  have hRep : g =ᵐ[μ.prod ν] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' := MemLp.ae_eq hRep hg
  have hNorm : Measurable (fun p => ‖g' p‖ₑ) :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.enorm
  have hNull (n : ℕ) : μ.prod ν {p | level n ≤ ‖g' p‖ₑ} = 0 := by
    apply prod_null_of_finite_label_restrictions μ ν (measurableSet_le measurable_const hNorm)
      (hg'.meas_ge_lt_top'_enorm (by norm_num) (by simp) (level_ne_zero n) (by simp))
    intro s hs hFin
    have hSub := Measure.prod_mono (Measure.restrict_le_self (μ := μ) (s := s)) (le_refl ν)
    have hEq := (hRep.filter_mono (ae_mono hSub)).symm.trans (h s hs hFin)
    have hAvoid : ∀ᵐ p ∂(μ.restrict s).prod ν, ¬level n ≤ ‖g' p‖ₑ := by
      filter_upwards [hEq] with p hp
      rw [show g' p = 0 from hp, enorm_zero, nonpos_iff_eq_zero]
      exact level_ne_zero n
    simpa only [not_not] using ae_iff.mp hAvoid
  have hLevels : ∀ᵐ p ∂μ.prod ν, ∀ n, ¬level n ≤ ‖g' p‖ₑ :=
    ae_all_iff.mpr fun n => ae_iff.mpr (by simpa using hNull n)
  filter_upwards [hRep, hLevels] with p hp hLevelsP
  change g p = 0
  rw [hp]
  by_contra hNonzero
  have hNormNonzero : ‖g' p‖ₑ ≠ 0 := fun he => hNonzero (enorm_eq_zero.mp he)
  obtain ⟨n, hn⟩ := exists_level_le hNormNonzero
  exact hLevelsP n hn

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- The transfer bound supplies square integrability of the original
input. Compact Fourier agreement and the Fourier isometry bound the input
cutoffs in L², and the cutoffs stabilize pointwise. -/
theorem incidentInput_memLp_of_transfers {R t : ℝ}
    (hR : 0 < R) (v : x.H.E) (m : ℕ) (hTransfer : a.released.transfers R hR t v m) :
    MemLp (incidentTransferInput a R t v) 2 (sectionMeasure a R) := by
  let ν := sectionMeasure a R
  let W := a.released.releasedField R hR t true
  let input := incidentTransferInput a R t v
  let g (p : ReleaseIndex) := W.fibre p (input p)
  have hCut (N : ℕ) := incidentTransferCut_coefficients (a := a) (t := t) hR v N
  let gN (N : ℕ) := (transferCut N).indicator g
  let Fourier := a.released.fourier R true
  have hInput := incidentInput_aestronglyMeasurable_of_transfers hR v m hTransfer
  obtain ⟨target, hTarget, hCompact, hTransferLimit, _⟩ := hTransfer
  have hgN (N : ℕ) : MemLp (gN N) 2 ν := by
    change MemLp ((transferCut N).indicator g) 2 ν
    rw [show (transferCut N).indicator g = _ from hCut N]
    exact (hCompact N).2
  have hStabilize : ∀ᵐ p ∂ν, Tendsto (fun N => gN N p) atTop (𝓝 (g p)) := by
    exact ae_of_all _ fun p => transferCut_stabilizes g p
  have hRep (N : ℕ) :
      Fourier ((hgN N).toLp (gN N)) =ᵐ[(a.released.placement R).labelMeasure.prod volume]
        releaseFourier a.released.bump (a.released.placement R).shear (gN N) := by
    apply a.released.fourierCompact
    intro q u X hOutside
    apply indicator_of_notMem
    exact fun hInside => hOutside.elim (not_lt_of_ge hInside.1) (not_lt_of_ge hInside.2)
  have hConverge :
      Tendsto (fun N => Fourier ((hgN N).toLp (gN N))) atTop (𝓝 (hTarget.toLp target)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ target hTarget).2
    refine hTransferLimit.congr (fun N => ?_)
    apply eLpNorm_congr_ae
    dsimp only
    rw [← hCut N]
    exact (hRep N).symm.sub EventuallyEq.rfl
  have hNorm (N : ℕ) :
      ENNReal.ofReal ‖Fourier ((hgN N).toLp (gN N))‖ = eLpNorm (gN N) 2 ν := by
    rw [Fourier.norm_map, ofReal_norm, Lp.enorm_toLp]
  have hBound : ∀ᶠ N in atTop, eLpNorm (gN N) 2 ν ≤ ENNReal.ofReal (‖hTarget.toLp target‖ + 1) := by
    filter_upwards [hConverge.norm.eventually_lt_const (lt_add_one _)] with N hN
    rw [← hNorm]
    exact ENNReal.ofReal_le_ofReal hN.le
  have hg : MemLp g 2 ν := by
    have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hgN N).aestronglyMeasurable) hStabilize
    exact (Lp.eLpNorm_le_of_ae_tendsto hBound (fun N => (hgN N).aestronglyMeasurable)
      hm hStabilize).trans_lt ENNReal.ofReal_lt_top
  apply hg.congr_norm hInput
  exact ae_of_all _ fun p => (W.fibre p).norm_map (input p)

/-- On the original release section, L² input and countable admitted
mass and fraction rows suffice for the moving vacuum-corner agreement. -/
theorem incidentReturnAgreement_of_countable_rows_memLp {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E) {ι : Type*} [Countable ι] (rows : ι → ℝ × ℝ)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hRows : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      (BH.total (labelAt t p), (labelAt t p).2.2.1) ∈ range rows)
    (hInput : MemLp (incidentTransferInput a R t v) 2 (sectionMeasure a R)) :
    incidentReturnAgreement C v := by
  let μ := (a.released.placement R).labelMeasure
  let admitted := incidentReturnAdmission B t
  let returned := C.pre (T.decode R t v)
  let input := incidentTransferInput a R t v
  let V := classified a true true
  let diff := admitted.indicator (input - (fun p => V (returned p)))
  have hDiff : MemLp diff 2 (sectionMeasure a R) :=
    (hInput.sub (V.comp_memLp' (Lp.memLp returned))).indicator
      (measurableSet_incidentReturnAdmission t).nullMeasurableSet
  have hEq : diff =ᵐ[sectionMeasure a R] 0 := by
    apply ae_zero_of_finite_label_restrictions μ (volume : Measure (ℝ × Space3)) hDiff
    intro s _ hs
    let μs := μ.restrict s
    let : IsFiniteMeasure μs := isFiniteMeasure_restrict.mpr hs.ne
    let : SFinite (μs.prod (volume : Measure Space3)) := Measure.prod.instSFinite
    have hSub : μs.prod (volume : Measure (ℝ × Space3)) ≤ sectionMeasure a R :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    have hP : NullMeasurableSet {p | diff p = 0} (μs.prod (volume : Measure (ℝ × Space3))) :=
      (hDiff.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const).mono hSub
    apply ae_returnSection_of_age_space μs (volume : Measure ℝ) (volume : Measure Space3) hP
    have hSwap := (returnSection_swap (volume : Measure ℝ) μs
      (volume : Measure Space3)).quasiMeasurePreserving
    have hSupport := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
      (ν := μs.prod (volume : Measure Space3)) (hSwap.ae (hRows.filter_mono (ae_mono hSub)))
    have hFull := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
      (ν := μs.prod (volume : Measure Space3)) (hSwap.ae
        ((incidentReturn_originalSection C v hMeasure).filter_mono (ae_mono hSub)))
    filter_upwards [hSupport, hFull] with u hRowsU hFullU
    let entered (j : ℕ) (k : ι) :=
      Canonical.BH.analysed B.clock B.Y.Z j (rows k).1 (rows k).2 (a.released.line R t v j) u
    have hFixed : ∀ᵐ p : Front.Fine × Space3 ∂μs.prod volume,
        ∀ j k, p.1.1.2.2.2.2.2.1 = true →
          a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
              (a.released.spatial.full j (rows k).1 (rows k).2 (entered j k) p) =
            a.released.spatial.split.pair
              (a.released.spatial.read j (rows k).1 (rows k).2 (a.read.vac (entered j k)) p) x.o :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
        (a.released.vacuumCorner R j (rows k).1 (rows k).2 (entered j k)).filter_mono
          (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))
    filter_upwards [hRowsU, hFullU, hFixed] with p hp hf hCorner
    let q : ReleaseIndex := (p.1, u, p.2)
    by_cases hGate : q ∈ admitted
    · change diff q = 0
      dsimp only [diff]
      rw [indicator_of_mem hGate, Pi.sub_apply, sub_eq_zero]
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
      rw [show returned q = _ from hf hGate]
      dsimp only [input, incidentTransferInput, V, classified]
      rw [ite_eq_left ⟨hGate.1.1, hDelay, hGate.1.2.2, hGate.2⟩,
        a.released.residualCoordinates R]
      exact hRow.symm
    · exact indicator_of_notMem hGate _
  apply (incidentReturnAgreement_iff C v).2
  filter_upwards [hEq] with p hp hAdmit
  change p ∈ admitted at hAdmit
  change diff p = 0 at hp
  simpa only [diff, indicator_of_mem hAdmit, Pi.sub_apply, sub_eq_zero] using hp

/-- The original compact transfers give countable-row recovery on the
physical product measure for `R ≥ 5`. -/
theorem returnChart_recovers_of_countable_rows_localized {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 5 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (m : ℕ) {ι : Type*} [Countable ι] (rows : ι → ℝ × ℝ)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hRows : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      (BH.total (labelAt t p), (labelAt t p).2.2.1) ∈ range rows)
    (hTransfer : a.released.transfers R hR t v (4*(m+2))) : C.recovers hR v m := by
  apply returnChart_recovers_of_incidentReturnAgreement C hR hLarge v hv m _ hTransfer
  exact incidentReturnAgreement_of_countable_rows_memLp C v rows hMeasure hRows
    (incidentInput_memLp_of_transfers hR v _ hTransfer)

/-- The clipped raw partition supplies the countable rows used in recovery. -/
theorem returnChart_recovers_of_raw_partition {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 5 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (m : ℕ)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hRaw : ∀ᵐ q : Front.Fine ∂(a.released.placement R).labelMeasure,
      (BH.total q.1, q.1.2.2.1) ∈ range (incidentPartitionRow B.clock.s))
    (hTransfer : a.released.transfers R hR t v (4*(m+2))) : C.recovers hR v m :=
  returnChart_recovers_of_countable_rows_localized C hR hLarge v hv m (incidentPartitionRow B.clock.s)
    hMeasure (incidentReturn_rows_of_raw_partition hRaw) hTransfer

end QG.Scalar.Barriers
