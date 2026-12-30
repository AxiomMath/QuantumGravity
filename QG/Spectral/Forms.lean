import QG.Spectral.Core

/-! The spectral form, operator lower bounds and form cores on domains. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {A B : Spectrum H} {U : Unitary H H} {v w x y : H.E} {b : ℂ}

/-- Every vector of the operator domain has a finite first moment. -/
theorem firstMoment (h : Graph A.operator v w) :
    Integrable (fun e => e) (A.law v) := by
  let := A.finite v
  have hi := ((multMem A freqMeas v).mp h.choose).integrable (by norm_num)
  exact hi.re

theorem operatorPair (h : Graph A.operator v w) :
    (⟪v,w⟫_ℂ).re = ∫ e, e ∂A.law v := by
  rw [graphDiag A freqMeas h]
  unfold freq
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem operatorNonnegative (h : ∀ v w, Graph A.operator v w → 0 ≤ (⟪v,w⟫_ℂ).re) :
    A.nonnegative := by
  let s := Set.Iio (0 : ℝ)
  have hs : MeasurableSet s := measurableSet_Iio
  have hd := (A.real id measurable_id).dense_domain
  apply ContinuousLinearMap.ext_on (s := (A.operator.domain : Set H.E))
  · rw [Submodule.span_eq]
    exact hd
  intro v hv
  let z := A.P s v
  have hz : Graph A.operator z (A.P s (A.operator ⟨v,hv⟩)) :=
    projectionGraph hs freqMeas ⟨hv, rfl⟩
  have hn : ∀ᵐ e ∂A.law z, e < 0 := by
    unfold z
    rw [projLaw A hs]
    exact ae_restrict_mem hs
  have he := h _ _ hz
  rw [operatorPair hz] at he
  have hh : 0 ≤ᵐ[A.law z] (fun e => -e) := hn.mono fun _ hx => neg_nonneg.mpr hx.le
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hh (firstMoment hz).neg).mp
    (le_antisymm (by rw [integral_neg]; exact neg_nonpos.mpr he) (integral_nonneg_of_ae hh))
  have hmass : A.law z Set.univ = 0 := by
    have hf : ∀ᵐ _ ∂A.law z, False := by
      filter_upwards [hn, h0] with e he he'
      exact (neg_pos.mpr he).ne he'.symm
    simpa [ae_iff] using hf
  have hp := (lawZero A MeasurableSet.univ z).mp hmass
  rwa [A.unit, one_apply_eq_self] at hp

theorem nonnegative_iff (A : Spectrum H) :
    A.nonnegative ↔ ∀ v w, Graph A.operator v w → 0 ≤ (⟪v,w⟫_ℂ).re := by
  refine ⟨fun ha v w h => ?_, operatorNonnegative⟩
  rw [operatorPair h]
  exact integral_nonneg_of_ae (positiveAE ha v)

theorem subtractNonnegative (A : Spectrum H) (c : ℝ) :
    (addSpectrum A (-c)).nonnegative ↔
      ∀ v w, Graph A.operator v w → c * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re := by
  rw [nonnegative_iff]
  have he (v w : H.E) : (⟪v,w + (-c) • v⟫_ℂ).re = (⟪v,w⟫_ℂ).re - c * ‖v‖ ^ 2 := by
    rw [inner_add_right, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  constructor
  · intro h v w hw
    have hk := h _ _ ((addSpectrumGraph A (-c) v _).mpr hw)
    rwa [he, sub_nonneg] at hk
  · intro h v w hw
    let y := w - (-c) • v
    have hy : y + (-c) • v = w := sub_add_cancel _ _
    have h' := h v y ((addSpectrumGraph A (-c) v y).mp (by rwa [hy]))
    rw [← hy, he, sub_nonneg]
    exact h'

theorem operatorToRoot (ha : A.nonnegative) : A.operator.domain ≤ A.root.domain := by
  intro v hv
  exact (rootDom ha _).mpr (firstMoment (A := A) (v := v) (w := A.operator ⟨v, hv⟩) ⟨hv, rfl⟩)

theorem rootSquare (ha : A.nonnegative) (v w : H.E) :
    Graph A.operator v w ↔ ∃ u, Graph A.root v u ∧ Graph A.root u w := by
  have he : Graph (A.mult (rad * rad)) v w ↔ Graph A.operator v w := by
    apply graphCongr A (radMeas.mul radMeas) freqMeas
    filter_upwards [positiveAE ha v] with e he
    rw [Pi.mul_apply, rad, ← Complex.ofReal_mul, Real.mul_self_sqrt he]
    rfl
  constructor
  · intro h
    obtain ⟨u, hu⟩ := graphExists.mp (operatorToRoot ha h.choose)
    exact ⟨u, hu, (graphProduct radMeas radMeas hu).mpr (he.mpr h)⟩
  · rintro ⟨u, hu, hw⟩
    exact he.mp ((graphProduct radMeas radMeas hu).mp hw)

/-- A form pairing can be read by one extra operator letter on the right. -/
theorem formOperatorPair (ha : A.nonnegative) (hv : v ∈ A.root.domain)
    (hw : Graph A.operator w y) : A.form v w b ↔ ⟪v,y⟫_ℂ = b := by
  obtain ⟨u, hu, hy⟩ := (rootSquare ha _ _).mp hw
  have hx : Graph A.root v (A.root ⟨v, hv⟩) := ⟨hv, rfl⟩
  have he := symmetricPair (realSymmetric A (f := Real.sqrt) (by fun_prop)) hx hy
  constructor
  · rintro ⟨a, a', ha', hb', rfl⟩
    rw [graphUnique ha' hx, graphUnique hb' hu, he]
  · intro h
    exact ⟨_, _, hx, hu, he.trans h⟩

theorem formPolarization (ha : A.nonnegative) (v w : A.root.domain) :
    ⟪A.root v, A.root w⟫_ℂ = polarized A.law freq v w := by
  have he (u : A.root.domain) : ⟪A.root u, A.root u⟫_ℂ = ∫ e, freq e ∂A.law u := by
    have hg : Graph A.root u (A.root u) := ⟨u.property, rfl⟩
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, rootMoment ha hg]
    exact integral_complex_ofReal.symm
  rw [polarPair (A.root v) (A.root w) (A.root v) (A.root w)]
  simp only [← LinearPMap.map_smul, ← LinearPMap.map_add, ← LinearPMap.map_sub, he]
  rfl

theorem formIff (ha : A.nonnegative) :
    A.form v w b ↔ v ∈ A.root.domain ∧ w ∈ A.root.domain ∧ polarized A.law freq v w = b := by
  constructor
  · rintro ⟨u, u', hu, hu', rfl⟩
    refine ⟨hu.choose, hu'.choose, ?_⟩
    have he := formPolarization ha ⟨v,hu.choose⟩ ⟨w,hu'.choose⟩
    rw [hu.choose_spec, hu'.choose_spec] at he
    exact he.symm
  · rintro ⟨hv, hw, hb⟩
    exact ⟨_, _, ⟨hv, rfl⟩, ⟨hw, rfl⟩, (formPolarization ha ⟨v,hv⟩ ⟨w,hw⟩).trans hb⟩

theorem transportForm (ht : Transported A B U) (v w : H.E) (b : ℂ) :
    A.form v w b ↔ B.form (U v) (U w) b := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨_, _, (transportGraph ht radMeas _ _).mp hx,
      (transportGraph ht radMeas _ _).mp hy, U.inner_map_map _ _⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hx' := (transportGraph (transportSymm ht) radMeas _ _).mp hx
    have hy' := (transportGraph (transportSymm ht) radMeas _ _).mp hy
    rw [U.symm_apply_apply] at hx' hy'
    exact ⟨_, _, hx', hy', U.symm.inner_map_map _ _⟩

theorem halfPower (ha : A.nonnegative) : A.power (1 / 2) = A.mult liftForm := by
  apply graphExt
  intro v w
  apply graphCongr A (powerMeas _) liftMeas
  filter_upwards [positiveAE ha v] with e he
  rw [powerSymbol, liftForm, scaleForm, max_eq_right he, Real.sqrt_eq_rpow]

theorem halfPowerDomain (ha : A.nonnegative) : (A.power (1 / 2)).domain = A.root.domain := by
  ext v
  rw [halfPower ha, rootIffLift ha]

theorem halfPowerNorm (ha : A.nonnegative) (h : Graph A.root v w)
    (k : Graph (A.power (1 / 2)) v y) : ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [halfPower ha] at k
  rw [← graphUnique (formEmbeddingGraph ha ⟨v,h.choose⟩) k, formNorm, h.choose_spec]

theorem formCoreOfPower {p : ℝ} (ha : A.nonnegative) (hp : 1 / 2 ≤ p) {D : Set H.E}
    (hc : IsGraphCore (A.power p) D) : IsGraphCore A.root D := by
  have hh := lowerPowerCore ha hp hc
  rw [halfPower ha] at hh
  apply lowerCore liftMeas radMeas hh zero_le_one
  intro v
  filter_upwards [positiveAE ha v] with e he
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), radSq he, liftSq he]
  exact le_add_of_nonneg_left zero_le_one

theorem rootCoreOfOperator {D : Set H.E} (ha : A.nonnegative)
    (hc : IsGraphCore A.operator D) : IsGraphCore A.root D := by
  apply formCoreOfPower ha (p := 1) (by norm_num)
  intro v w
  constructor
  · intro hg
    obtain ⟨x, y, hxy, hx, hy⟩ := hc.approximate
      ((powerOne A v (w - v)).mp (by rwa [sub_add_cancel]))
    have hl := hx.prodMk_nhds (hy.add hx)
    rw [sub_add_cancel] at hl
    exact mem_closure_of_tendsto hl (Eventually.of_forall fun n =>
      ⟨(hxy n).1, (powerOne A _ _).mpr (hxy n).2⟩)
  · exact fun h => graphMem.mpr (closure_minimal (t := ((A.power 1).graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) (powerClosed A 1) h)

end QG.Spectral
