import QG.Scalar.BlackHoles.Evaporation.Observations.DatedPrice
import QG.Scalar.BlackHoles.Evaporation.Observations.CouplingFailure
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

/-! A joint law coupling each terminal count with the occupied energy on
the independent measurement trial at the same date. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexOrder

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH

variable {ι : Type*} [Fintype ι]

/-- Measured counts carry their conditional level laws. The missing
mass of the count record contributes a zero reading on both axes. -/
def countLevelLaw (weight level : ι → ℝ) (conditional : ι → Measure ℝ) : Measure Plane :=
  ENNReal.ofReal (1 - ∑ j, weight j) • Measure.dirac (0, 0) +
    ∑ j, ENNReal.ofReal (weight j) • (conditional j).map (fun a => (a, level j))

theorem countLevelLaw_first (weight level : ι → ℝ) (conditional : ι → Measure ℝ) :
    (countLevelLaw weight level conditional).map Prod.fst =
      ENNReal.ofReal (1 - ∑ j, weight j) • Measure.dirac 0 +
        ∑ j, ENNReal.ofReal (weight j) • conditional j := by
  have hm j : Measurable (fun a : ℝ => (a, level j)) := measurable_id.prodMk measurable_const
  rw [countLevelLaw, Measure.map_add _ _ measurable_fst,
    Measure.map_finset_sum' measurable_fst.aemeasurable]
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' (measurable_fst : Measurable (Prod.fst : Plane → ℝ)) (0, 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst (hm j)]
  simp only [Function.comp_def, Measure.map_id']

theorem countLevelLaw_probability (weight level : ι → ℝ) (conditional : ι → Measure ℝ)
    (hw : ∀ j, 0 ≤ weight j) (hweight : (∑ j, weight j) ≤ 1)
    (hprob : ∀ j, IsProbabilityMeasure (conditional j)) :
    IsProbabilityMeasure (countLevelLaw weight level conditional) := by
  constructor
  have hm j : Measurable (fun a : ℝ => (a, level j)) := measurable_id.prodMk measurable_const
  have hp (j : ι) : ((conditional j).map (fun a : ℝ => (a, level j))) Set.univ = 1 := by
    rw [Measure.map_apply (hm j) MeasurableSet.univ, Set.preimage_univ]
    exact (hprob j).measure_univ
  simp only [countLevelLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.finsetSum_apply, hp]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j),
    ← ENNReal.ofReal_add (sub_nonneg.mpr hweight) (Finset.sum_nonneg fun j _ => hw j)]
  simp

theorem countLevelLaw_second (weight level : ι → ℝ) (conditional : ι → Measure ℝ)
    (hw : ∀ j, 0 ≤ weight j) (hweight : (∑ j, weight j) ≤ 1)
    (hprob : ∀ j, IsProbabilityMeasure (conditional j)) (U : Set ℝ) (hU : MeasurableSet U) :
    ((countLevelLaw weight level conditional).map Prod.snd).real U =
      let z := if 0 ∈ U then (1 : ℝ) else 0
      z + ∑ j, weight j * ((if level j ∈ U then 1 else 0) - z) := by
  classical
  let z := if 0 ∈ U then (1 : ℝ) else 0
  let m (j : ι) := if level j ∈ U then (1 : ℝ) else 0
  have hz : 0 ≤ z := by simp [z, apply_ite]
  have hm : ∀ j, 0 ≤ m j := by intro j; simp [m, apply_ite]
  have hf j : Measurable (fun a : ℝ => (a, level j)) := measurable_id.prodMk measurable_const
  have hF j :
      ((conditional j).map (fun a : ℝ => (a, level j))) (Prod.snd ⁻¹' U) =
        ENNReal.ofReal (m j) := by
    rw [Measure.map_apply (hf j) (measurable_snd hU)]
    by_cases hj : level j ∈ U
    · have he : (fun a : ℝ => (a, level j)) ⁻¹' (Prod.snd ⁻¹' U) = Set.univ := by
        ext a
        simp [hj]
      rw [he, (hprob j).measure_univ]
      simp [m, hj]
    · have he : (fun a : ℝ => (a, level j)) ⁻¹' (Prod.snd ⁻¹' U) = ∅ := by
        ext a
        simp [hj]
      rw [he, measure_empty]
      simp [m, hj]
  have hzero : Measure.dirac ((0, 0) : Plane) (Prod.snd ⁻¹' U) = ENNReal.ofReal z := by
    rw [Measure.dirac_apply' _ (measurable_snd hU)]
    by_cases h : 0 ∈ U <;> simp [z, h]
  rw [MeasureTheory.measureReal_def, Measure.map_apply measurable_snd hU, countLevelLaw,
    Measure.add_apply, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, hzero, hF]
  have hlin : (∑ j, ENNReal.ofReal (weight j) * ENNReal.ofReal (m j)) =
      ENNReal.ofReal (∑ j, weight j * m j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hw j) (hm j))]
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hw j)).symm
  rw [hlin, ← ENNReal.ofReal_mul (sub_nonneg.mpr hweight),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hweight) hz)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hm j)),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (sub_nonneg.mpr hweight) hz)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hm j)))]
  change (1 - ∑ j, weight j) * z + ∑ j, weight j * m j =
    z + ∑ j, weight j * (m j - z)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem countLevelLaw_square (weight level : ι → ℝ) (conditional : ι → Measure ℝ) :
    (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂countLevelLaw weight level conditional) =
      ∑ j, ENNReal.ofReal (weight j) *
        ∫⁻ a, ENNReal.ofReal ((a - level j) ^ 2) ∂conditional j := by
  have hf : Measurable (fun p : Plane => ENNReal.ofReal ((p.1 - p.2) ^ 2)) :=
    ((measurable_fst.sub measurable_snd).pow_const _).ennreal_ofReal
  rw [countLevelLaw, lintegral_add_measure, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    ENNReal.ofReal_zero, smul_eq_mul, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hm : Measurable (fun a : ℝ => (a, level j)) := measurable_id.prodMk measurable_const
  rw [lintegral_map hf hm]

open QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw
open QG.Scalar.Binding

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {Z : Sorted N A i h} {G : QG.ScalarModel.BH.IdleLaw.Smoother}

/-- The finite law preserves the joint count and setting labels. -/
abbrev PhotoIndex (P : Photo G Z) := Σ s : Z.settings, Fin (P.counts s).n

theorem signal_sum_photoIndex (P : Photo G Z) (v : Letters.E)
    (f : ∀ s, Record (s := s) (T.atKey s) → ℝ) :
    signal P v f =
      ∑ j : PhotoIndex P, freqWeight P v j.1 j.2 * f j.1 ((P.counts j.1).result j.2) := by
  rw [Fintype.sum_sigma]
  exact (Finset.sum_coe_sort Z.settings (fun s => ∑ l,
    freqWeight P v s l * f s ((P.counts s).result l))).symm

private theorem sumProjection {ι : Type*} {K : Hilbert} (M : ι → Op K)
    (hproj : ∀ j, Body.project (M j)) (hapart : Pairwise (fun j k => M j * M k = 0))
    (S : Finset ι) : IsStarProjection (∑ j ∈ S, M j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsStarProjection.zero (Op K)
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    have h := hproj j
    refine (show IsStarProjection (M j) from ⟨h.2, h.1⟩).add ih ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun k hk => hapart (fun he => hj (he ▸ hk))

private theorem projectBorn {K : Hilbert} (M : Op K) (hM : Body.project M)
    (v : K.E) : (ev v M).re = ‖M v‖ ^ 2 := by
  have he : M.adjoint = M := hM.1.star_eq
  have hp : M (M v) = M v := DFunLike.congr_fun hM.2 v
  have hh : ⟪M v, M v⟫_ℂ = ev v M := by
    rw [← M.adjoint_inner_right, he, hp]
    rfl
  rw [← hh, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

private theorem channelBorn_nonneg {K H : Hilbert} (C : Channel K H) (M : Op H)
    (hM : 0 ≤ M) (v : K.E) : 0 ≤ (ev v (C.pull M)).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hM
  have hm : MatrixPositive (fun _ _ : Fin 1 => M) := by
    intro u
    simpa only [Fin.sum_univ_one] using hpos.inner_nonneg_right (u 0)
  have he := C.cp 1 (fun _ _ => M) hm (fun _ => v)
  simp only [Fin.sum_univ_one] at he
  exact (Complex.nonneg_iff.mp he).1

/-- The total successful count mass is bounded by the norm of the
actual input. This follows from the orthogonality of the count effects
inside each setting and of the settings before counting. -/
theorem photoCountMass_le (P : Photo G Z) (v : Letters.E) :
    signal P v (fun _ _ => 1) ≤ ‖v‖ ^ 2 := by
  classical
  let w := Z.state v
  let K (s : Live B) := ∑ l, (P.counts s).take l
  have hK (s : Live B) : IsStarProjection (K s) :=
    sumProjection (P.counts s).take (P.counts s).measure.1 (P.counts s).measure.2 Finset.univ
  have hcount (s : Live B) : (∑ l, freqWeight P v s l) ≤ ‖Z.branch s v‖ ^ 2 := by
    have hpos := channelBorn_nonneg (Z.leg s true) (1 - K s) (hK s).one_sub.nonneg
      (Z.branch s v)
    simp only [K, ev, map_sub, map_sum, (Z.leg s true).total, sub_apply,
      one_apply_eq_self, inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.sub_re,
      RCLike.ofReal_eq_complex_ofReal, sum_apply, inner_sum,
      Complex.re_sum] at hpos
    exact sub_nonneg.mp (by
      simpa only [freqWeight, Sorted.mean, ev, ← Complex.ofReal_pow, Complex.ofReal_re] using hpos)
  let M := ∑ s ∈ Z.settings, Z.seen s
  have hM : IsStarProjection M := sumProjection Z.seen Z.setting.1 Z.setting.2 Z.settings
  have hnorm' : (ev w M).re ≤ ‖w‖ ^ 2 := by
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hM.one_sub.nonneg
    have hh := (Complex.nonneg_iff.mp (hpos.inner_nonneg_right w)).1
    simpa only [ev, sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
      sub_nonneg] using hh
  calc
    signal P v (fun _ _ => 1) = ∑ s ∈ Z.settings, ∑ l, freqWeight P v s l := by
      simp only [signal, mul_one]
    _ ≤ ∑ s ∈ Z.settings, ‖Z.branch s v‖ ^ 2 := Finset.sum_le_sum fun s _ => hcount s
    _ = (ev w M).re := by
      simp only [M, ev, sum_apply, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun s _ => (projectBorn (Z.seen s) (Z.setting.1 s) w).symm
    _ ≤ ‖w‖ ^ 2 := hnorm'
    _ = ‖v‖ ^ 2 := by rw [show w = Z.state v from rfl, Z.state.norm_map]

/-- Exhibit the canonical joint distribution from measured conditional
level laws. The first marginal uses the true occupied-level operator;
the second uses the actual photo, including the omitted count mass. -/
theorem coupled_of_countLaws (P : Photo G Z) (E : Balance N R) (v : Letters.E)
    (t δ : ℝ) (S : Spectrum E.H) (hS : S.operator = everywhere E.level)
    (conditional : PhotoIndex P → Measure ℝ)
    (hprob : ∀ j, IsProbabilityMeasure (conditional j))
    (hv : ‖v‖ ≤ 1)
    (hfirst : S.law (E.V (ordinary x (actualAt A i h t v))) =
      ENNReal.ofReal (1 - signal P v (fun _ _ => 1)) • Measure.dirac 0 +
        ∑ j : PhotoIndex P, ENNReal.ofReal (freqWeight P v j.1 j.2) • conditional j)
    (hsquare : (∑ j : PhotoIndex P, ENNReal.ofReal (freqWeight P v j.1 j.2) *
        ∫⁻ a, ENNReal.ofReal
          ((a - remaining Z G j.1 ((P.counts j.1).result j.2) t) ^ 2) ∂conditional j) ≤
      ENNReal.ofReal (δ ^ 2)) :
    coupled P E v t δ := by
  let wgt (j : PhotoIndex P) := freqWeight P v j.1 j.2
  let value (j : PhotoIndex P) := remaining Z G j.1 ((P.counts j.1).result j.2) t
  have htot : signal P v (fun _ _ => 1) = ∑ j, wgt j := by
    rw [signal_sum_photoIndex]
    simp only [mul_one, wgt]
  have hw (j : PhotoIndex P) : 0 ≤ wgt j := freqWeight_nonneg P v j.1 j.2
  have hweight : signal P v (fun _ _ => 1) ≤ 1 :=
    (photoCountMass_le P v).trans (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2)
  have ht := htot ▸ hweight
  refine ⟨S, countLevelLaw wgt value conditional, hS,
    countLevelLaw_probability wgt value conditional hw ht hprob, ?_, ?_, ?_⟩
  · rw [countLevelLaw_first, hfirst, htot]
  · intro U hU
    rw [countLevelLaw_second wgt value conditional hw ht hprob U hU]
    simp only [signal_sum_photoIndex, value, wgt]
  · rw [countLevelLaw_square]
    exact hsquare

private theorem levelProject (E : Balance N R) :
    QG.ScalarModel.BH.IdleLaw.projectBetween E.level E.after (R ^ 5) :=
  E.read.1 E.level (by simp)

/-- The spectral resolution of the actual occupied level observable. -/
def occupiedLevelSpectrum (E : Balance N R) : Spectrum E.H :=
  BoundedBlockSpectrum.boundedSpectrum E.level (levelProject E).1

theorem occupiedLevelSpectrum_operator (E : Balance N R) :
    (occupiedLevelSpectrum E).operator = everywhere E.level :=
  BoundedBlockSpectrum.boundedSpectrum_operator E.level (levelProject E).1

/-- The actual Born law of the occupied level reading at date t. -/
def actualLevelLaw (E : Balance N R) (A : QG.Canonical.BH.Occupation B)
    (i : Bool) (h : A.first ≤ R) (v : Letters.E) (t : ℝ) : Measure ℝ :=
  (occupiedLevelSpectrum E).law (E.V (ordinary x (actualAt A i h t v)))

theorem actualLevelLaw_probability (E : Balance N R) (v : Letters.E) (t : ℝ)
    (hv : ‖v‖ = 1) : IsProbabilityMeasure (actualLevelLaw E A i h v t) := by
  let S := occupiedLevelSpectrum E
  let w := E.V (ordinary x (actualAt A i h t v))
  let := S.finite w
  have hw : ‖w‖ = 1 := by simpa only [w, ordinary, LinearIsometry.norm_map,
    LinearIsometryEquiv.norm_map] using hv
  constructor
  change S.law w Set.univ = 1
  have hh := QG.Recognition.lawMass S w
  rw [measureReal_def, hw, one_pow] at hh
  rw [← ENNReal.ofReal_toReal (measure_ne_top (S.law w) Set.univ), hh, ENNReal.ofReal_one]

theorem actualLevelLaw_supported (E : Balance N R) (v : Letters.E) (t : ℝ) :
    ∀ᵐ u ∂actualLevelLaw E A i h v t, u ∈ Set.Icc 0 (R ^ 5) := by
  let w := E.V (ordinary x (actualAt A i h t v))
  have hproj := levelProject E
  let w₀ := E.V (ordinary x (actualAt A i h t (ket (0 : Fin 3))))
  have hw₀ : ‖w₀‖ = 1 := by
    rw [show w₀ = E.V (ordinary x (actualAt A i h t (ket (0 : Fin 3)))) from rfl,
      E.V.norm_map, ordinary, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    exact (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  let : Nontrivial E.H.E := ⟨⟨w₀, 0, fun he => by simp [he] at hw₀⟩⟩
  have hcut : spectrum ℝ E.level ⊆ Set.Icc 0 (R ^ 5) := by
    intro u hu
    exact ⟨spectrum_nonneg_of_nonneg hproj.2.1 hu,
      (Real.le_norm_self u).trans ((spectrum.norm_le_norm_of_mem hu).trans hproj.2.2.2)⟩
  have hs := BoundedBlockSpectrum.boundedSpectrum_law_support E.level hproj.1 w
  change ∀ᵐ u ∂(occupiedLevelSpectrum E).law w, u ∈ Set.Icc 0 (R ^ 5)
  exact ae_iff.mpr (measure_mono_null (Set.compl_subset_compl.mpr hcut) hs)

/-- Terminal count price, with the missed count mass at zero. -/
def terminalCountLaw (P : Photo G Z) (v : Letters.E) (t : ℝ) : Measure ℝ :=
  (countLevelLaw (fun j : PhotoIndex P => freqWeight P v j.1 j.2)
    (fun j => remaining Z G j.1 ((P.counts j.1).result j.2) t)
    (fun _ => Measure.dirac 0)).map Prod.snd

private theorem photoCountMass_sigma_le (P : Photo G Z) {v : Letters.E} (hv : ‖v‖ ≤ 1) :
    (∑ j : PhotoIndex P, freqWeight P v j.1 j.2) ≤ 1 := by
  have h := (photoCountMass_le P v).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2)
  rwa [signal_sum_photoIndex, Finset.sum_congr rfl (fun _ _ => mul_one _)] at h

theorem terminalCountLaw_probability (P : Photo G Z) (v : Letters.E) (t : ℝ)
    (hv : ‖v‖ ≤ 1) : IsProbabilityMeasure (terminalCountLaw P v t) := by
  unfold terminalCountLaw
  let := countLevelLaw_probability
    (fun j : PhotoIndex P => freqWeight P v j.1 j.2)
    (fun j => remaining Z G j.1 ((P.counts j.1).result j.2) t)
    (fun _ => Measure.dirac 0) (fun j => freqWeight_nonneg P v j.1 j.2)
    (photoCountMass_sigma_le P hv) (fun _ => inferInstance)
  constructor
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem terminalCountLaw_event (P : Photo G Z) (v : Letters.E) (t : ℝ)
    (hv : ‖v‖ ≤ 1) (S : Set ℝ) (hS : MeasurableSet S) :
    (terminalCountLaw P v t).real S =
      let z := if 0 ∈ S then (1 : ℝ) else 0
      z + signal P v (fun s r => (if remaining Z G s r t ∈ S then 1 else 0) - z) := by
  simp only [terminalCountLaw, signal_sum_photoIndex]
  exact countLevelLaw_second (fun j : PhotoIndex P => freqWeight P v j.1 j.2)
    (fun j => remaining Z G j.1 ((P.counts j.1).result j.2) t)
    (fun _ => Measure.dirac 0) (fun j => freqWeight_nonneg P v j.1 j.2)
    (photoCountMass_sigma_le P hv) (fun _ => inferInstance) S hS

/-- Finish the canonical coupling on the actual level and count
marginals from its successful comparison law. The omitted mass is
charged at the true price cap and remains present in both marginals. -/
theorem coupled_of_goodPriceLaw (P : Photo G Z) (E : Balance N R) (v : Letters.E)
    (t δ K : ℝ) (hv : ‖v‖ = 1) (hK : R ^ 5 ≤ K)
    (good : Measure Plane)
    (hfst : good.map Prod.fst ≤ actualLevelLaw E A i h v t)
    (hsnd : good.map Prod.snd ≤ terminalCountLaw P v t)
    (hν : ∀ᵐ a ∂terminalCountLaw P v t, a ∈ Set.Icc 0 K)
    (hcost : (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂good) +
      ENNReal.ofReal (K ^ 2) * (1 - good Set.univ) ≤ ENNReal.ofReal (δ ^ 2)) :
    coupled P E v t δ := by
  let := actualLevelLaw_probability (A := A) (i := i) (h := h) E v t hv
  let := terminalCountLaw_probability P v t hv.le
  have hμ : ∀ᵐ u ∂actualLevelLaw E A i h v t, u ∈ Set.Icc 0 K :=
    (actualLevelLaw_supported (A := A) (i := i) (h := h) E v t).mono fun _ hu =>
      ⟨hu.1, hu.2.trans hK⟩
  obtain ⟨μ, hp, h₁, h₂, _, hc⟩ := completePriceCoupling _ _ good K hfst hsnd hμ hν
  refine ⟨occupiedLevelSpectrum E, μ, occupiedLevelSpectrum_operator E, hp, h₁, ?_, hc.trans hcost⟩
  intro S hS
  rw [h₂]
  exact terminalCountLaw_event P v t hv.le S hS

end QG.Scalar.Evaporation
