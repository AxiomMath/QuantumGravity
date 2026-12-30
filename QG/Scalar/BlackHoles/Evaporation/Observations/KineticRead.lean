import QG.Canonical.BlackHoles.KineticCut
import QG.Scalar.BlackHoles.Records.Memory.Stability
import QG.Boson.Vacuum
import QG.Witness.SpectralStock

/-! Kinetic readings of restrictions of the same capped annular output. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition QG.Witness
open QG.Canonical.KineticCut QG.Scalar.Records

variable {c : Constants} {x : Realized c}

private theorem restricted_predual_triangle {H : Hilbert} (actual ideal target : State H)
    {obs : Set (Op H)} (hzero : 0 ∈ obs) :
    predual actual target obs ≤ predual actual ideal + predual ideal target obs := by
  have hset (a b : State H) :
      BddAbove {r | ∃ U ∈ obs, ‖U‖ ≤ 1 ∧ r = ‖a.read U - b.read U‖} := by
    refine (unitBound a b).mono ?_
    rintro _ ⟨U, _, hU, hr⟩
    exact ⟨U, Set.mem_univ _, hU, hr⟩
  unfold predual
  apply csSup_le
  · exact ⟨0, 0, hzero, by simp, by simp [Density.read]⟩
  rintro _ ⟨U, hU, hnorm, rfl⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (actual.read U) (ideal.read U) (target.read U)).trans
    (add_le_add (le_csSup (unitBound actual ideal) ⟨U, Set.mem_univ _, hnorm, rfl⟩)
      (le_csSup (hset ideal target) ⟨U, hU, hnorm, rfl⟩))

/-- The same product-thermal witnesses work on every disjoint block family,
with at most one unhalved state-distance error per block. -/
theorem averageBlocks_of_predual (d : BankMode x) {actual ideal : State x.H}
    {n : ℕ} {z η δ : ℝ} (close : predual actual ideal ≤ δ)
    (calibration : averageBlocks d ideal n z η) :
    averageBlocks d actual n z (η + δ) := by
  intro m ι hsize
  obtain ⟨σ, hthermal, hsum⟩ := calibration m ι hsize
  refine ⟨σ, hthermal, ?_⟩
  let obs (j : Fin m) := generated (Set.range fun t : Phases n =>
    unitaryOp (x.F.D (linearAxis (fun i => d.f (ι (j, i))) t)))
  change (∑ j, predual actual (σ j) (obs j)) ≤ (m : ℝ) * (η + δ)
  change (∑ j, predual ideal (σ j) (obs j)) ≤ (m : ℝ) * η at hsum
  calc
    _ ≤ ∑ j, (δ + predual ideal (σ j) (obs j)) := by
      apply Finset.sum_le_sum
      intro j _
      have hzero : 0 ∈ obs j := fun U _ => Commute.zero_left U
      exact (restricted_predual_triangle actual ideal (σ j) hzero).trans
        (add_le_add close le_rfl)
    _ = (m : ℝ) * δ + ∑ j, predual ideal (σ j) (obs j) := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (η + δ) := by rw [mul_add, add_comm (_ * η)]; exact add_le_add le_rfl hsum

/-- Number support on the actual Fock number spectrum of the subbank output. -/
def KineticNumberCapped (x : Realized c) (cap : ℕ) (ρ : State x.H) : Prop :=
  ∀ᵐ u ∂stateLaw ρ x.F.number, u ∈ Set.Icc 0 (cap : ℝ)

private def numberMomentWeight (d : BankMode x) (m : ℕ) (z u : ℝ) : ℝ :=
  |u / d.n - z| ^ m

private def cappedMomentWeight (d : BankMode x) (cap m : ℕ) (z : ℝ) : ℝ → ℝ :=
  (Set.Icc 0 (cap : ℝ)).indicator (numberMomentWeight d m z)

/-- A positive operator-norm bound for the moment on the shared cap. -/
def kineticMomentBound (d : BankMode x) (cap m : ℕ) (z : ℝ) : ℝ :=
  1 + ((cap : ℝ) / d.n + |z|) ^ m

theorem kineticMomentBound_one_le (d : BankMode x) (cap m : ℕ) (z : ℝ) :
    1 ≤ kineticMomentBound d cap m z := by
  unfold kineticMomentBound
  exact le_add_of_nonneg_right (pow_nonneg (by positivity) _)

private theorem cappedMomentWeight_measurable (d : BankMode x) (cap m : ℕ) (z : ℝ) :
    Measurable (cappedMomentWeight d cap m z) := by
  apply Measurable.indicator _ measurableSet_Icc
  unfold numberMomentWeight
  fun_prop

private theorem cappedMomentWeight_nonneg (d : BankMode x) (cap m : ℕ) (z u : ℝ) :
    0 ≤ cappedMomentWeight d cap m z u := by
  unfold cappedMomentWeight
  apply Set.indicator_nonneg
  intro u _
  exact pow_nonneg (abs_nonneg _) _

private theorem cappedMomentWeight_le (d : BankMode x) (cap m : ℕ) (z u : ℝ) :
    cappedMomentWeight d cap m z u ≤ kineticMomentBound d cap m z := by
  by_cases hu : u ∈ Set.Icc 0 (cap : ℝ)
  · rw [cappedMomentWeight, Set.indicator_of_mem hu, numberMomentWeight]
    have hd : 0 ≤ (d.n : ℝ) := Nat.cast_nonneg _
    have hb : |u / d.n - z| ≤ (cap : ℝ) / d.n + |z| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (div_nonneg hu.1 hd)]
      exact add_le_add (div_le_div_of_nonneg_right hu.2 hd) le_rfl
    exact (pow_le_pow_left₀ (abs_nonneg _) hb m).trans
      (le_add_of_nonneg_left zero_le_one)
  · rw [cappedMomentWeight, Set.indicator_of_notMem hu]
    exact zero_le_one.trans (kineticMomentBound_one_le d cap m z)

private theorem cappedMomentSymbol_borel (d : BankMode x) (cap m : ℕ) (z : ℝ) :
    IsBoundedBorel (fun u => (cappedMomentWeight d cap m z u : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (cappedMomentWeight_measurable d cap m z),
    kineticMomentBound d cap m z, fun u => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (cappedMomentWeight_nonneg d cap m z u)]
  exact cappedMomentWeight_le d cap m z u

/-- The bounded spectral observable that represents the number moment on the cap. -/
def cappedKineticMoment (d : BankMode x) (cap m : ℕ) (z : ℝ) : Op x.H :=
  x.F.number.bounded (fun u => (cappedMomentWeight d cap m z u : ℂ))

theorem cappedKineticMoment_norm (d : BankMode x) (cap m : ℕ) (z : ℝ) :
    ‖cappedKineticMoment d cap m z‖ ≤ kineticMomentBound d cap m z := by
  apply boundedNorm x.F.number (cappedMomentSymbol_borel d cap m z)
    (zero_le_one.trans (kineticMomentBound_one_le d cap m z))
  intro u
  rw [Complex.norm_real, Real.norm_of_nonneg (cappedMomentWeight_nonneg d cap m z u)]
  exact cappedMomentWeight_le d cap m z u

/-- The full canonical moment equals the bounded read for any state supported
on the cap. The equality uses the actual scalar spectral laws of the density. -/
theorem cappedKineticMoment_read (d : BankMode x) {cap : ℕ} (m : ℕ) (z : ℝ)
    {ρ : State x.H} (support : KineticNumberCapped x cap ρ) :
    (∑' i, ∫⁻ u, ENNReal.ofReal (|u / d.n - z| ^ m) ∂x.F.number.law (ρ.vec i)) =
      ENNReal.ofReal (ρ.read (cappedKineticMoment d cap m z)).re := by
  have hw := cappedMomentWeight_measurable d cap m z
  have hi : Integrable (cappedMomentWeight d cap m z) (stateLaw ρ x.F.number) := by
    apply Integrable.of_bound hw.aestronglyMeasurable (kineticMomentBound d cap m z)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (cappedMomentWeight_nonneg d cap m z u)]
      exact cappedMomentWeight_le d cap m z u
  rw [cappedKineticMoment, readSpectral _ _ (cappedMomentSymbol_borel d cap m z),
    integral_complex_ofReal, Complex.ofReal_re]
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (cappedMomentWeight_nonneg d cap m z))]
  change (∑' i, ∫⁻ u, ENNReal.ofReal (numberMomentWeight d m z u) ∂x.F.number.law (ρ.vec i)) = _
  rw [← lintegral_sum_measure]
  apply lintegral_congr_ae
  exact support.mono fun u hu => by simp [cappedMomentWeight, Set.indicator_of_mem hu]

/-- A shared cap makes the complete comparison sufficient for both tests. -/
theorem readKinetic_of_predual (d : BankMode x) {cap m n : ℕ} {z η δ ε : ℝ}
    {actual ideal : State x.H} (close : predual actual ideal ≤ δ)
    (actualSupport : KineticNumberCapped x cap actual)
    (idealSupport : KineticNumberCapped x cap ideal)
    (calibration : readKinetic d ideal m n z η)
    (hη : 0 ≤ η) (budget : η + kineticMomentBound d cap m z * δ ≤ ε) :
    readKinetic d actual m n z ε := by
  have hδ : 0 ≤ δ := (predualPos actual ideal).trans close
  have hb : η + δ ≤ ε := (add_le_add (show η ≤ η from le_rfl)
    (le_mul_of_one_le_left hδ (kineticMomentBound_one_le d cap m z))).trans budget
  obtain ⟨blocks, moment⟩ := calibration
  constructor
  · intro k ι hk
    obtain ⟨σ, hσ, hsum⟩ := averageBlocks_of_predual d close blocks k ι hk
    exact ⟨σ, hσ, hsum.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k))⟩
  · rw [cappedKineticMoment_read d m z actualSupport]
    rw [cappedKineticMoment_read d m z idealSupport] at moment
    have hi := (ENNReal.ofReal_le_ofReal_iff hη).mp moment
    have hnorm := predualBound actual ideal
      (zero_lt_one.trans_le (kineticMomentBound_one_le d cap m z))
      (cappedKineticMoment_norm d cap m z)
    have hread := (Complex.abs_re_le_norm
      (actual.read (cappedKineticMoment d cap m z) - ideal.read (cappedKineticMoment d cap m z))).trans
        (hnorm.trans (mul_le_mul_of_nonneg_left close
          (zero_le_one.trans (kineticMomentBound_one_le d cap m z))))
    rw [Complex.sub_re] at hread
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hread)).trans
      ((add_le_add le_rfl hi).trans (by simpa only [add_comm] using budget))

variable {b : Radius} {p : Body.Calibration b} {Z : Zone b}
  {M R collar : ℝ} {I : Finset Band} {X : InteriorRead (x := x) p Z M R collar I}
  {eY : BankMode x} {E E' : Channel x.H x.H} {V : Iso Letters x.H} {δ : ℝ}
  (T : Transfer X eY E E' V δ)

/-- The joint comparison survives the prescribed left leg and subbank restriction. -/
theorem kineticRestriction_error {e : BankMode x} (L : Restriction e) :
    ErrorLE (T.restrict L) (T.restrictIdeal L) δ :=
  ErrorLE_post L.map (ErrorLE_post T.split.left T.comparison)

private theorem numberOverflow_vacuum (x : Realized c) (cap : ℕ) :
    x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ x.o = 0 := by
  rw [show x.o = x.F.o from x.Q.vacuum]
  apply QG.Boson.wave_eq_zero x.F
  intro n
  have hc := x.F.count (Set.Icc 0 (cap : ℝ))ᶜ measurableSet_Icc.compl n x.F.o
  by_cases hn : n = 0
  · subst n
    have hz : (0 : ℝ) ∈ Set.Icc 0 (cap : ℝ) := ⟨le_rfl, Nat.cast_nonneg _⟩
    filter_upwards [hc] with k hk
    simpa [hz] using hk
  · filter_upwards [hc, QG.Boson.vacuum_positive x.F hn] with k hk hv
    simpa [hv] using hk

/-- The subbank operation creates no number overflow from the capped
interior factor. This is an operator condition on the chosen restriction. -/
def KineticRestrictionRespectsCap {e : BankMode x} (L : Restriction e) (cap : ℕ) : Prop :=
  x.F.number.P (Set.Icc 0 (cap : ℝ)) *
    L.map.pull (x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ) = 0

private theorem clipped_restricted_overflow {e : BankMode x} (L : Restriction e) (cap : ℕ)
    {W : Hilbert} (J : Split x.H x.H W) (support : KineticRestrictionRespectsCap L cap) :
    clipped J cap (J.left.pull (L.map.pull (x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ))) = 0 := by
  let U := L.map.pull (x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ)
  have hvac : ev (J.pair x.o x.o) (J.left.pull U) = 0 := by
    rw [ev, J.first, J.inner, ← show ev x.o U = ⟪x.o, U x.o⟫_ℂ from rfl,
      show ev x.o U = 0 by
        rw [show U = L.map.pull _ from rfl, L.vacuum, ev, numberOverflow_vacuum, inner_zero_right],
      zero_mul]
  have hleft (n : ℕ) (hn : n ∈ Finset.range (cap + 1)) :
      x.F.number.P {(n : ℝ)} * U = 0 := by
    have hsmall : ({(n : ℝ)} : Set ℝ) ⊆ Set.Icc 0 (cap : ℝ) :=
      Set.singleton_subset_iff.mpr ⟨Nat.cast_nonneg n, Nat.cast_le.mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn))⟩
    have hproj : x.F.number.P {(n : ℝ)} * x.F.number.P (Set.Icc 0 (cap : ℝ)) =
        x.F.number.P {(n : ℝ)} := by
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Icc,
        Set.inter_eq_left.mpr hsmall]
    rw [← hproj, mul_assoc, show x.F.number.P (Set.Icc 0 (cap : ℝ)) * U = 0 from support,
      mul_zero]
  have hcut : jointPrefix J cap * J.left.pull U = 0 := by
    rw [jointPrefix, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro n hn
    apply onTotal (pairTotal J)
    rintro ⟨v, w⟩
    simp only [mul_apply_eq_comp, J.first, J.second]
    have hz : x.F.number.P {(n : ℝ)} (U v) = 0 := DFunLike.congr_fun (hleft n hn) v
    rw [hz, zero_apply]
    rw [← inner_self_eq_zero (𝕜 := ℂ), J.inner]
    simp
  change jointPrefix J cap * J.left.pull U * jointPrefix J cap +
    ev (J.pair x.o x.o) (J.left.pull U) • (1 - jointPrefix J cap) = 0
  rw [hcut, hvac, zero_mul, zero_smul, add_zero]

private theorem kineticNumberCapped_of_zero {cap : ℕ} {ρ : State x.H}
    (hz : ρ.read (x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ) = 0) :
    KineticNumberCapped x cap ρ := by
  change Set.Icc 0 (cap : ℝ) ∈ ae (stateLaw ρ x.F.number)
  rw [mem_ae_iff, ← measureReal_eq_zero_iff]
  exact Complex.ofReal_eq_zero.mp ((readProjection ρ x.F.number measurableSet_Icc.compl).symm.trans hz)

/-- Both reduced outputs are supported on the actual joint number cap when
the chosen subbank operation respects it. The common vacuum overflow has
number zero, and the retained part of the joint cut cannot populate overflow. -/
theorem kineticRestriction_capped {e : BankMode x} (L : Restriction e)
    (support : KineticRestrictionRespectsCap L ⌈R ^ 6⌉₊) {ρ : State Letters}
    {actual ideal : State x.H}
    (actualRead : Reduced (T.restrict L) ρ actual)
    (idealRead : Reduced (T.restrictIdeal L) ρ ideal) :
    KineticNumberCapped x ⌈R ^ 6⌉₊ actual ∧ KineticNumberCapped x ⌈R ^ 6⌉₊ ideal := by
  have hc := clipped_restricted_overflow L ⌈R ^ 6⌉₊ T.split support
  constructor
  · apply kineticNumberCapped_of_zero
    rw [actualRead, T.restrictAtCut, hc, map_zero]
    simp [isometry, oneKraus, Density.read]
  · apply kineticNumberCapped_of_zero
    rw [idealRead]
    change ρ.read (isometry V (T.ideal.pull
      (T.split.left.pull (L.map.pull (x.F.number.P (Set.Icc 0 (⌈R ^ 6⌉₊ : ℕ))ᶜ))))) = 0
    rw [T.idealCut, hc, map_zero]
    simp [isometry, oneKraus, Density.read]

/-- Transfer the ideal calibration to the fixed actual reduced state of a
chosen restriction of the same physical annular transfer. -/
theorem readKinetic_of_transfer {e : BankMode x} (L : Restriction e)
    {ρ : State Letters} {actual ideal : State x.H}
    (actualRead : Reduced (T.restrict L) ρ actual)
    (idealRead : Reduced (T.restrictIdeal L) ρ ideal)
    (actualSupport : KineticNumberCapped x ⌈R ^ 6⌉₊ actual)
    (idealSupport : KineticNumberCapped x ⌈R ^ 6⌉₊ ideal)
    {m n : ℕ} {z η ε : ℝ} (hη : 0 ≤ η)
    (calibration : readKinetic e ideal m n z η)
    (budget : η + kineticMomentBound e ⌈R ^ 6⌉₊ m z * δ ≤ ε) :
    readKinetic e actual m n z ε :=
  readKinetic_of_predual e
    (predual_of_error (kineticRestriction_error T L) (Set.mem_univ ρ) actualRead idealRead)
    actualSupport idealSupport calibration hη budget

/-- Choose each admissible subbank restriction before the logical input, and
transfer the calibration from its fixed ideal channel. A single no-overflow
condition on each restriction gives the same cap for both states. -/
theorem kineticNarrow_of_transfer {j : Band} {density η ε : ℝ} {m n : ℕ}
    (hη : 0 ≤ η)
    (bank : ∀ e : BankMode x, contained e (X.sub j) → density * (kinetic p M)^3 ≤ e.n →
      ∃ L : Restriction e,
        (η + kineticMomentBound e ⌈R ^ 6⌉₊ m (Body.occupation (dagger b.b) j.center) * δ ≤ ε) ∧
        KineticRestrictionRespectsCap L ⌈R ^ 6⌉₊ ∧
        (∀ ρ : State Letters, ∃ ideal,
          Reduced (T.restrictIdeal L) ρ ideal ∧
          readKinetic e ideal m n (Body.occupation (dagger b.b) j.center) η)) :
    Narrow T j density ε m n := by
  intro e he hrank
  obtain ⟨L, hbudget, hcap, hideal⟩ := bank e he hrank
  refine ⟨L, fun ρ => ?_⟩
  obtain ⟨ideal, hi, hcal⟩ := hideal ρ
  obtain ⟨A, _, hp, _⟩ := kineticRestriction_error T L
  obtain ⟨actual, ha⟩ := channelState A ρ
  have ha' : Reduced (T.restrict L) ρ actual := fun U => (ha U).symm.trans
    (congrArg (fun Y => ρ.read Y) (hp U).1.symm)
  obtain ⟨actualCap, idealCap⟩ := kineticRestriction_capped T L hcap ha' hi
  exact ⟨actual, ha', readKinetic_of_transfer T L ha' hi actualCap idealCap hη hcal hbudget⟩

end QG.Scalar.Evaporation
