import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
import QG.Boson.Coordinates
import QG.Boson.Cone

/-! The Lebesgue coefficient embedding for the scalar vacancies of Volume V. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators ENNReal InnerProductSpace Classical

namespace QG.Scalar.Binding

abbrev VacancyTotals := ℝ × Space3

/-- Physical coefficient support, with the energy in the assigned window. -/
def vacancyRegion (I : Set ℝ) : Set VacancyTotals :=
  {z | z.1 ∈ I ∧ ‖z.2‖ < z.1 / 10}

theorem vacancyRegion_measurable {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (vacancyRegion I) :=
  (measurable_fst hI).inter
    (measurableSet_lt measurable_snd.norm (measurable_fst.div_const _))

abbrev VacancyAmbient := Lp ℂ 2 (volume : Measure VacancyTotals)

/-- The full subspace of Lebesgue square-integrable coefficients vanishing
almost everywhere outside the physical region. -/
def vacancyCoefficients (I : Set ℝ) : Submodule ℂ VacancyAmbient where
  carrier := {f | ∀ᵐ z ∂volume, z ∉ vacancyRegion I → f z = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure VacancyTotals))]
      with z hz using fun _ => hz
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with z hf hg hfg
    intro hz
    simpa only [Pi.add_apply, hf hz, hg hz, add_zero] using hfg
  smul_mem' := by
    intro a f hf
    filter_upwards [hf, Lp.coeFn_smul a f] with z hf haf
    intro hz
    simpa only [Pi.smul_apply, hf hz, smul_zero] using haf

section Coefficient
variable {I : Set ℝ}

/-- A measurable representative cut pointwise to the physical coefficient region. -/
def vacancyCoefficientRep (f : vacancyCoefficients I) : VacancyTotals → ℂ :=
  (vacancyRegion I).indicator ((Lp.aestronglyMeasurable f.val).aemeasurable.mk f.val)

private theorem vacancyCoefficientRep_measurable (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    Measurable (vacancyCoefficientRep f) :=
  (Lp.aestronglyMeasurable f.val).aemeasurable.measurable_mk.indicator
    (vacancyRegion_measurable hI)

private theorem vacancyCoefficientRep_zero (f : vacancyCoefficients I) :
    ∀ z ∉ vacancyRegion I, vacancyCoefficientRep f z = 0 :=
  fun _ hz => Set.indicator_of_notMem hz _

theorem vacancyCoefficientRep_ae (f : vacancyCoefficients I) :
    vacancyCoefficientRep f =ᵐ[volume] f.val := by
  have hsupport : ∀ᵐ z ∂volume, z ∉ vacancyRegion I → f.val z = 0 := f.property
  filter_upwards [hsupport, (Lp.aestronglyMeasurable f.val).aemeasurable.ae_eq_mk]
    with z hzero hrep
  by_cases hz : z ∈ vacancyRegion I
  · simpa only [vacancyCoefficientRep, Set.indicator_of_mem hz] using hrep.symm
  · rw [vacancyCoefficientRep_zero f z hz, hzero hz]

/-- Multiply coefficients by the indicator of any measurable set of
physical energy and momentum. -/
def vacancyCoefficientCut {A : Set VacancyTotals} (hA : MeasurableSet A)
    (f : vacancyCoefficients I) : vacancyCoefficients I := by
  let hLp := (Lp.memLp f.val).indicator hA.nullMeasurableSet
  refine ⟨hLp.toLp (A.indicator f.val), ?_⟩
  have hsupport : ∀ᵐ z ∂volume, z ∉ vacancyRegion I → f.val z = 0 := f.property
  filter_upwards [hsupport, hLp.coeFn_toLp] with z hz hrep
  intro hz'
  rw [hrep]
  by_cases h : z ∈ A
  · rw [Set.indicator_of_mem h, hz hz']
  · exact Set.indicator_of_notMem h _

theorem vacancyCoefficientCut_ae {A : Set VacancyTotals} (hA : MeasurableSet A)
    (f : vacancyCoefficients I) :
    (vacancyCoefficientCut hA f).val =ᵐ[volume] A.indicator f.val :=
  ((Lp.memLp f.val).indicator hA.nullMeasurableSet).coeFn_toLp

end Coefficient

/-- The graph disintegration makes the totals map nonsingular for Lebesgue
measure, so coefficient representatives can be compared on the shell. -/
theorem vacancyTotals_quasiMeasurePreserving {c : Constants} {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) :
    Measure.QuasiMeasurePreserving (vacancyTotals c : Shell n → VacancyTotals) volume volume := by
  refine ⟨vacancyTotals_measurable c n, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hnull
  rw [Measure.map_apply (vacancyTotals_measurable c n) hA]
  let F : VacancyTotals × Shell n → ℝ≥0∞ := (Prod.fst ⁻¹' A).indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator (measurable_fst hA)
  have hgraph := D.graph F hF
  have hleft : (fun k => F (vacancyTotals c k, k)) =
      ((vacancyTotals c) ⁻¹' A).indicator (1 : Shell n → ℝ≥0∞) := rfl
  rw [hleft, lintegral_indicator_one ((vacancyTotals_measurable c n) hA)] at hgraph
  rw [hgraph]
  have hnot : ∀ᵐ z ∂(volume : Measure VacancyTotals), z ∉ A := ae_iff.2 (by simpa using hnull)
  calc
    (∫⁻ z, ∫⁻ k, F (z, k) ∂D.atTotals z) = ∫⁻ _z : VacancyTotals, 0 := by
      apply lintegral_congr_ae
      filter_upwards [hnot] with z hz
      have hzero (k : Shell n) : F (z, k) = 0 :=
        Set.indicator_of_notMem (show (z, k) ∉ Prod.fst ⁻¹' A from hz) _
      simp [hzero]
    _ = 0 := lintegral_zero

/-- Physical totals and the actual Fock joint charge use different units. -/
def vacancyChargeCoordinates (c : Constants) (z : VacancyTotals) : Four :=
  (c.hbar / c.length) • z

theorem vacancyChargeCoordinates_measurable (c : Constants) :
    Measurable (vacancyChargeCoordinates c) :=
  continuous_id.const_smul (c.hbar / c.length) |>.measurable

theorem vacancyChargeCoordinates_pos (c : Constants) :
    0 < c.hbar / c.length :=
  div_pos c.quantum (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))

theorem vacancyChargeCoordinates_totals {n : ℕ} (c : Constants) (k : Shell n) :
    vacancyChargeCoordinates c (vacancyTotals c k) = freeTotal c.hbar k := by
  have hL : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
  have hscale : c.hbar / c.length * c.length = c.hbar := div_mul_cancel₀ _ hL
  apply Prod.ext
  · simp only [vacancyChargeCoordinates, vacancyTotals, Prod.smul_fst, smul_eq_mul,
      BH.Body.energy, BH.frequency, Finset.mul_sum, QG.Boson.freeTotal_time, ← mul_assoc, hscale]
  · simp only [vacancyChargeCoordinates, vacancyTotals, Prod.smul_snd, BH.Body.momentum,
      smul_smul, hscale, QG.Boson.freeTotal_space, Finset.smul_sum]

/-- The two supports are measurable in labelled shell coordinates and
invariant under simultaneous particle relabelling. -/
structure VacancyInsertSupport (n : ℕ) where
  side : Set (Shell n)
  mate : Set (Shell n)
  sideMeasured : MeasurableSet side
  mateMeasured : MeasurableSet mate
  sidePerm : ∀ (π : Equiv.Perm (Fin n)) k, k ∘ π ∈ side ↔ k ∈ side
  matePerm : ∀ (π : Equiv.Perm (Fin n)) k, k ∘ π ∈ mate ↔ k ∈ mate

namespace VacancyInsertSupport

variable {c : Constants} {n : ℕ} {I : Set ℝ}

def Mass (P : VacancyInsertSupport n) (D : VacancyPhysicalDisintegration c n)
    (I : Set ℝ) : Prop :=
  ∀ z ∈ vacancyRegion I, 0 < D.atTotals z P.side ∧ D.atTotals z P.side < ⊤ ∧
    0 < D.atTotals z P.mate ∧ D.atTotals z P.mate < ⊤

variable (D : VacancyPhysicalDisintegration c n) (P : VacancyInsertSupport n)

private def shellRep (f : vacancyCoefficients I) : Shell n → ℂ :=
  vacancyCopyWave D P.side P.mate (vacancyCoefficientRep f)

private theorem shellRep_measurable (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    Measurable (P.shellRep D f) :=
  vacancyCopyWave_measurable D P.sideMeasured P.mateMeasured (vacancyCoefficientRep_measurable hI f)

private theorem eLpNorm_two_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ = (∫⁻ k, ENNReal.ofReal (‖g k‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private theorem shellRep_norm (hI : MeasurableSet I) (hMass : P.Mass D I)
    (f : vacancyCoefficients I) :
    eLpNorm (P.shellRep D f) 2 volume = eLpNorm f.val 2 volume := by
  rw [eLpNorm_two_ofReal (P.shellRep_measurable D hI f).aestronglyMeasurable,
    eLpNorm_two_ofReal (Lp.aestronglyMeasurable f.val)]
  rw [show (∫⁻ k, ENNReal.ofReal (‖P.shellRep D f k‖ ^ 2)) =
      ∫⁻ z, ENNReal.ofReal (‖vacancyCoefficientRep f z‖ ^ 2) from
    lintegral_sq_vacancyCopyWave D P.sideMeasured P.mateMeasured hMass
      (vacancyCoefficientRep_measurable hI f) (vacancyCoefficientRep_zero f)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [vacancyCoefficientRep_ae f] with z hz using by rw [hz]

private theorem shellRep_memLp (hI : MeasurableSet I) (hMass : P.Mass D I)
    (f : vacancyCoefficients I) : MemLp (P.shellRep D f) 2 volume :=
  (P.shellRep_norm D hI hMass f).trans_lt (lt_top_iff_ne_top.mpr (Lp.eLpNorm_ne_top f.val))

private def fockCoordinates {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) : QG.Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem fockWave_ext {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {u v : H.E}
    (h : ∀ m, F.wave m u =ᵐ[volume] F.wave m v) : u = v := by
  apply ext_inner_left ℂ
  intro w
  apply (F.inner w u).unique
  exact (F.inner w v).congr_fun fun m =>
    QG.Boson.sectorInner_congr EventuallyEq.rfl (h m)

variable (x : Realized c) (hI : MeasurableSet I) (hMass : P.Mass D I)

include hI hMass in
private theorem insertVector_exists (f : vacancyCoefficients I) :
    ∃ v : x.H.E, x.F.wave n v =ᵐ[volume] vacancyScalarSector (P.shellRep D f) ∧
      ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0 :=
  vacancyFock_singleSector x.F <|
    vacancyScalarSector_valid (P.shellRep_memLp D hI hMass f)
      (vacancyCopyWave_perm D P.sidePerm P.matePerm (vacancyCoefficientRep f))

include hI hMass in
private def insertVector (f : vacancyCoefficients I) : x.H.E :=
  (P.insertVector_exists D x hI hMass f).choose

private theorem insertVector_wave (f : vacancyCoefficients I) :
    x.F.wave n (P.insertVector D x hI hMass f) =ᵐ[volume]
      vacancyScalarSector (P.shellRep D f) :=
  (P.insertVector_exists D x hI hMass f).choose_spec.1

private theorem insertVector_other (f : vacancyCoefficients I) (m : ℕ) (hm : m ≠ n) :
    x.F.wave m (P.insertVector D x hI hMass f) =ᵐ[volume] 0 :=
  (P.insertVector_exists D x hI hMass f).choose_spec.2 m hm

private theorem insertVector_norm (f : vacancyCoefficients I) :
    ‖P.insertVector D x hI hMass f‖ = ‖f‖ := by
  let hLp := P.shellRep_memLp D hI hMass f
  have hpair := vacancyFock_pairing x.F (P.insertVector_wave D x hI hMass f)
    (P.insertVector_wave D x hI hMass f) (P.insertVector_other D x hI hMass f)
  rw [vacancyScalarSector_L2 hLp hLp] at hpair
  have hnorm : ‖hLp.toLp (P.shellRep D f)‖ = ‖f‖ := by
    change ‖hLp.toLp (P.shellRep D f)‖ = ‖f.val‖
    rw [Lp.norm_toLp, Lp.norm_def, P.shellRep_norm D hI hMass f]
  have hsq := congrArg (RCLike.re (K := ℂ)) hpair
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, hnorm] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem vacancyCoefficientRep_add (f g : vacancyCoefficients I) :
    vacancyCoefficientRep (f + g) =ᵐ[volume] fun z => vacancyCoefficientRep f z + vacancyCoefficientRep g z := by
  have hadd : ((f + g).val : VacancyTotals → ℂ) =ᵐ[volume] fun z => f.val z + g.val z :=
    Lp.coeFn_add f.val g.val
  filter_upwards [vacancyCoefficientRep_ae (f + g), vacancyCoefficientRep_ae f, vacancyCoefficientRep_ae g, hadd]
    with z hfg hf hg h
  rw [hfg, h, hf, hg]

private theorem vacancyCoefficientRep_smul (a : ℂ) (f : vacancyCoefficients I) :
    vacancyCoefficientRep (a • f) =ᵐ[volume] fun z => a * vacancyCoefficientRep f z := by
  have hsmul : ((a • f).val : VacancyTotals → ℂ) =ᵐ[volume] fun z => a * f.val z :=
    Lp.coeFn_smul a f.val
  filter_upwards [vacancyCoefficientRep_ae (a • f), vacancyCoefficientRep_ae f, hsmul] with z haf hf h
  rw [haf, h, hf]

/-- The scalar vacancy embeds all square-integrable coefficients in the
specified physical strip and cone into the actual Fock space. -/
def insert : vacancyCoefficients I →ₗᵢ[ℂ] x.H.E where
  toFun := P.insertVector D x hI hMass
  norm_map' := P.insertVector_norm D x hI hMass
  map_add' f g := by
    apply fockWave_ext x.F
    intro m
    have hw := (fockCoordinates x.F).wave_add m
      (P.insertVector D x hI hMass f) (P.insertVector D x hI hMass g)
    simp only [fockCoordinates] at hw
    by_cases hm : m = n
    · subst m
      have hrep := (vacancyTotals_quasiMeasurePreserving D).ae
        (vacancyCoefficientRep_add f g)
      filter_upwards [hw, P.insertVector_wave D x hI hMass (f + g),
        P.insertVector_wave D x hI hMass f, P.insertVector_wave D x hI hMass g, hrep]
        with k hw hfg hf hg h
      change vacancyCoefficientRep (f + g) (vacancyTotals c k) =
        vacancyCoefficientRep f (vacancyTotals c k) + vacancyCoefficientRep g (vacancyTotals c k) at h
      rw [hw, hfg, Pi.add_apply, hf, hg]
      funext σ
      by_cases hσ : σ = vacancyScalarSpin n
      · simp [vacancyScalarSector, shellRep, vacancyCopyWave, hσ, h, mul_add]
      · simp [vacancyScalarSector, hσ]
    · filter_upwards [hw, P.insertVector_other D x hI hMass (f + g) m hm,
        P.insertVector_other D x hI hMass f m hm, P.insertVector_other D x hI hMass g m hm]
        with k hw hfg hf hg
      simp only [hw, hfg, Pi.add_apply, hf, hg, Pi.zero_apply, add_zero]
  map_smul' a f := by
    apply fockWave_ext x.F
    intro m
    have hw := (fockCoordinates x.F).wave_smul m a (P.insertVector D x hI hMass f)
    simp only [fockCoordinates] at hw
    by_cases hm : m = n
    · subst m
      have hrep := (vacancyTotals_quasiMeasurePreserving D).ae
        (vacancyCoefficientRep_smul a f)
      filter_upwards [hw, P.insertVector_wave D x hI hMass (a • f),
        P.insertVector_wave D x hI hMass f, hrep] with k hw haf hf h
      change vacancyCoefficientRep (a • f) (vacancyTotals c k) =
        a * vacancyCoefficientRep f (vacancyTotals c k) at h
      rw [RingHom.id_apply, hw, haf, Pi.smul_apply, hf]
      funext σ
      by_cases hσ : σ = vacancyScalarSpin n
      · simp [vacancyScalarSector, shellRep, vacancyCopyWave, hσ, h, smul_eq_mul, mul_left_comm]
      · simp [vacancyScalarSector, hσ]
    · filter_upwards [hw, P.insertVector_other D x hI hMass (a • f) m hm,
        P.insertVector_other D x hI hMass f m hm] with k hw haf hf
      simp only [RingHom.id_apply, hw, haf, Pi.smul_apply, hf, Pi.zero_apply, smul_zero]

/-- The inserted wave has the explicit coarea-normalized scalar component. -/
theorem insert_wave (f : vacancyCoefficients I) :
    x.F.wave n (P.insert D x hI hMass f) =ᵐ[volume]
      vacancyScalarSector (vacancyCopyWave D P.side P.mate (vacancyCoefficientRep f)) :=
  P.insertVector_wave D x hI hMass f

/-- All other occupations vanish. -/
theorem insert_other (f : vacancyCoefficients I) (m : ℕ) (hm : m ≠ n) :
    x.F.wave m (P.insert D x hI hMass f) =ᵐ[volume] 0 :=
  P.insertVector_other D x hI hMass f m hm

private theorem vacancyCoefficientRep_cut {A : Set VacancyTotals} (hA : MeasurableSet A)
    (f : vacancyCoefficients I) :
    vacancyCoefficientRep (vacancyCoefficientCut hA f) =ᵐ[volume]
      A.indicator (vacancyCoefficientRep f) := by
  filter_upwards [vacancyCoefficientRep_ae (vacancyCoefficientCut hA f),
    vacancyCoefficientCut_ae hA f, vacancyCoefficientRep_ae f] with z hcut h hf
  rw [hcut, h]
  by_cases hz : z ∈ A
  · simp [indicator_of_mem hz, hf]
  · simp [indicator_of_notMem hz]

/-- Intertwining for every measurable projection of the realized joint
charge, with the coefficient cut in the physical total coordinates. -/
theorem insert_intertwines {B : Set Four} (hB : MeasurableSet B)
    (f : vacancyCoefficients I) :
    P.insert D x hI hMass (vacancyCoefficientCut (vacancyChargeCoordinates_measurable c hB) f) =
      x.F.charge.P B (P.insert D x hI hMass f) := by
  let A := vacancyChargeCoordinates c ⁻¹' B
  let fcut := vacancyCoefficientCut (vacancyChargeCoordinates_measurable c hB) f
  apply fockWave_ext x.F
  intro m
  have hp := x.F.particles B hB m (P.insert D x hI hMass f)
  by_cases hm : m = n
  · subst m
    have hrep := (vacancyTotals_quasiMeasurePreserving D).ae
      (vacancyCoefficientRep_cut (vacancyChargeCoordinates_measurable c hB) f)
    filter_upwards [hp, P.insert_wave D x hI hMass fcut, P.insert_wave D x hI hMass f, hrep]
      with k hp hcut hw h
    change vacancyCoefficientRep fcut (vacancyTotals c k) =
      A.indicator (vacancyCoefficientRep f) (vacancyTotals c k) at h
    rw [hp, hcut, hw, ← vacancyChargeCoordinates_totals c k]
    change _ = if vacancyTotals c k ∈ A then _ else _
    by_cases hz : vacancyTotals c k ∈ A
    · rw [indicator_of_mem hz] at h
      rw [ite_eq_left hz]
      funext σ
      simp [vacancyScalarSector, vacancyCopyWave, h]
    · rw [indicator_of_notMem hz] at h
      rw [ite_eq_right hz]
      funext σ
      simp [vacancyScalarSector, vacancyCopyWave, h]
  · filter_upwards [hp, P.insert_other D x hI hMass fcut m hm, P.insert_other D x hI hMass f m hm]
      with k hp hcut hw
    rw [hcut, hp, hw]
    exact (ite_self _).symm

/-- The canonical read allows the shape and leg-margin checks to be made
only at shell points over the coefficient region. -/
theorem insert_patch_wave {Q : Patch n}
    (hQ : ∀ k ∈ P.side ∪ P.mate, vacancyTotals c k ∈ vacancyRegion I →
      shape k ∈ Q.shapes ∧ scalarLegs c k (fun _ => sc))
    (f : vacancyCoefficients I) : Q.wave x I (P.insert D x hI hMass f) := by
  filter_upwards [P.insert_wave D x hI hMass f] with k hk
  intro σ hσ
  rw [hk, vacancyScalarSector] at hσ
  have hs : σ = vacancyScalarSpin n := by
    by_contra hs
    exact hσ (ite_eq_right hs)
  subst σ
  rw [ite_eq_left rfl] at hσ
  obtain ⟨hs, hf⟩ := vacancyCopyWave_support hσ
  have hz : vacancyTotals c k ∈ vacancyRegion I := by
    by_contra hz
    exact hf (vacancyCoefficientRep_zero f _ hz)
  exact ⟨hz.1, hz.2, hQ k hs hz⟩

/-- Inserts supported on disjoint physical shell patches have orthogonal
ranges, including when their energy windows overlap. -/
theorem insert_orthogonal {Q : VacancyInsertSupport n} {J : Set ℝ}
    (hJ : MeasurableSet J) (hQ : Q.Mass D J)
    (hApart : Disjoint (P.side ∪ P.mate) (Q.side ∪ Q.mate))
    (f : vacancyCoefficients I) (g : vacancyCoefficients J) :
    ⟪P.insert D x hI hMass f, Q.insert D x hJ hQ g⟫_ℂ = 0 := by
  rw [vacancyFock_pairing x.F (P.insert_wave D x hI hMass f)
    (Q.insert_wave D x hJ hQ g) (Q.insert_other D x hJ hQ g)]
  exact vacancyCopyWave_pairing_zero hApart

/-- Different occupation numbers give orthogonal ranges. -/
theorem insert_orthogonal_count {m : ℕ} (Q : VacancyInsertSupport m)
    (D' : VacancyPhysicalDisintegration c m) {J : Set ℝ} (hJ : MeasurableSet J)
    (hQ : Q.Mass D' J) (hm : n ≠ m) (f : vacancyCoefficients I) (g : vacancyCoefficients J) :
    ⟪P.insert D x hI hMass f, Q.insert D' x hJ hQ g⟫_ℂ = 0 := by
  rw [vacancyFock_pairing x.F (P.insert_other D x hI hMass f m hm.symm)
    (Q.insert_wave D' x hJ hQ g) (Q.insert_other D' x hJ hQ g)]
  simp [sectorInner]

end VacancyInsertSupport

namespace VacancyOrbitFamily

variable {n : ℕ} (O : VacancyOrbitFamily n) (j : ℕ)

private def rotationIdentity : VacancyRotation :=
  ⟨LinearIsometryEquiv.refl ℝ Space3, LinearMap.det_id⟩

/-- Use the canonical orbit side and reflected mate as physical shell supports. -/
def insertSupport : VacancyInsertSupport n where
  side := shape ⁻¹' (O.patch j).side
  mate := shape ⁻¹' ((fun y : Shell n => -y) '' (O.patch j).side)
  sideMeasured := vacancyShape_measurable _ (O.patch j).measurable
  mateMeasured := vacancyShape_measurable _ (by
    obtain ⟨U, hU, h⟩ := O.mate_relativeOpen j
    rw [h]
    exact (normalizedShapeSpace_closed _).measurableSet.inter hU.measurableSet)
  sidePerm π k := by
    change shape (k ∘ π) ∈ (O.patch j).side ↔ shape k ∈ (O.patch j).side
    rw [vacancyShape_perm]
    exact O.invariant j rotationIdentity π (shape k)
  matePerm π k := by
    change shape (k ∘ π) ∈ (fun y : Shell n => -y) '' (O.patch j).side ↔
      shape k ∈ (fun y : Shell n => -y) '' (O.patch j).side
    rw [vacancyShape_perm]
    exact O.mate_invariant j rotationIdentity π (shape k)

theorem insertSupport_union :
    (O.insertSupport j).side ∪ (O.insertSupport j).mate = shape ⁻¹' (O.patch j).shapes :=
  rfl

theorem insertSupport_mass {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
    (c : Constants) (j : ℕ) (I : Set ℝ) :
    (O.insertSupport j).Mass (vacancyPhysicalDisintegration c m) I := by
  intro z hz
  have hcone : ‖z.2‖ < z.1 / 10 := hz.2
  have hfin := vacancyMovingFibre_univ_lt_top (n := m) c z
  exact ⟨vacancyMovingFibre_shape_pos c hcone (O.relativeOpen j) (O.nonempty j) (O.regular j),
    (measure_mono (subset_univ _)).trans_lt hfin,
    vacancyMovingFibre_shape_pos c hcone (O.mate_relativeOpen j) (O.mate_nonempty j) (O.mate_regular j),
    (measure_mono (subset_univ _)).trans_lt hfin⟩

/-- The insertion for a canonical orbit patch using the constructed physical
coarea kernel. The shape-side and mate masses are supplied by coarea. -/
def physicalInsert {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
    {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    vacancyCoefficients I →ₗᵢ[ℂ] x.H.E :=
  (O.insertSupport j).insert (vacancyPhysicalDisintegration c m) x hI
    (O.insertSupport_mass c j I)

theorem physicalInsert_wave {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
    {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (hlegs : ∀ k : Shell (m + 1), shape k ∈ (O.patch j).shapes →
      vacancyTotals c k ∈ vacancyRegion I → scalarLegs c k (fun _ => sc))
    (f : vacancyCoefficients I) : (O.patch j).wave x I (O.physicalInsert x j hI f) := by
  apply (O.insertSupport j).insert_patch_wave (vacancyPhysicalDisintegration c m) x hI
    (O.insertSupport_mass c j I) _ f
  intro k hk hz
  rw [O.insertSupport_union j] at hk
  exact ⟨hk, hlegs k hk hz⟩

theorem physicalInsert_other {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
    {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (f : vacancyCoefficients I) (l : ℕ) (hl : l ≠ m + 1) :
    x.F.wave l (O.physicalInsert x j hI f) =ᵐ[volume] 0 :=
  (O.insertSupport j).insert_other (vacancyPhysicalDisintegration c m) x hI
    (O.insertSupport_mass c j I) f l hl

theorem physicalInsert_intertwines {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
    {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    {B : Set Four} (hB : MeasurableSet B) (f : vacancyCoefficients I) :
    O.physicalInsert x j hI (vacancyCoefficientCut (vacancyChargeCoordinates_measurable c hB) f) =
      x.F.charge.P B (O.physicalInsert x j hI f) :=
  (O.insertSupport j).insert_intertwines (vacancyPhysicalDisintegration c m) x hI
    (O.insertSupport_mass c j I) hB f

theorem physicalInsert_orthogonal {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
    {c : Constants} (x : Realized c) {j l : ℕ} (hjl : j ≠ l)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (f : vacancyCoefficients I) (g : vacancyCoefficients J) :
    ⟪O.physicalInsert x j hI f, O.physicalInsert x l hJ g⟫_ℂ = 0 := by
  apply (O.insertSupport j).insert_orthogonal (vacancyPhysicalDisintegration c m) x hI
    (O.insertSupport_mass c j I) hJ (O.insertSupport_mass c l J) _ f g
  rw [O.insertSupport_union j, O.insertSupport_union l]
  exact (O.apart hjl).preimage shape

end VacancyOrbitFamily

/-! This is the scalar Lebesgue coefficient embedding. Installation on a
source spectral bin also requires the fibre identification with its complete
rotation-type multiplicities, and estimates for the occupied graph in both
directions. The canonical read retains the physical moving leg margin. -/

end QG.Scalar.Binding
