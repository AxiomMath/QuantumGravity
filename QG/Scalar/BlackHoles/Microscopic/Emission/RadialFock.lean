import QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertion

/-! Realization of the normalized polygon wave in the actual scalar
Fock sector, with exact physical spectral cuts and mate. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped ENNReal InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Microscopic.RadialInsertion

open private halfDensity_wave from QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertion
open private vacancyShape_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
open private vacancyNearEqual_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyLegMargin

variable {c : Constants} {n : ℕ} {I : Set ℝ}

/-- A normalized profile on the half-open unit strips used by the
physical vacancy banks. Each shape slot may use this same profile. -/
def unitStripProfile (n : ℕ) (D : ℝ) :
    EmissionProfile.Profile n (Set.Ico D (D + 1)) where
  piece := fun _ => 0
  partition := measurable_const
  radial _ _ := (Set.Ico D (D + 1)).indicator (fun _ => 1)
  measurable _ := by
    have h : Measurable ((Set.Ico D (D + 1)).indicator (fun _ : ℝ => (1 : ℂ))) :=
      measurable_const.indicator measurableSet_Ico
    exact h.comp (measurable_snd : Measurable (Prod.snd : Space3 × ℝ → ℝ))
  support _ _ _ hd := indicator_of_notMem hd _
  unit _ _ := by
    have h : (fun d => ‖(Set.Ico D (D + 1)).indicator (fun _ => (1 : ℂ)) d‖ ^ 2) =
        (Set.Ico D (D + 1)).indicator (fun _ => (1 : ℝ)) := by
      funext d
      by_cases hd : d ∈ Set.Ico D (D + 1) <;> simp [indicator_of_mem, indicator_of_notMem, hd]
    rw [h, integral_indicator measurableSet_Ico, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ico]
    simp

private theorem vector_exists (x : Realized c) (hn : n + 1 = 5 ∨ n + 1 = 6)
    (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n}
    (ha : Measurable a) (hS : Supported I a) (hL : MemLp a 2 (coefficientMeasure c n))
    (hP : ∀ (π : Equiv.Perm (Fin (n + 1))) y, P.piece (y ∘ π) = P.piece y)
    (hperm : ∀ (π : Equiv.Perm (Fin (n + 1))) p y, a (p, y ∘ π) = a (p, y)) :
    ∃ v : x.H.E, x.F.wave (n + 1) v =ᵐ[volume] vacancyScalarSector (wave c P a) ∧
      ∀ m, m ≠ n + 1 → x.F.wave m v =ᵐ[volume] 0 :=
  vacancyFock_singleSector x.F
    (vacancyScalarSector_valid (wave_memLp hn P ha hS hL) (wave_perm P a hP hperm))

variable (x : Realized c) (hn : n + 1 = 5 ∨ n + 1 = 6)
variable (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n}
variable (ha : Measurable a) (hS : Supported I a) (hL : MemLp a 2 (coefficientMeasure c n))
variable (hP : ∀ (π : Equiv.Perm (Fin (n + 1))) y, P.piece (y ∘ π) = P.piece y)
variable (hperm : ∀ (π : Equiv.Perm (Fin (n + 1))) p y, a (p, y ∘ π) = a (p, y))

/-- The actual Fock vector determined by a full-shape coefficient. -/
def insert : x.H.E := (vector_exists x hn P ha hS hL hP hperm).choose

theorem insert_wave :
    x.F.wave (n + 1) (insert x hn P ha hS hL hP hperm) =ᵐ[volume]
      vacancyScalarSector (wave c P a) :=
  (vector_exists x hn P ha hS hL hP hperm).choose_spec.1

theorem insert_other (m : ℕ) (hm : m ≠ n + 1) :
    x.F.wave m (insert x hn P ha hS hL hP hperm) =ᵐ[volume] 0 :=
  (vector_exists x hn P ha hS hL hP hperm).choose_spec.2 m hm

theorem insert_norm :
    ‖insert x hn P ha hS hL hP hperm‖ = ‖hL.toLp a‖ := by
  let hw := wave_memLp hn P ha hS hL
  have h := vacancyFock_pairing x.F
    (insert_wave x hn P ha hS hL hP hperm) (insert_wave x hn P ha hS hL hP hperm)
    (insert_other x hn P ha hS hL hP hperm)
  rw [vacancyScalarSector_L2 hw hw] at h
  have hsq := congrArg (RCLike.re (K := ℂ)) h
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, Lp.norm_toLp,
    wave_eLpNorm hn P ha hS] at hsq
  rw [Lp.norm_toLp]
  exact (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp hsq

theorem insert_reads : P.reads x (insert x hn P ha hS hL hP hperm) := by
  refine ⟨fun p y => a (p, y), ha, ?_⟩
  filter_upwards [insert_wave x hn P ha hS hL hP hperm,
    halfDensity_wave (c := c) (by omega : 0 < n) P hS] with k hk h
  rw [hk]
  change (EmissionProfile.halfDensity c k : ℂ) *
    vacancyScalarSector _ k (vacancyScalarSpin (n + 1)) = _
  simpa only [vacancyScalarSector, ite_true, vacancyTotals] using h

/-- A coefficient supported on one canonical patch has the actual
spectral strip, shape and scalar leg read of that patch. -/
theorem insert_patch {Q : Patch (n + 1)}
    (hQ : ∀ p y, a (p, y) ≠ 0 → y ∈ Q.shapes) :
    Q.wave x I (insert x hn P ha hS hL hP hperm) := by
  filter_upwards [insert_wave x hn P ha hS hL hP hperm] with k hk
  intro σ hw
  rw [hk] at hw
  have hσ : σ = vacancyScalarSpin (n + 1) := by
    by_contra h
    exact hw (ite_eq_right h)
  subst σ
  let z := vacancyTotals c k
  let y := BindingRanges.shape k
  have hW : wave c P a k ≠ 0 := by simpa only [vacancyScalarSector, ite_true] using hw
  have hA : a (z.2, y) ≠ 0 := by
    intro hz
    exact hW (by simp only [wave, show a ((vacancyTotals c k).2, BindingRanges.shape k) = 0 from hz, mul_zero])
  have hI : z.1 ∈ I := by
    by_contra hz
    have h0 := P.support (P.piece y) z.2 z.1 hz
    apply hW
    change (inverseHalfDensity c k : ℂ) * (P.radial (P.piece y) z.2 z.1 * a (z.2, y)) = 0
    rw [h0, zero_mul, mul_zero]
  obtain ⟨hnear, hc⟩ := hS z.2 y hA
  have hshape := hQ z.2 y hA
  exact ⟨hI, hc _ hI, hshape,
    vacancyNearEqual_scalarLegs hn c k (patch_normalized hshape) hnear (hc _ hI)⟩

/-- A charge projection on the realized vector acts on the radial wave
by the literal physical four-charge indicator. -/
theorem insert_particles {B : Set Four} (hB : MeasurableSet B) :
    x.F.wave (n + 1) (x.F.charge.P B (insert x hn P ha hS hL hP hperm)) =ᵐ[volume]
      vacancyScalarSector (fun k =>
        if vacancyChargeCoordinates c (vacancyTotals c k) ∈ B then wave c P a k else 0) := by
  filter_upwards [x.F.particles B hB (n + 1) (insert x hn P ha hS hL hP hperm),
    insert_wave x hn P ha hS hL hP hperm] with k hp hw
  rw [hp, hw, ← vacancyChargeCoordinates_totals c k]
  funext σ
  by_cases h : vacancyChargeCoordinates c (vacancyTotals c k) ∈ B
  · simp only [h, ite_true, vacancyScalarSector]
  · simp only [h, ite_false, vacancyScalarSector, ite_self, Pi.zero_apply]

theorem insert_sign :
    x.θ.boundary.symmetry.sign (insert x hn P ha hS hL hP hperm) =
      ((-1 : ℂ) ^ (n + 1)) • insert x hn P ha hS hL hP hperm :=
  vacancyFock_sign_singleScalar x.F x.θ.boundary.symmetry
    (insert_wave x hn P ha hS hL hP hperm) (insert_other x hn P ha hS hL hP hperm)

/-- Reflection sends a profile to the same radial strip with reversed
momentum and oriented shape, and conjugates the radial amplitude. -/
def reflectedProfile (P : EmissionProfile.Profile (n + 1) I) :
    EmissionProfile.Profile (n + 1) I where
  piece y := P.piece (-y)
  partition := P.partition.comp measurable_neg
  radial j p d := conj (P.radial j (-p) d)
  measurable j := Complex.continuous_conj.measurable.comp
    ((P.measurable j).comp (measurable_fst.neg.prodMk measurable_snd))
  support j p d hd := by simp only [P.support j (-p) d hd, map_zero]
  unit j p := by simpa only [Complex.norm_conj] using P.unit j (-p)

/-- Conjugate reflection on the coefficient without an energy argument. -/
def reflectedCoefficient (a : Coefficient n) : Coefficient n :=
  fun v => conj (a (-v.1, -v.2))

theorem reflectedCoefficient_measurable (ha : Measurable a) :
    Measurable (reflectedCoefficient a) :=
  Complex.continuous_conj.measurable.comp (ha.comp (measurable_fst.neg.prodMk measurable_snd.neg))

theorem reflectedCoefficient_supported (hS : Supported I a) :
    Supported I (reflectedCoefficient a) := by
  intro p y h
  have ha0 : a (-p, -y) ≠ 0 := fun hz => h (by simp [reflectedCoefficient, hz])
  obtain ⟨hshape, hp⟩ := hS (-p) (-y) ha0
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using vacancyNearEqual_neg hshape
  · simpa only [norm_neg] using hp

theorem wave_reflected (k : Shell (n + 1)) :
    wave c (reflectedProfile P) (reflectedCoefficient a) k = conj (wave c P a (-k)) := by
  simp only [wave, reflectedProfile, reflectedCoefficient, inverseHalfDensity_neg,
    vacancyShape_neg, vacancyTotals_neg, vacancyReflectTotals, map_mul, Complex.conj_ofReal]

/-- The physical antiunitary on the inserted vector has exactly the
conjugate-reflected polygon wave. -/
theorem insert_mate_wave :
    x.F.wave (n + 1) (x.θ.boundary.symmetry.mate (insert x hn P ha hS hL hP hperm)) =ᵐ[volume]
      vacancyScalarSector (wave c (reflectedProfile P) (reflectedCoefficient a)) := by
  have h := vacancyFock_wave_mate x.F x.θ.boundary.symmetry (insert x hn P ha hS hL hP hperm) (n + 1)
  have h' := QG.Boson.mateSector_congr (insert_wave x hn P ha hS hL hP hperm)
  filter_upwards [h.trans h'] with k hk
  rw [hk]
  funext σ
  by_cases hσ : σ = vacancyScalarSpin (n + 1)
  · simp only [QG.Boson.mateSector, vacancyScalarSector, hσ, ite_true, wave_reflected]
  · simp only [QG.Boson.mateSector, vacancyScalarSector, hσ, ite_false, map_zero]

theorem insert_mate_reads :
    (reflectedProfile P).reads x (x.θ.boundary.symmetry.mate (insert x hn P ha hS hL hP hperm)) := by
  refine ⟨fun p y => reflectedCoefficient a (p, y), reflectedCoefficient_measurable ha, ?_⟩
  filter_upwards [insert_mate_wave x hn P ha hS hL hP hperm,
    halfDensity_wave (c := c) (by omega : 0 < n) (reflectedProfile P)
      (reflectedCoefficient_supported hS)] with k hk h
  rw [hk]
  change (EmissionProfile.halfDensity c k : ℂ) *
    vacancyScalarSector _ k (vacancyScalarSpin (n + 1)) = _
  simpa only [vacancyScalarSector, ite_true, vacancyTotals] using h

end QG.Scalar.Microscopic.RadialInsertion
