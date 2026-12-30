import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameCoefficientMeasure
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! Actual Fock vectors with joint totals and orientation coefficients. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators ENNReal InnerProductSpace Classical

namespace QG.Scalar.Binding

open private vacancyScalarSector_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private fockCoordinates fockWave_ext from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
open private vacancyFrameWave_add vacancyFrameWave_smul from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameCoefficientMeasure

/-- The full joint coefficient space over the allowed totals, with arbitrary angular dependence. -/
abbrev VacancyFrameL2 (I : Set ℝ) := Lp ℂ 2 (vacancyFrameReference I)

/-- The orthogonal cut by a measurable set of physical energy and momentum. -/
def vacancyFrameCoefficientCut {I : Set ℝ} {A : Set VacancyTotals} (hA : MeasurableSet A)
    (f : VacancyFrameL2 I) : VacancyFrameL2 I :=
  ((Lp.memLp f).indicator (measurable_fst hA).nullMeasurableSet).toLp ((Prod.fst ⁻¹' A).indicator f)

theorem vacancyFrameCoefficientCut_ae {I : Set ℝ} {A : Set VacancyTotals} (hA : MeasurableSet A)
    (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientCut hA f =ᵐ[vacancyFrameReference I] (Prod.fst ⁻¹' A).indicator f :=
  MemLp.coeFn_toLp _

private theorem vacancyFrameSide_properties {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate) :
    MeasurableSet S ∧ S ⊆ vacancyPhysicalFrameCarrier m ∧
      (∀ (π : Equiv.Perm (Fin (m + 2))) (k : Shell (m + 2)), k ∘ π ∈ S ↔ k ∈ S) := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  have hF := F.insertSupport_framed j
  rcases hside with hs | ht
  · exact ⟨hs ▸ P.sideMeasured, hs ▸ subset_union_left.trans hF, hs ▸ P.sidePerm⟩
  · exact ⟨ht ▸ P.mateMeasured, ht ▸ subset_union_right.trans hF, ht ▸ P.matePerm⟩

namespace VacancyFrameFamily

variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
variable {c : Constants} (x : Realized c) {I : Set ℝ} (hI : MeasurableSet I)
variable {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
variable (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
  S = (F.toVacancyOrbitFamily.insertSupport j).mate)

include hI hb hside in
private theorem frameVector_exists (f : VacancyFrameL2 I) :
    ∃ v : x.H.E, x.F.wave (m + 2) v =ᵐ[volume] vacancyScalarSector (vacancyFrameWave c I S f) ∧
      ∀ n, n ≠ m + 2 → x.F.wave n v =ᵐ[volume] 0 := by
  obtain ⟨hS, hF, hP⟩ := vacancyFrameSide_properties F j hside
  have hLp := vacancyFrameWave_memLp c hI hb hS (F.frameJoint_mutualAC j c hI hside) (Lp.memLp f)
  exact vacancyFock_singleSector x.F
    (vacancyScalarSector_valid hLp (vacancyFrameWave_perm c I hF hP f))

include hI hb hside in
private def frameVector (f : VacancyFrameL2 I) : x.H.E :=
  (F.frameVector_exists j x hI hb hside f).choose

private theorem frameVector_wave (f : VacancyFrameL2 I) :
    x.F.wave (m + 2) (F.frameVector j x hI hb hside f) =ᵐ[volume]
      vacancyScalarSector (vacancyFrameWave c I S f) :=
  (F.frameVector_exists j x hI hb hside f).choose_spec.1

private theorem frameVector_other (f : VacancyFrameL2 I) (n : ℕ) (hn : n ≠ m + 2) :
    x.F.wave n (F.frameVector j x hI hb hside f) =ᵐ[volume] 0 :=
  (F.frameVector_exists j x hI hb hside f).choose_spec.2 n hn

private theorem frameVector_norm (f : VacancyFrameL2 I) :
    ‖F.frameVector j x hI hb hside f‖ = ‖f‖ := by
  have hS := (vacancyFrameSide_properties F j hside).1
  have hAC := F.frameJoint_mutualAC j c hI hside
  let hLp := vacancyFrameWave_memLp c hI hb hS hAC (Lp.memLp f)
  have hpair := vacancyFock_pairing x.F (F.frameVector_wave j x hI hb hside f)
    (F.frameVector_wave j x hI hb hside f) (F.frameVector_other j x hI hb hside f)
  rw [vacancyScalarSector_L2 hLp hLp] at hpair
  have hnorm : ‖hLp.toLp (vacancyFrameWave c I S f)‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, vacancyFrameWave_eLpNorm c hI hb hS hAC (Lp.aestronglyMeasurable f)]
  have hsq := congrArg (RCLike.re (K := ℂ)) hpair
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, hnorm] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Insert arbitrary joint coefficients on either one of the two framed sides into the actual Fock sector. -/
def frameFockInsert : VacancyFrameL2 I →ₗᵢ[ℂ] x.H.E where
  toFun := F.frameVector j x hI hb hside
  norm_map' := F.frameVector_norm j x hI hb hside
  map_add' f g := by
    have hS := (vacancyFrameSide_properties F j hside).1
    have hAC := F.frameJoint_mutualAC j c hI hside
    apply fockWave_ext x.F
    intro n
    have hw := (fockCoordinates x.F).wave_add n
      (F.frameVector j x hI hb hside f) (F.frameVector j x hI hb hside g)
    simp only [fockCoordinates] at hw
    by_cases hn : n = m + 2
    · subst n
      have hrep := vacancyFrameWave_congr_ae c hI hS hAC.1 (Lp.coeFn_add f g)
      rw [vacancyFrameWave_add] at hrep
      filter_upwards [hw, F.frameVector_wave j x hI hb hside (f + g),
        F.frameVector_wave j x hI hb hside f, F.frameVector_wave j x hI hb hside g, hrep]
        with k hw hfg hf hg h
      rw [hw, hfg, Pi.add_apply, hf, hg]
      funext σ
      simp only [vacancyScalarSector, Pi.add_apply] at h ⊢
      split <;> simp_all
    · filter_upwards [hw, F.frameVector_other j x hI hb hside (f + g) n hn,
        F.frameVector_other j x hI hb hside f n hn, F.frameVector_other j x hI hb hside g n hn]
        with k hw hfg hf hg
      simp only [hw, hfg, Pi.add_apply, hf, hg, Pi.zero_apply, add_zero]
  map_smul' a f := by
    have hS := (vacancyFrameSide_properties F j hside).1
    have hAC := F.frameJoint_mutualAC j c hI hside
    apply fockWave_ext x.F
    intro n
    have hw := (fockCoordinates x.F).wave_smul n a (F.frameVector j x hI hb hside f)
    simp only [fockCoordinates] at hw
    by_cases hn : n = m + 2
    · subst n
      have hrep := vacancyFrameWave_congr_ae c hI hS hAC.1 (Lp.coeFn_smul a f)
      rw [vacancyFrameWave_smul] at hrep
      filter_upwards [hw, F.frameVector_wave j x hI hb hside (a • f),
        F.frameVector_wave j x hI hb hside f, hrep] with k hw haf hf h
      rw [RingHom.id_apply, hw, haf, Pi.smul_apply, hf]
      funext σ
      simp only [vacancyScalarSector, Pi.smul_apply] at h ⊢
      split <;> simp_all
    · filter_upwards [hw, F.frameVector_other j x hI hb hside (a • f) n hn,
        F.frameVector_other j x hI hb hside f n hn] with k hw haf hf
      simp only [RingHom.id_apply, hw, haf, Pi.smul_apply, hf, Pi.zero_apply, smul_zero]

theorem frameFockInsert_wave (f : VacancyFrameL2 I) :
    x.F.wave (m + 2) (F.frameFockInsert j x hI hb hside f) =ᵐ[volume]
      vacancyScalarSector (vacancyFrameWave c I S f) :=
  F.frameVector_wave j x hI hb hside f

theorem frameFockInsert_other (f : VacancyFrameL2 I) (n : ℕ) (hn : n ≠ m + 2) :
    x.F.wave n (F.frameFockInsert j x hI hb hside f) =ᵐ[volume] 0 :=
  F.frameVector_other j x hI hb hside f n hn

/-- Exact intertwining of every realized joint charge cut, in the correct physical units. -/
theorem frameFockInsert_intertwines {B : Set Four} (hB : MeasurableSet B) (f : VacancyFrameL2 I) :
    F.frameFockInsert j x hI hb hside
        (vacancyFrameCoefficientCut (vacancyChargeCoordinates_measurable c hB) f) =
      x.F.charge.P B (F.frameFockInsert j x hI hb hside f) := by
  let A := vacancyChargeCoordinates c ⁻¹' B
  let cut := vacancyFrameCoefficientCut (vacancyChargeCoordinates_measurable c hB) f
  have hS := (vacancyFrameSide_properties F j hside).1
  have hAC := F.frameJoint_mutualAC j c hI hside
  have hcut := vacancyFrameWave_congr_ae c hI hS hAC.1
    (vacancyFrameCoefficientCut_ae (vacancyChargeCoordinates_measurable c hB) f)
  rw [vacancyFrameWave_cut] at hcut
  apply fockWave_ext x.F
  intro n
  have hp := x.F.particles B hB n (F.frameFockInsert j x hI hb hside f)
  by_cases hn : n = m + 2
  · subst n
    filter_upwards [hp, F.frameFockInsert_wave j x hI hb hside cut, F.frameFockInsert_wave j x hI hb hside f, hcut]
      with k hp hg hf h
    rw [hp, hg, hf, ← vacancyChargeCoordinates_totals c k]
    change _ = if vacancyTotals c k ∈ A then _ else _
    change vacancyFrameWave c I S cut k =
      (vacancyTotals c ⁻¹' A).indicator (vacancyFrameWave c I S f) k at h
    by_cases hk : vacancyTotals c k ∈ A
    · rw [ite_eq_left hk]
      rw [indicator_of_mem (show k ∈ vacancyTotals c ⁻¹' A from hk)] at h
      funext σ
      simp only [vacancyScalarSector, h]
    · rw [ite_eq_right hk]
      rw [indicator_of_notMem (show k ∉ vacancyTotals c ⁻¹' A from hk)] at h
      funext σ
      simp only [vacancyScalarSector, h, ite_self, Pi.zero_apply]
  · filter_upwards [hp, F.frameFockInsert_other j x hI hb hside cut n hn,
      F.frameFockInsert_other j x hI hb hside f n hn] with k hp hg hf
    rw [hg, hp, hf]
    exact (ite_self _).symm

/-- Orthogonality of arbitrary joint coefficients placed on the two disjoint framed sides. -/
theorem frameFockInsert_side_mate_orthogonal (f g : VacancyFrameL2 I) :
    ⟪F.frameFockInsert j x hI hb
        (Or.inl rfl : (F.toVacancyOrbitFamily.insertSupport j).side =
          (F.toVacancyOrbitFamily.insertSupport j).side ∨ _) f,
      F.frameFockInsert j x hI hb
        (Or.inr rfl : (F.toVacancyOrbitFamily.insertSupport j).mate = _ ∨
          (F.toVacancyOrbitFamily.insertSupport j).mate =
            (F.toVacancyOrbitFamily.insertSupport j).mate) g⟫_ℂ = 0 := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  have hside' : P.side = P.side ∨ P.side = P.mate := Or.inl rfl
  have hmate' : P.mate = P.side ∨ P.mate = P.mate := Or.inr rfl
  rw [vacancyFock_pairing x.F (F.frameFockInsert_wave j x hI hb hside' f)
    (F.frameFockInsert_wave j x hI hb hmate' g) (F.frameFockInsert_other j x hI hb hmate' g),
    vacancyScalarSector_pairing]
  have hzero (k : Shell (m + 2)) :
      star (vacancyFrameWave c I P.side f k) * vacancyFrameWave c I P.mate g k = 0 := by
    by_cases hs : k ∈ vacancyFrameStrip c I P.side
    · have ht : k ∉ vacancyFrameStrip c I P.mate := by
        intro hk
        exact Set.disjoint_left.mp (F.patch j).opposite hs.2 hk.2
      rw [show vacancyFrameWave c I P.mate g k = 0 from indicator_of_notMem ht _, mul_zero]
    · rw [show vacancyFrameWave c I P.side f k = 0 from indicator_of_notMem hs _, star_zero, zero_mul]
  simp only [hzero, integral_zero]

/-- Both sides satisfy the canonical shape and leg-margin read on five and six particles. -/
theorem frameFockInsert_patch_wave (hm : m + 2 = 5 ∨ m + 2 = 6) (f : VacancyFrameL2 I) :
    (F.patch j).wave x I (F.frameFockInsert j x hI hb hside f) := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  have hSub : S ⊆ P.side ∪ P.mate :=
    hside.elim (fun h => h ▸ subset_union_left) (fun h => h ▸ subset_union_right)
  filter_upwards [F.frameFockInsert_wave j x hI hb hside f] with k hw
  intro σ hσ
  rw [hw] at hσ
  change (if σ = (fun _ => sc) then vacancyFrameWave c I S f k else 0) ≠ 0 at hσ
  by_cases hsc : σ = (fun _ => sc)
  · subst σ
    rw [ite_eq_left rfl] at hσ
    have hk : k ∈ vacancyFrameStrip c I S := by
      by_contra h
      apply hσ
      exact indicator_of_notMem h _
    have hs : shape k ∈ (F.patch j).shapes :=
      show k ∈ P.side ∪ P.mate from hSub hk.2
    exact ⟨hk.1.1, hk.1.2, hs,
      vacancyNearEqual_scalarLegs hm c k (patch_normalized hs) (F.nearEqual j _ hs) hk.1.2⟩
  · exact (hσ (ite_eq_right hsc)).elim

/-- The physical scalar sign is the parity of the occupied all-scalar sector. -/
theorem frameFockInsert_sign (f : VacancyFrameL2 I) :
    x.θ.boundary.symmetry.sign (F.frameFockInsert j x hI hb hside f) =
      ((-1 : ℂ) ^ (m + 2)) • F.frameFockInsert j x hI hb hside f :=
  vacancyFock_sign_singleScalar x.F x.θ.boundary.symmetry
    (F.frameFockInsert_wave j x hI hb hside f) (F.frameFockInsert_other j x hI hb hside f)

end VacancyFrameFamily

theorem vacancyFrameFockFive_reads {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell 5)}
    (hside : S = (vacancyFrameFive.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (vacancyFrameFive.toVacancyOrbitFamily.insertSupport j).mate) (f : VacancyFrameL2 I) :
    (vacancyFramePatch x I j).reads (vacancyFrameFive.frameFockInsert j x hI hb hside f) := by
  refine ⟨fun n hn _ => vacancyFrameFive.frameFockInsert_other j x hI hb hside f n hn,
    vacancyFrameFive.frameFockInsert_patch_wave j x hI hb hside (Or.inl rfl) f, ?_⟩
  filter_upwards [vacancyFrameFive.frameFockInsert_other j x hI hb hside f 6 (by decide)] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

theorem vacancyFrameFockSix_reads {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell 6)}
    (hside : S = (vacancyFrameSix.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (vacancyFrameSix.toVacancyOrbitFamily.insertSupport j).mate) (f : VacancyFrameL2 I) :
    (vacancyFramePatch x I j).reads (vacancyFrameSix.frameFockInsert j x hI hb hside f) := by
  refine ⟨fun n _ hn => vacancyFrameSix.frameFockInsert_other j x hI hb hside f n hn,
    ?_, vacancyFrameSix.frameFockInsert_patch_wave j x hI hb hside (Or.inr rfl) f⟩
  filter_upwards [vacancyFrameSix.frameFockInsert_other j x hI hb hside f 5 (by decide)] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

end QG.Scalar.Binding
