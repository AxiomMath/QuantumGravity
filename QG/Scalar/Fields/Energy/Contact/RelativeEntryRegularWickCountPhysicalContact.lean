import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

/-! The translated Fock blocks supply the outer annihilation rows of the
count-inserted contact form. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Oscillator

open private countSpatial countSpatial_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private countSingleVector countSingleVector_norm_sq countAnnihilationVector
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

variable {H : Hilbert} (S : Sectors H)

private def countOuterRow (n : ℕ) {f : Amp} (hf : Amplitude f) (v : H.E) (b : Space3) : H.E :=
  relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b) v

private theorem countOuterRow_continuous {hbar : ℝ} (hh : hbar ≠ 0) (n : ℕ)
    {f : Amp} (hf : Amplitude f) (v : H.E) : Continuous (countOuterRow S n hf v) := by
  have he : countOuterRow S n hf v =
      fun b => countSpatial S hbar b (relativeEntry_countAnnihilation S n
        (relativeEntry_countProbe_memLp hf 0) (countSpatial S hbar (-b) v)) :=
    funext (relativeEntry_countAnnihilation_spatial S hh n hf v)
  rw [he]
  exact relativeEntry_countSpatial_conjugation_continuous S hbar _ v

/-- An outer translated annihilation row is square integrable in the
translation parameter with the full physical input sector mass on the
right. The bound has the `n+1` factor for the input occupation. -/
theorem relativeEntry_countPhysicalRow_sq {hbar : ℝ} (hh : hbar ≠ 0) (n : ℕ)
    {f : Amp} (hf : Amplitude f) {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) (v : H.E) :
    let A := countOuterRow S n hf v
    MemLp A 2 (volume : Measure Space3) ∧
      (∫ b, ‖A b‖^2) ≤ (Fintype.card (Spins 1) : ℝ) *
        ((2 * Real.pi)^3 * M^2) * ((n+1 : ℝ) * (sectorInner (S.wave (1+n) v) (S.wave (1+n) v)).re) := by
  let A := countOuterRow S n hf v
  let F (p : Modes n × Space3) := ∑ i : Spins 1,
    regularRemovedFourier (fun k => conj (f k (i 0)) * raw (S.wave (1+n) v) ((fun _ => k), i) p.1) p.2
  have h := relativeEntry_countContact_fock_sector (S.valid (1+n) v) MeasurableSet.univ hf hSup
  simp only [Set.indicator_univ] at h
  have hi : Integrable (fun p => ‖F p‖ ^ 2) ((dm n).prod volume) :=
    h.1.integrable_norm_pow (by decide)
  have he (b : Space3) : ‖A b‖^2 = ∫ x, ‖F (x,b)‖^2 ∂dm n := by
    change ‖countSingleVector S (relativeEntry_countContract_valid (S.valid (1+n) v)
      (relativeEntry_countProbe_memLp hf b))‖^2 = _
    rw [countSingleVector_norm_sq, ← sector_integral_sq
      (relativeEntry_countContract_valid (S.valid (1+n) v) (relativeEntry_countProbe_memLp hf b))]
    apply integral_congr_ae
    have hw := relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf b) v
    have hd := relativeEntry_countAnnihilation_translated S n hf v b
    have hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := (Measure.count : Measure (Spins n)))
    filter_upwards [hp.ae hw, hp.ae hd] with x hx hdx
    rw [← congrFun hx x.2, hdx x.2]
  have hnorm : Integrable (fun b => ‖A b‖^2) := by
    simpa only [he] using hi.integral_prod_right
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (countOuterRow_continuous S hh n hf v).aestronglyMeasurable).mpr hnorm, ?_⟩
  change (∫ b, ‖A b‖^2) ≤ _
  rw [funext he, ← integral_prod_symm _ hi]
  exact h.2

private def countMiddleTranslate (hbar : ℝ) (M : Op H) (b : Space3) : Op H :=
  (unitaryOp (countSpatial S hbar b)).comp
    (M.comp (unitaryOp (countSpatial S hbar (-b))))

private theorem countMiddleTranslate_norm (hbar : ℝ) (M : Op H) (b : Space3) :
    ‖countMiddleTranslate S hbar M b‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [countMiddleTranslate, ContinuousLinearMap.comp_apply, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map] using
      M.le_opNorm (countSpatial S hbar (-b) v)

/-- With the translated middle creator, the two physical outer annihilator
rows give an integrable contact pairing. The occupation cap controls only
the middle factor. -/
theorem relativeEntry_countPhysical_contact {hbar : ℝ} (hh : hbar ≠ 0) {d : ℕ}
    (T : Columns H (Occupation d)) (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {Mf Mg : ℝ} (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ Mf)
    (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ Mg) (u v : H.E) :
    let l := countOuterRow S n hf u
    let r := countOuterRow S m hg v
    let P := countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j F)
    Integrable (fun b => ⟪l b, P b (r b)⟫_ℂ) ∧
      ‖∫ b, ⟪l b, P b (r b)⟫_ℂ‖ ≤ Real.sqrt ((cap : ℝ)+1) *
        Real.sqrt (∫ b, ‖l b‖^2) * Real.sqrt (∫ b, ‖r b‖^2) := by
  intro l r P
  have hr := countOuterRow_continuous S hh m hg v
  have hPr : Continuous fun b => P b (r b) :=
    countUnitary_continuous_apply (countSpatial_continuous S hbar)
      ((relativeEntry_countMiddle T cap j F).continuous.comp
        (countUnitary_continuous_apply
          (fun z => (countSpatial_continuous S hbar z).comp continuous_neg) hr))
  exact relativeEntry_countContact_pairing (Real.sqrt_nonneg _)
    (relativeEntry_countPhysicalRow_sq S hh n hf hMf u).1
    (relativeEntry_countPhysicalRow_sq S hh m hg hMg v).1
    (ae_of_all _ fun b => (countMiddleTranslate_norm S hbar _ b).trans
      (relativeEntry_countMiddle_norm T cap j F hF)) hPr.aestronglyMeasurable

end QG.Scalar.Fields
