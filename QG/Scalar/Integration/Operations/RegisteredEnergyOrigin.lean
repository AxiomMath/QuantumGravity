import QG.Scalar.Geometry.Normalization.RawOperatingRows
import QG.Scalar.Fields.Operators.LabelDual
import QG.Boson.Supply

/-! An exact measured row for both physical prescriptions. Use the
actual displaced stock and the single atom at the spectral origin,
with the target computed before either identification is chosen. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEnergyOrigin

open ScalarModel Witness Recognition Boson
open QG.Scalar.Geometry (rawCutStock cutEnergyRow RawCalibrationRow)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Bounded commuting labels include a genuine unit displacement.
Otherwise the dense annular span would be the vacuum line. -/
theorem exists_unit (c : Constants) :
    ∃ z : Label, BoundedLabel c.hbar z ∧ normAmp (amplitude c.hbar z) = 1 := by
  have h : ∃ z : Label, BoundedLabel c.hbar z ∧ normAmp (amplitude c.hbar z) ≠ 0 := by
    by_contra! h
    let S := completedSectors
    have hSpan : S.annularSpan c.hbar ≤ ℂ ∙ S.vac := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      have ha := amplitude_valid c.quantum z
      have he : ampLp (amplitude c.hbar z) = 0 :=
        norm_eq_zero.mp ((ampLp_norm ha).trans (h z hz))
      have he' := frameRep_ampLp ha
      rw [he] at he'
      change S.expVec (amplitude c.hbar z) ∈ ℂ ∙ S.vac
      rw [S.expVec_congr ha zero_amplitude (he'.symm.trans realFrame_rep_zero)]
      exact Submodule.mem_span_singleton_self _
    have hv : S.M (whiteBasis 0) S.vac ∈ ℂ ∙ S.vac :=
      closure_minimal hSpan (ℂ ∙ S.vac).closed_of_finiteDimensional
        (S.annular_dense c.quantum _)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    have hn : ‖a‖ = 1 := by
      simpa only [norm_smul, S.vac_norm, mul_one, LinearIsometryEquiv.norm_map] using
        congrArg norm ha
    have hi := S.M_expect (whiteBasis 0)
    rw [← ha, inner_smul_right, S.vac_unit, mul_one, whiteBasis.orthonormal.1 0] at hi
    rw [hi, Complex.norm_exp] at hn
    have hl : Real.exp ((-(((1 : ℝ) ^ 2 : ℝ) : ℂ) / 2).re) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    exact hl.ne hn
  obtain ⟨z, hz, hne⟩ := h
  let t := ‖Fields.labelVector c z‖⁻¹
  refine ⟨t • z, hz.smul t, ?_⟩
  have hpos : ‖Fields.labelVector c z‖ ≠ 0 := by rwa [Fields.labelVector_norm]
  rw [← Fields.labelVector_norm, map_smul, norm_smul, Real.norm_of_nonneg
    (show 0 ≤ t by dsimp [t]; positivity)]
  exact inv_mul_cancel₀ hpos

variable {c : Constants} {b : ElementaryBoundary c} {m : Identification b.H}

/-- The atom is fixed by the entire field-to-spectral product, even
when the displacement has no support restriction. -/
theorem origin_read (h : MapLaws b m) (z : Label) :
    let v := b.boundary.cut.W z b.boundary.fock.o
    let U := m.field.trans m.spectral
    ((rawCutStock b z).read (pullOp U (b.boundary.fock.energy.P {0}))).re =
      ‖⟪b.boundary.fock.o, v⟫_ℂ‖ ^ 2 := by
  intro v U
  let Ω := b.boundary.fock.o
  have hΩ : U Ω = Ω := by
    change m.spectral (m.field b.boundary.fock.o) = _
    rw [h.field.1, h.spectral.1]
  have hP : b.boundary.fock.energy.P {0} (U v) = ⟪Ω, U v⟫_ℂ • Ω :=
    simpleProject b.continuum.D b.continuum.simple (U v)
  have hInner : ⟪Ω, U v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
    simpa only [hΩ] using U.inner_map_map Ω v
  rw [rawCutStock, pureRead]
  change (⟪v, U.symm (b.boundary.fock.energy.P {0} (U v))⟫_ℂ).re = _
  rw [hP, hInner, map_smul, U.symm_apply_eq.mpr hΩ.symm, inner_smul_right,
    ← inner_conj_symm v Ω, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

def probability (c : Constants) (z : Label) : ℝ :=
  Real.exp (-(normAmp (amplitude c.hbar z) ^ 2))

/-- The analytic target for a commuting displacement uses its
unmodified one-particle norm, independent of the installed factors. -/
theorem cut_overlap (c : Constants) {z : Label} (hz : commutingShift z = 0) :
    let b := elementaryBoundary c
    ‖⟪b.boundary.fock.o, b.boundary.cut.W z b.boundary.fock.o⟫_ℂ‖ ^ 2 =
      probability c z := by
  intro b
  let S := completedSectors
  let f := amplitude c.hbar z
  have hf : Amplitude f := amplitude_valid c.quantum z
  change ‖⟪S.expVec 0, (lateShear c).W S whiteBasis f (S.expVec 0)⟫_ℂ‖ ^ 2 = _
  rw [(lateShear c).W_shift_zero S whiteBasis hz, S.displacement_expect hf,
    pair_norm_sq hf, ← Complex.ofReal_pow, Complex.norm_exp, Complex.div_ofNat_re,
    Complex.neg_re, Complex.ofReal_re, pow_two, ← Real.exp_add]
  exact congrArg Real.exp (by dsimp [f]; ring)

/-- A label selected at the measured prefix of the current fit. -/
abbrev Probe := List ℝ → {z : Label // commutingShift z = 0}

def row (c : Constants) (p : Probe) : RawCalibrationRow completedHilbert :=
  cutEnergyRow (elementaryBoundary c) (fun r => (p r).val) (fun _ => {0})
    (fun _ => measurableSet_singleton 0) (fun r => probability c (p r).val) 0 le_rfl

theorem value {m : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) m)
    (p : Probe) (r : List ℝ) :
    CalibrationRow.value ((row c p).onRawStock m) r = probability c (p r).val :=
  (origin_read h (p r).val).trans (cut_overlap c (p r).property)

end QG.Scalar.Integration.RegisteredEnergyOrigin
