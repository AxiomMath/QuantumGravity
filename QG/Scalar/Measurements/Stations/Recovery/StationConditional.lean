import QG.Scalar.Measurements.Stations.Recovery.StationRestricted
import QG.Scalar.Measurements.Stations.Recovery.StationLeakage

/-! Bound accessible mutual information by the message dimension. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Records QG.Scalar.Laboratory
open QG.Scalar.Laboratory.ReferenceCompression
open private splitEntropyInformation_eq from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedRead

set_option autoImplicit false

private theorem information_le_of_product_comparison
    {O R Y : Hilbert} [FiniteDimensional ℂ O.E] [FiniteDimensional ℂ R.E]
    (J : Split O R Y) {σ ν : State Y} {a : State O} {r : State R}
    (hr : Reduced J.right.pull σ r) (hν : productState J a r ν)
    {t : ℝ} (ht : 0 < t) (hDist : predual σ ν ≤ t) :
    splitEntropyInformation J σ ≤ conditionalModulus (Module.finrank ℂ R.E) t := by
  let : FiniteDimensional ℂ Y.E := finiteDimensional_split J
  let k := pushed J.left σ
  have hk := pushed_reduced J.left σ
  have hcond := conditional_continuity J hk (productState_marginals J hν).1 ht
    (hDist.trans (by linarith))
  rw [entropy_product J hν] at hcond
  rw [splitEntropyInformation_eq J σ k r hk hr]
  linarith only [(abs_le.mp hcond).1]

private theorem conditionalModulus_le_rank {R : Hilbert} [FiniteDimensional ℂ R.E]
    (r : State R) {d : ℕ} (hd : Module.finrank ℂ R.E ≤ d) {t : ℝ} (ht : 0 < t) :
    conditionalModulus (Module.finrank ℂ R.E) t ≤ conditionalModulus d t := by
  have inst : Nontrivial R.E := by
    by_contra! h
    let : Subsingleton R.E := h
    have hv (i : ℕ) : r.vec i = 0 := Subsingleton.elim _ _
    have hz := r.trace_one.tsum_eq
    simp only [hv, norm_zero, zero_pow (by decide : 2 ≠ 0), tsum_zero, zero_ne_one] at hz
  have hp : 0 < Module.finrank ℂ R.E := Module.finrank_pos
  have hlog : Real.log (Module.finrank ℂ R.E) ≤ Real.log d :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hd)
  unfold conditionalModulus
  exact add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * t)) le_rfl

/-- Restricted privacy on matrix contractions bounds leakage to every
finite accessible output and arbitrary idle references. -/
theorem station_leakage_of_restrictedPrivacy {H K : Hilbert} [FiniteDimensional ℂ H.E]
    (Φ : Channel H K) {M : Algebra K} {t : ℝ} (ht : 0 < t)
    (h : RestrictedPrivacy Φ.pull M t) :
    Leakage Φ.pull M (conditionalModulus (Module.finrank ℂ H.E) t) := by
  intro n E hE
  obtain ⟨a, ha⟩ := station_restricted_predual Φ E hE h
  change IdleMutual (postChannel Φ E).pull _
  apply station_idleMutual_of_pure_finiteReference
  intro R X Y _ hd J J' ω _
  obtain ⟨σ, r, ν, hσ, hr, hν, hDist⟩ := ha J J' ω
  refine ⟨σ, ENNReal.ofReal (splitEntropyInformation J' σ), hσ,
    (quantumInfo_iff_splitEntropyInformation J' σ _).mpr rfl, ?_⟩
  exact ENNReal.ofReal_le_ofReal ((information_le_of_product_comparison J' hr hν ht hDist).trans
    (conditionalModulus_le_rank r hd ht))

end QG.Scalar.Measurements.Stations
