import QG.Scalar.Scattering.Products.ResidueUndo
import QG.Scalar.Scattering.Products.SingleOperator
import QG.Boson.FreeFlight

/-! Residue-normalized, freely transported incident labels on count one. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

private theorem flight_eq_phase (t : ℝ) (g : Amp) :
    freeFlight t g = fun k => Recognition.wave (-t) ‖k‖ • g k := by
  funext k i
  simp only [freeFlight, Recognition.wave, Pi.smul_apply, smul_eq_mul, neg_mul,
    Complex.ofReal_neg, mul_neg]

private theorem flight_norm (t : ℝ) (g : Amp) :
    normAmp (freeFlight t g) = normAmp g := by
  have hPair : pairAmp (freeFlight t g) (freeFlight t g) = pairAmp g g := by
    rw [flight_eq_phase]
    apply integral_congr_ae
    refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', waveNorm]
    norm_num
  simp only [normAmp, hPair]

/-- The residue-normalized incident label remains a physical amplitude. -/
theorem incident_valid (r : Residues p f w) (j : MarkKind) (t : ℝ)
    {g : Amp} (hg : Amplitude g) : Amplitude (freeFlight t (r.undo j g)) :=
  freeFlight_valid t (r.positive j g hg).2.1

/-- Residue inversion and free flight preserve the radial band. -/
theorem incident_inBand (r : Residues p f w) (j : MarkKind) (t : ℝ)
    {g : Amp} {a b : ℝ} (hg : Amplitude g) (hband : inBand a b g) :
    inBand a b (freeFlight t (r.undo j g)) := by
  rw [flight_eq_phase]
  filter_upwards [undo_inBand r j hg hband] with k hk hout
  rw [hk hout, smul_zero]

theorem undo_freeFlight (r : Residues p f w) (j : MarkKind) (t : ℝ)
    {g : Amp} (hg : Amplitude g) :
    r.undo j (freeFlight t g) =ᵐ[volume] freeFlight t (r.undo j g) := by
  rw [flight_eq_phase t g, flight_eq_phase t (r.undo j g)]
  have hPhase : IsBoundedBorel (fun k : Space3 => Recognition.wave (-t) ‖k‖) :=
    bb_comp (f := Recognition.wave (-t)) (waveBB (-t)) measurable_norm
  exact undo_multiplier r j hg _ hPhase

/-- Realize the incident label by a bounded operator supported on count one. -/
theorem exists_incidentOperator (r : Residues p f w) (j : MarkKind) (t : ℝ) :
    ∃ U : Op x.H, ‖U‖ ≤ 2 ∧
      (∀ g, Amplitude g → U (p.single g) = p.single (freeFlight t (r.undo j g))) ∧
      ∀ v, U (x.F.number.P {1} v) = U v := by
  refine exists_singleOperator p (fun g => p.single (freeFlight t (r.undo j g))) ?_
    (by norm_num) ?_
  · intro g h hg hh a
    have hgu := incident_valid r j t hg
    have hhu := incident_valid r j t hh
    rw [← single_linear p hgu hhu a]
    apply (single_eq_iff p (incident_valid r j t (amplitude_add (amplitude_smul a hg) hh))
      (amplitude_add (amplitude_smul a hgu) hhu)).mpr
    filter_upwards [undo_linear r j hg hh a] with k hk
    funext i
    simp only [freeFlight, hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    ring
  · intro g hg
    rw [single_norm p (incident_valid r j t hg), flight_norm]
    exact undo_bound r j hg

/-- The incident correction has inverse-quadratic rate with arbitrarily
small exponent loss on shrinking bands, uniformly in the mark and flight time. -/
theorem incident_annular (r : Residues p f w) {a b ε : ℝ}
    (ha : 0 < a) (hb : a < b) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ j t g, Amplitude g → inBand (a/L) (b/L) g →
      normAmp (freeFlight t (r.undo j g) - freeFlight t g) ≤ L ^ (-2 + ε) * normAmp g := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), r.bounds a b ha hb (ε/2) (half_pos hε),
    (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop (2 : ℝ)]
    with L hL hBounds hFactor j t g hg hband
  have hu := (r.positive j g hg).2.1
  have hz := (r.positive j (r.undo j g) hu).1
  have hRight := (single_eq_iff p hz hg).mpr (r.positive j g hg).2.2.1
  have hDiff : normAmp (r.undo j g - g) = normAmp (r.z j (r.undo j g) - r.undo j g) := by
    rw [← single_norm p (amplitude_sub hu hg), ← single_norm p (amplitude_sub hz hu),
      single_sub p hu hg, single_sub p hz hu, hRight]
    exact norm_sub_rev _ _
  have hFlight : freeFlight t (r.undo j g) - freeFlight t g = freeFlight t (r.undo j g - g) := by
    funext k i
    simp only [freeFlight, Pi.sub_apply, mul_sub]
  rw [hFlight, flight_norm, hDiff]
  calc
    _ ≤ L ^ (-2 + ε/2) * normAmp (r.undo j g) :=
      (hBounds j _ hu (undo_inBand r j hg hband)).1
    _ ≤ L ^ (-2 + ε/2) * (2 * normAmp g) :=
      mul_le_mul_of_nonneg_left (undo_bound r j hg) (Real.rpow_nonneg hL.le _)
    _ ≤ L ^ (-2 + ε/2) * (L ^ (ε/2) * normAmp g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactor (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hL]; congr 2; ring

end QG.Scalar.Scattering
