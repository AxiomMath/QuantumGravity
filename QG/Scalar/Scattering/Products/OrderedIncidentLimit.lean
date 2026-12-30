import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedIncident
import QG.Scalar.Scattering.Products.PoleAnnularLimit

/-! Bounded incident vectors and vanishing corrections on shrinking annuli. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private inBand_dilate_of_support from QG.Scalar.Scattering.Products.PoleAnnularLimit
open private flight_norm from QG.Scalar.Scattering.Products.OrderedIncident

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

private theorem incident_dilate_norm {R : ℝ} (hR : 0 < R) (g : Amp) :
    normAmp (dilate R g) = normAmp g := by
  simp only [normAmp, dilate_pair hR]

private theorem incident_flight_norm_le (z : Residues p f w) (j : MarkKind) (t : ℝ)
    {R : ℝ} (hR : 0 < R) {g : Amp} (hg : Amplitude g) :
    normAmp (freeFlight t (z.undo j (dilate R g))) ≤ 2 * normAmp g := by
  rw [flight_norm]
  simpa only [incident_dilate_norm hR] using undo_bound z j (dilate_valid hR hg)

/-- At arbitrary free-flight dates, the dilated singles and the transported
complex shifts stay bounded, and residue inversion gives a vanishing single correction. -/
theorem ordered_incident_limits (z : Residues p f w) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Annular g)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (t : ℕ → ℝ) :
    let y := fun k => dilate (L k) g
    let u := fun k => freeFlight (t k) (z.undo j (y k))
    let v := fun k => freeFlight (t k) (y k)
    (∃ C : ℝ, ∀ᶠ k in atTop, ‖p.single (v k)‖ ≤ C) ∧
      (∃ C : ℝ, ∀ᶠ k in atTop, ‖markComplex j (orderedShift S) (u k)‖ ≤ C) ∧
      Tendsto (fun k => p.single (u k) - p.single (v k)) atTop (𝓝 0) := by
  intro y u v
  have hPos := hL.eventually_gt_atTop (0 : ℝ)
  obtain ⟨a, b, ha, hab, hs⟩ := hg.2.2
  obtain ⟨T, hT, hShift, _⟩ := exists_orderedShift p S hF j
  refine ⟨⟨normAmp g, ?_⟩, ⟨4 * (2 * normAmp g), ?_⟩, ?_⟩
  · filter_upwards [hPos] with k hk
    change ‖p.single (freeFlight (t k) (dilate (L k) g))‖ ≤ normAmp g
    rw [single_norm p (freeFlight_valid (t k) (dilate_valid hk hg.1)),
      flight_norm, incident_dilate_norm hk]
  · filter_upwards [hPos] with k hk
    have hu : Amplitude (u k) := incident_valid z j (t k) (dilate_valid hk hg.1)
    rw [← hShift (u k) hu]
    apply (T.le_of_opNorm_le hT _).trans
    rw [single_norm p hu]
    exact mul_le_mul_of_nonneg_left (incident_flight_norm_le z j (t k) hk hg.1) (by norm_num)
  · have hPow : Tendsto (fun k => (L k) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) by norm_num)).comp hL
    have hRate : Tendsto (fun k => (L k) ^ (-(1 : ℝ)) * normAmp g) atTop (𝓝 0) := by
      simpa only [zero_mul] using hPow.mul_const (normAmp g)
    refine squeeze_zero_norm' ?_ hRate
    filter_upwards [hPos, hL.eventually (incident_annular z ha hab (show 0 < (1 : ℝ) by norm_num))]
      with k hk hSmall
    have hy := dilate_valid hk hg.1
    have hu : Amplitude (u k) := incident_valid z j (t k) hy
    have hv : Amplitude (v k) := freeFlight_valid (t k) hy
    rw [← single_sub p hu hv, single_norm p (amplitude_sub hu hv)]
    simpa only [show -2 + (1 : ℝ) = -(1 : ℝ) by norm_num, incident_dilate_norm hk] using
      hSmall j (t k) (dilate (L k) g) hy (inBand_dilate_of_support hk hs)

/-- An inverse-square-root bound on every shrinking annulus makes the
transported incident contribution vanish at arbitrary free-flight dates. -/
theorem ordered_incident_small {E : Type} [NormedAddCommGroup E] (z : Residues p f w)
    (j : MarkKind) {g : Amp} (hg : Annular g) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (t : ℕ → ℝ) (D : Amp → E)
    (hd : ∀ a b : ℝ, 0 < a → a < b → ∃ C : ℝ, ∀ᶠ R in atTop, ∀ u : Amp,
      Amplitude u → inBand (a/R) (b/R) u → ‖D u‖ ≤ C * R ^ (-(1/2) : ℝ) * normAmp u) :
    Tendsto (fun k => D (freeFlight (t k) (z.undo j (dilate (L k) g)))) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hab, hs⟩ := hg.2.2
  obtain ⟨C, hBand⟩ := hd a b ha hab
  have hPow : Tendsto (fun k => (L k) ^ (-(1/2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < (1/2 : ℝ) by norm_num)).comp hL
  have hRate : Tendsto (fun k => max C 0 * (L k) ^ (-(1/2) : ℝ) * (2 * normAmp g))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hPow.const_mul (max C 0)).mul_const (2 * normAmp g)
  refine squeeze_zero_norm' ?_ hRate
  filter_upwards [hL.eventually_gt_atTop (0 : ℝ), hL.eventually hBand] with k hk hBound
  let u := freeFlight (t k) (z.undo j (dilate (L k) g))
  have hy := dilate_valid hk hg.1
  have hu : Amplitude u := incident_valid z j (t k) hy
  have hs' : inBand (a / L k) (b / L k) u :=
    incident_inBand z j (t k) hy (inBand_dilate_of_support hk hs)
  have hNonneg : 0 ≤ (L k) ^ (-(1/2) : ℝ) := Real.rpow_nonneg hk.le _
  calc
    ‖D u‖ ≤ C * (L k) ^ (-(1/2) : ℝ) * normAmp u := hBound u hu hs'
    _ ≤ max C 0 * (L k) ^ (-(1/2) : ℝ) * normAmp u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hNonneg)
        (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (incident_flight_norm_le z j (t k) hk hg.1)
      (mul_nonneg (le_max_right C 0) hNonneg)

end QG.Scalar.Scattering
