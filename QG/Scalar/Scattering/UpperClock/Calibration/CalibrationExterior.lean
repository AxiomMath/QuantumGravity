import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationWindows
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

/-! Exterior additive observables are preserved when the changed legs
of the physical Wick row make zero contribution to them. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.CellRegion
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

variable {c : Constants} (x : Realized c) {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ)

theorem exteriorCut_wave (n : ℕ) (v : x.H.E) :
    x.F.wave n (exteriorCut x hf b v) =ᵐ[volume]
      fun k => if k ∈ exterior f b n then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ _ _ n v

private theorem exterior_append_unchanged {s d m n : ℕ}
    (u : Shell s) (v : Shell d) (k : Shell m) (l : Shell n)
    (hk : ∀ i, f (k i) = 0) (hl : ∀ i, f (l i) = 0) :
    Fin.append (Fin.append u l) v ∈ exterior f b (s+n+d) ↔
      Fin.append (Fin.append u k) v ∈ exterior f b (s+m+d) := by
  simp only [exterior, mem_ofPred_eq, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, hk, hl, Finset.sum_const_zero, add_zero]

variable {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

local notation "Q" => exteriorCut x hf b

/-- Each Wick slice keeps the same exterior event, and the convergent
all-occupation sum preserves the corresponding physical projection. -/
theorem trialCartesianFockSeries_exterior (t : ℝ)
    (hChanged : ∀ d e {z}, K d e z ≠ 0 → (∀ i, f (z.1 i) = 0) ∧ (∀ i, f (z.2 i) = 0)) :
    Commute (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL t) Q := by
  let T := trialCartesianAnnularRow hV c hR hmK hC hK t
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK t
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  change trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v) =
    Q (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT v)
  refine HasSum.unique (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v)) ?_
  apply ((trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT v).mapL Q).congr_fun
  intro z
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    have hQ : IsSelfAdjoint Q := (shellSetProjection_projection x
      (exterior f b) (exterior_measurable hf b) (exterior_perm f b)).1
    refine DFunLike.congr_fun (trialAnnularCartesianSlice_shellDecision x hV hR hmK hC hK
      z.1 z.2 r (trialUnchangedEnergy_measurable z.1 z.2) t Q hQ (exterior f b)
      (exteriorCut_wave x hf b) ?_).eq v
    intro u v k l a d hne
    obtain ⟨hk, hl⟩ := hChanged a d hne
    exact exterior_append_unchanged b u v k l hk hl
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

variable (w : ℝ → ℝ) (hw : ∀ y, |w y| ≤ 1)

include hw in
private theorem trialAnnularCountWindow_exterior :
    Commute (trialAnnularCountWindow x.F hV w r) Q := by
  ext v : 1
  apply wave_extensionality x.F
  intro j
  let W := trialAnnularCountWindow x.F hV w r
  filter_upwards [trialAnnularCountWindow_wave x.F hV w r hw j (Q v),
    trialAnnularCountWindow_wave x.F hV w r hw j v,
    exteriorCut_wave x hf b j v, exteriorCut_wave x hf b j (W v)]
    with z ha hb hc hd
  change x.F.wave j (W (Q v)) z = x.F.wave j (Q (W v)) z
  rw [ha, hd, hb, hc]
  split_ifs <;> simp

include hw in
theorem trialWindowedCartesianFockSeries_exterior (t : ℝ)
    (hChanged : ∀ d e {z}, K d e z ≠ 0 → (∀ i, f (z.1 i) = 0) ∧ (∀ i, f (z.2 i) = 0)) :
    Commute (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL w t) Q := by
  have hWindow := trialAnnularCountWindow_exterior x hf b hV (r := r) w hw
  have hRow := trialCartesianFockSeries_exterior x hf b hV hR hmK hC hK hr hL t hChanged
  exact (hWindow.mul_left hRow).mul_left hWindow

include hw in
/-- Both orientations of the paired row preserve the same exterior cut. -/
theorem trialPairedWindowedFockRow_exterior
    (hChanged : ∀ d e {z}, K d e z ≠ 0 → (∀ i, f (z.1 i) = 0) ∧ (∀ i, f (z.2 i) = 0)) :
    Commute (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL w) Q := by
  unfold trialPairedWindowedFockRow
  refine (trialWindowedCartesianFockSeries_exterior x hf b hV hR hmK hC hK hr hL w hw 0 hChanged).add_left
    (trialWindowedCartesianFockSeries_exterior x hf b hV hR
      (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
      (trialReverseSpinKernel_support hK) hr hL w hw 0 ?_)
  intro d e z hz
  have h := hChanged e d (z := (z.2, z.1))
    (fun he => hz (by simp [trialReverseSpinKernel, trialReverseKernel, he]))
  exact ⟨h.2, h.1⟩

include hw in
/-- On the closed calibration band the paired row preserves both
the exterior hard energy and the exterior soft count. -/
theorem trialPairedWindowedFockRow_exterior_band (D : ℕ) (E N : ℝ)
    (hBand : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, ‖z.1 i‖ ∈ Icc ((2 : ℝ)^D)⁻¹ 1) ∧
      (∀ i, ‖z.2 i‖ ∈ Icc ((2 : ℝ)^D)⁻¹ 1)) :
    let T := trialPairedWindowedFockRow x hV hR hmK hC hK hr hL w
    Commute T (exteriorCut x (hardEnergy_measurable c) E) ∧
      Commute T (exteriorCut x (softCount_measurable D) N) := by
  constructor
  · apply trialPairedWindowedFockRow_exterior x (hardEnergy_measurable c) E hV hR hmK hC hK hr hL w hw
    intro d e z hz
    obtain ⟨h₁, h₂⟩ := hBand d e hz
    exact ⟨fun i => ite_eq_right (not_lt.mpr (h₁ i).2), fun i => ite_eq_right (not_lt.mpr (h₂ i).2)⟩
  · apply trialPairedWindowedFockRow_exterior x (softCount_measurable D) N hV hR hmK hC hK hr hL w hw
    intro d e z hz
    obtain ⟨h₁, h₂⟩ := hBand d e hz
    exact ⟨fun i => ite_eq_right (not_lt.mpr (h₁ i).1), fun i => ite_eq_right (not_lt.mpr (h₂ i).1)⟩

end QG.Scalar.Scattering.ParticleCalibration
