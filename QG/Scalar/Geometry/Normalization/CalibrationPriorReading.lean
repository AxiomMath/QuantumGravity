import QG.Scalar.Geometry.Normalization.PriorCovarianceLimit
import QG.Scalar.Geometry.Normalization.PriorGaussianKernel
import QG.Scalar.Geometry.Normalization.RealBlocks
import QG.Scalar.Geometry.Normalization.RecenterBlank
import QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration
import QG.Canonical.BlackHoles.Composite

/-! Uniform prior-date covariance on the installed calibration ladder. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson DifferenceProof
open Canonical.BH.Calibration

open private part_congr from QG.Scalar.Geometry.Normalization.PriorGaussianKernel
open private part_pythagorean from QG.Scalar.Geometry.Normalization.RecenterBlank
open private annular_add from QG.Scalar.Geometry.Normalization.RealBlocks
open private annular_smul from QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration

/-- At the prior date the outgoing projection uses the original probe,
and only its complementary component pays the inverse tangent norm. -/
theorem gaussian_inverse_error_bound (p : Prior) (n : ℕ) (S : Tangent)
    {L : ℝ} (hL : ∀ f, Amplitude f → normAmp (S.inverse f) ≤ L * normAmp f)
    {f : Amp} (hf : Amplitude f) :
    |gaussian p n S (S.inverse f) - normAmp f ^ 2| ≤
      (1 + L ^ 2) * normAmp (f - part p n f) ^ 2 := by
  let r := f - part p n f
  have hr : Amplitude r := amplitude_sub hf (part_amplitude p n)
  have he := (S.onto f hf).1
  have hpart := part_congr p n he
  have hdiff : S.direct (S.inverse f) - part p n (S.direct (S.inverse f)) =ᵐ[volume] r := by
    rw [hpart]
    filter_upwards [he] with k hk
    simp only [Pi.sub_apply, hk, r]
  have hd : Amplitude (S.direct (S.inverse f) - part p n (S.direct (S.inverse f))) :=
    amplitude_sub (mapValid S.continuous.1 (mapValid S.continuous.2 hf)) (part_amplitude p n)
  have hs := normCongr (boundedReal_congr S.continuous.2 hd hr hdiff)
  have hsplit :
      gaussian p n S (S.inverse f) - normAmp f ^ 2 =
        normAmp (S.inverse r) ^ 2 - normAmp r ^ 2 := by
    change normAmp (part p n (S.direct (S.inverse f))) ^ 2 +
      normAmp (S.inverse (S.direct (S.inverse f) - part p n (S.direct (S.inverse f)))) ^ 2 -
        normAmp f ^ 2 = _
    rw [hs, hpart, ← part_pythagorean p n hf]
    ring
  rw [hsplit]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hL r hr) 2
  calc
    _ ≤ normAmp (S.inverse r) ^ 2 + normAmp r ^ 2 := by
      apply abs_le.mpr
      constructor <;> linarith only [sq_nonneg (normAmp (S.inverse r)), sq_nonneg (normAmp r)]
    _ ≤ (L * normAmp r) ^ 2 + normAmp r ^ 2 := add_le_add hsq le_rfl
    _ = _ := by rw [mul_pow]; ring

/-- A single projection tail controls the finite-stage prior-date variance
uniformly on compact entrance dates. The prior date is included in the
canonical tangent bound even when it lies outside the entrance set. -/
theorem gaussian_prior_eventually {P : ScalarModel.BH.Shape} {width J : ℝ}
    {g : ScalarModel.BH.Geometry P width} (A : Canonical.BH.Continuation g J)
    (p : Prior) (l : Ladder) {K : Set ℝ} (hK : IsCompact K)
    {f : Amp} (hf : Amplitude f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ a ∈ K,
      let S := A.tangent a p.date
      |gaussian p (l.index R) S (S.inverse f) - normAmp f ^ 2| ≤ ε := by
  obtain ⟨_, _, _, _, L, _, _, _, _, _, _, _, _, _, _, hmove⟩ :=
    A.moves (insert p.date K) (hK.insert _)
  have htail : Tendsto (fun n : ℕ => (1 + L ^ 2) * normAmp (f - part p n f) ^ 2) atTop (𝓝 0) := by
    have hreverse (n : ℕ) : normAmp (f - part p n f) = normAmp (part p n f - f) := by
      have hp := part_amplitude (f := f) p n
      rw [← ampLp_norm (amplitude_sub hf hp), ← ampLp_norm (amplitude_sub hp hf),
        ampLp_sub hf hp, ampLp_sub hp hf, norm_sub_rev]
    simpa only [hreverse, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((part_limit p hf).2.2.pow 2).const_mul (1 + L ^ 2)
  filter_upwards [(htail.comp l.tends).eventually_le_const hε] with R hR a ha
  refine (gaussian_inverse_error_bound p (l.index R) (A.tangent a p.date) ?_ hf).trans hR
  intro q hq
  have hbound := ((hmove a (mem_insert_of_mem _ ha)).2.1 p.date (mem_insert _ _)).1 q hq
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hbound

/-- At the same physical wait and with the same prepared controls, the
transported and actual blank variance estimates imply the net prior
covariance clause of the calibration check. -/
theorem calibration_prior_net_of_variance {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    {w : Field x} (A : Canonical.BH.Continuation g J) (p : Prior) (l : Ladder)
    (T : ∀ a, ∀ n, Control p w A a n) {K : Set ℝ} (hK : IsCompact K)
    (hVariance : ∀ q, Annular q → ∀ η > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      let S := A.tangent a p.date
      |centred (controlLaw (T a (l.index R)) R p.date) q -
        gaussian p (l.index R) S (S.inverse q)| ≤ η ∧
      |centred (column w a R p.date x.o) q - normAmp q ^ 2| ≤ η) :
    ∀ f h, Annular f → Annular h → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        |net (controlLaw (T a (l.index R)) R p.date) (column w a R p.date x.o) f h| ≤ ε := by
  intro f h hf hh ε hε
  have hfplus : Annular (f + h) := annular_add hf hh
  have hfminus : Annular (f - h) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ h]
    exact annular_add hf (annular_smul (-1) hh)
  have hdiag (q : Amp) (hq : Annular q) :
      ∀ᶠ R in atTop, ∀ a ∈ K,
        |centred (controlLaw (T a (l.index R)) R p.date) q -
          centred (column w a R p.date x.o) q| ≤ ε := by
    have hε₃ : 0 < ε / 3 := by positivity
    filter_upwards [hVariance q hq (ε / 3) hε₃,
      gaussian_prior_eventually A p l hK hq.1 hε₃] with R hR hG a ha
    obtain ⟨hU, hB⟩ := hR a ha
    let u := centred (controlLaw (T a (l.index R)) R p.date) q
    let v := centred (column w a R p.date x.o) q
    let S := A.tangent a p.date
    let G := gaussian p (l.index R) S (S.inverse q)
    let v₀ := normAmp q ^ 2
    change |u - G| ≤ ε / 3 at hU
    change |v - v₀| ≤ ε / 3 at hB
    have hQ : |G - v₀| ≤ ε / 3 := hG a ha
    change |u - v| ≤ ε
    rw [show u - v = (u - G) + (G - v₀) + -(v - v₀) by ring]
    calc
      _ ≤ (|u - G| + |G - v₀|) + |v - v₀| := by
        rw [← abs_neg (v - v₀)]
        exact (abs_add_le ((u - G) + (G - v₀)) (-(v - v₀))).trans
          (add_le_add (abs_add_le (u - G) (G - v₀)) le_rfl)
      _ ≤ ε := by linarith only [hU, hQ, hB]
  filter_upwards [hdiag (f + h) hfplus, hdiag (f - h) hfminus] with R hp hm a ha
  rw [net, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  exact (abs_sub _ _).trans (by linarith only [hp a ha, hm a ha, hε])

/-- The compact-date transported comparisons already required in the
calibration check supply its prior-date net covariance clause. -/
theorem calibration_prior_net_of_comparison {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    {w : Field x} (A : Canonical.BH.Continuation g J) (p : Prior) (l : Ladder)
    (T : ∀ a, ∀ n, Control p w A a n)
    (hCompare : ∀ K : Set ℝ, IsCompact K →
      ∀ q, Annular q → ∀ η > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K, ∀ t ∈ K,
        comparison (T a (l.index R)) R t q η) {K : Set ℝ} (hK : IsCompact K) :
    ∀ f h, Annular f → Annular h → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        |net (controlLaw (T a (l.index R)) R p.date) (column w a R p.date x.o) f h| ≤ ε := by
  apply calibration_prior_net_of_variance A p l T hK
  intro q hq η hη
  filter_upwards [hCompare (insert p.date K) (hK.insert _) q hq η hη] with R hR a ha
  have h := hR a (mem_insert_of_mem _ ha) p.date (mem_insert _ _)
  exact ⟨h.2.1, h.2.2.2⟩

end QG.Scalar.Geometry
