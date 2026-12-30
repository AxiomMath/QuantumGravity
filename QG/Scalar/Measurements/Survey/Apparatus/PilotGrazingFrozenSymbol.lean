import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenterDerivative
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingADM

/-! The centre of the differentiated principal symbol, in the original
physical pairing with explicit packet and generator approximation errors. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet NativePilotAdmission PilotGrazingFlightInsertions

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem mate_pair_left (u v : Amp) :
    pairAmp (realMate u) v = conj (pairAmp u (realMate v)) := by
  rw [← mate_pair, mate_involutive]

/-- In the `toAmp` normalization the inverse principal frame multiplies
the ordinary real slots by `√lam` and its inverse respectively. -/
def ordinaryPacket (lam : ℝ) (f : Amp) : Amp :=
  ((Real.sqrt lam + (Real.sqrt lam)⁻¹) / 2 : ℝ) • f +
  ((Real.sqrt lam - (Real.sqrt lam)⁻¹) / 2 : ℝ) • realMate f

private theorem amplitude_ordinaryPacket (lam : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (ordinaryPacket lam f) := by
  unfold ordinaryPacket
  exact amplitude_add (amplitude_smul (_ : ℝ) hf) (amplitude_smul (_ : ℝ) (mate_valid hf))

/-- The frozen ordinary-frame conversion preserves the imaginary part
of the actual momentum-Lebesgue pairing. -/
theorem ordinaryPacket_pair_im {lam : ℝ} (hlam : 0 < lam) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) :
    (pairAmp (ordinaryPacket lam u) (ordinaryPacket lam v)).im = (pairAmp u v).im := by
  let a := (Real.sqrt lam + (Real.sqrt lam)⁻¹) / 2
  let b := (Real.sqrt lam - (Real.sqrt lam)⁻¹) / 2
  have hs : a ^ 2 - b ^ 2 = 1 := by
    dsimp [a, b]
    field_simp [(Real.sqrt_pos.mpr hlam).ne']
    ring
  change (pairAmp ((a : ℂ) • u + (b : ℂ) • realMate u)
      ((a : ℂ) • v + (b : ℂ) • realMate v)).im = _
  rw [pair_add_left (amplitude_smul _ hu) (amplitude_smul _ (mate_valid hu))
      (amplitude_add (amplitude_smul (a : ℂ) hv) (amplitude_smul (b : ℂ) (mate_valid hv)))]
  rw [pair_smul_left, pair_smul_left]
  rw [pair_add_right (amplitude_smul _ hv) (amplitude_smul _ (mate_valid hv)) hu,
    pair_add_right (amplitude_smul _ hv) (amplitude_smul _ (mate_valid hv)) (mate_valid hu)]
  simp only [pair_smul_right, mate_pair_left, mate_involutive v, Complex.conj_ofReal,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_im, Complex.conj_re, zero_mul, add_zero]
  linear_combination (pairAmp u v).im * hs

/-- Reflection separation kills the quadratic carrier cross term. -/
theorem grazing_reflected_pair_zero (f : Amp) {S : Set Space3}
    (hs : Disjoint S ((fun k : Space3 => -k) ⁻¹' S))
    (hf : ∀ k ∉ S, f k = 0) : pairAmp f (realMate f) = 0 := by
  unfold pairAmp
  rw [← integral_zero (α := Space3) (μ := volume) (G := ℂ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    by_cases hk : k ∈ S
    · have hn : -k ∉ S := fun h => Set.disjoint_left.mp hs hk h
      simp [realMate, hf (-k) hn]
    · simp [hf k hk]

def realQuadrature (f : Amp) : Amp :=
  (1 / 2 : ℂ) • f + (1 / 2 : ℂ) • realMate f

def imagQuadrature (f : Amp) : Amp :=
  (-Complex.I / 2) • f + (Complex.I / 2) • realMate f

/-- The two ordinary slots carry the two inverse half powers of the
metric factor in the same amplitude normalization. -/
theorem ordinaryPacket_quadratures (lam : ℝ) (f : Amp) :
    ordinaryPacket lam f = (Real.sqrt lam : ℂ) • realQuadrature f +
      (Complex.I * (((Real.sqrt lam)⁻¹ : ℝ) : ℂ)) • imagQuadrature f := by
  ext k i
  change ((((Real.sqrt lam + (Real.sqrt lam)⁻¹) / 2 : ℝ) : ℂ) * f k i +
    (((Real.sqrt lam - (Real.sqrt lam)⁻¹) / 2 : ℝ) : ℂ) * realMate f k i) = _
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat,
    realQuadrature, imagQuadrature, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The two real quadrature masses are half the total mass, plus and
minus half the real reflected-carrier overlap. -/
theorem grazing_quadrature_masses {f : Amp} (hf : Amplitude f) :
    normAmp (realQuadrature f) ^ 2 =
      ((normAmp f)^2 + (pairAmp f (realMate f)).re) / 2 ∧
    normAmp (imagQuadrature f) ^ 2 =
      ((normAmp f)^2 - (pairAmp f (realMate f)).re) / 2 := by
  have hpos (u : Amp) (hu : Amplitude u) : (normAmp u) ^ 2 = (pairAmp u u).re := by
    rw [pair_norm_sq hu, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hmate := mate_valid hf
  constructor
  · unfold realQuadrature
    rw [hpos _ (amplitude_add (amplitude_smul _ hf) (amplitude_smul _ hmate)), hpos _ hf,
      pair_add_left (amplitude_smul _ hf) (amplitude_smul _ hmate)
        (amplitude_add (amplitude_smul _ hf) (amplitude_smul _ hmate))]
    simp only [pair_smul_left]
    rw [pair_add_right (amplitude_smul _ hf) (amplitude_smul _ hmate) hf,
      pair_add_right (amplitude_smul _ hf) (amplitude_smul _ hmate) hmate]
    simp only [pair_smul_right, mate_pair_left, mate_involutive f]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · unfold imagQuadrature
    rw [hpos _ (amplitude_add (amplitude_smul _ hf) (amplitude_smul _ hmate)), hpos _ hf,
      pair_add_left (amplitude_smul _ hf) (amplitude_smul _ hmate)
        (amplitude_add (amplitude_smul _ hf) (amplitude_smul _ hmate))]
    simp only [pair_smul_left]
    rw [pair_add_right (amplitude_smul _ hf) (amplitude_smul _ hmate) hf,
      pair_add_right (amplitude_smul _ hf) (amplitude_smul _ hmate) hmate]
    simp only [pair_smul_right, mate_pair_left, mate_involutive f]
    have hc : conj (-Complex.I / 2) = Complex.I / 2 := by
      rw [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat (starRingEnd ℂ) 2]
    simp only [hc]
    have hI : Complex.I / 2 = (1 / 2 : ℂ) * Complex.I := by ring
    rw [hI, neg_div]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- Differentiate the two original off-diagonal symbol coefficients
with the input and the at-centre frame held fixed. -/
theorem grazing_symbol_offDiagonal_derivative {v lam : ℝ → ℝ} {dv dlam : ℝ}
    (hv : HasDerivAt v dv 0) (hlam : HasDerivAt lam dlam 0) (hlam₀ : 0 < lam 0) :
    HasDerivAt (fun s => (v s * lam s) / lam 0) (dv + v 0 * (dlam / lam 0)) 0 ∧
    HasDerivAt (fun s => (v s / lam s) * lam 0) (dv - v 0 * (dlam / lam 0)) 0 ∧
    HasDerivAt (fun s => Real.log (lam s)) (dlam / lam 0) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · convert (hv.mul hlam).div_const (lam 0) using 1
    field_simp
  · convert (hv.div hlam hlam₀.ne').mul_const (lam 0) using 1
    field_simp
  · simpa [div_eq_mul_inv, mul_comm] using hlam.log hlam₀.ne'

/-- Derivative of the original ADM cone frequency on the fixed path.
The point and covector are frozen while varying the physical geometry. -/
theorem grazing_cone_derivative {g : ℝ → Metric4} {t : ℝ} {y p : Space3}
    {ψ N V : ℝ → ℝ} {dv dV : ℝ}
    (hψ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < ψ s) (hN : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < N s)
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), g s (t,y) =
      assemble (ψ s ^ 4 • (1 : Mat3)) (N s) (fun i => V s * grazingUnitRadius y i))
    (hv : HasDerivAt (fun s => N s / ψ s ^ 2) dv 0)
    (hV : HasDerivAt V dV 0) :
    HasDerivAt (fun s => ScalarModel.Stations.coneFrequency (g s) t y p)
      (‖p‖ * dv - dV * ⟪grazingUnitRadius y,p⟫_ℝ) 0 := by
  have h := ((hv.mul_const ‖p‖).sub (hV.mul_const ⟪grazingUnitRadius y,p⟫_ℝ)).congr_of_eventuallyEq
    (f₁ := fun s => ScalarModel.Stations.coneFrequency (g s) t y p) (by
      filter_upwards [hψ, hN, hg] with s hs hNs hgs
      exact pilotGrazing_coneFrequency_of_ADM hs hNs hgs)
  simpa only [mul_comm dv ‖p‖] using h

/-- The scaled derivative in the geometric frame at the fixed ray
centre. The term on the reflected packet is the derivative of the
ordinary-frame squeeze with the at-centre normalization held fixed. -/
def frozenRate (b d : ℝ) (f : Amp) : Amp :=
  (-(b : ℂ) * Complex.I) • f + ((d : ℂ) * Complex.I) • realMate f

private theorem amplitude_frozenRate (b d : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (frozenRate b d f) :=
  amplitude_add (amplitude_smul _ hf) (amplitude_smul _ (mate_valid hf))

/-- The off-diagonal derivatives act on the two quadratures with the
correct opposite rotation signs and retain the shift's original sign. -/
theorem frozenRate_quadratures (r v dv dlog σ : ℝ) (f : Amp) :
    frozenRate (r * dv - σ) (r * v * dlog) f =
      ((r * (dv + v * dlog) : ℝ) : ℂ) • imagQuadrature f +
      (-(↑(r * (dv - v * dlog)) : ℂ) * Complex.I) • realQuadrature f +
      ((σ : ℂ) * Complex.I) • f := by
  ext k i
  simp only [frozenRate, imagQuadrature, realQuadrature, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The frozen action uses the derivatives of the original symbol's two
coefficients and the signed shift, with the frame fixed at the centre. -/
theorem grazing_frozen_action_of_symbol_derivatives {v lam shift : ℝ → ℝ}
    {dv dlam dshift : ℝ} (hv : HasDerivAt v dv 0) (hlam : HasDerivAt lam dlam 0)
    (hlam₀ : 0 < lam 0) (hs : HasDerivAt shift dshift 0) (r : ℝ) (f : Amp) :
    let dlog := deriv (fun s => Real.log (lam s)) 0
    frozenRate (r * dv - dshift) (r * v 0 * dlog) f =
      (((r * deriv (fun s => (v s * lam s) / lam 0) 0 : ℝ) : ℂ)) • imagQuadrature f +
      (-(↑(r * deriv (fun s => (v s / lam s) * lam 0) 0) : ℂ) *
        Complex.I) • realQuadrature f +
      ((↑(deriv shift 0) : ℂ) * Complex.I) • f := by
  obtain ⟨h₁, h₂, hlog⟩ := grazing_symbol_offDiagonal_derivative hv hlam hlam₀
  dsimp only
  rw [h₁.deriv, h₂.deriv, hlog.deriv, hs.deriv]
  exact frozenRate_quadratures r (v 0) dv (dlam / lam 0) dshift f

/-- The exact frozen rate in the tested pairing. -/
theorem ordinaryPacket_frozenRate_pair {lam b d : ℝ} (hlam : 0 < lam) {f : Amp}
    (hf : Amplitude f) :
    (pairAmp (ordinaryPacket lam f) (ordinaryPacket lam (frozenRate b d f))).im =
      -b * (normAmp f)^2 + d * (pairAmp f (realMate f)).re := by
  rw [ordinaryPacket_pair_im hlam hf (amplitude_frozenRate b d hf), frozenRate,
    pair_add_right (amplitude_smul _ hf) (amplitude_smul _ (mate_valid hf)) hf,
    pair_smul_right, pair_smul_right, pair_norm_sq hf, ← Complex.ofReal_pow]
  simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    mul_one, sub_zero, add_zero, zero_add, neg_zero]

/-- The log-metric term tests the difference of the two quadrature
masses. The speed and shift test their sum. -/
theorem ordinaryPacket_frozenRate_masses {lam b d : ℝ} (hlam : 0 < lam) {f : Amp}
    (hf : Amplitude f) :
    (pairAmp (ordinaryPacket lam f) (ordinaryPacket lam (frozenRate b d f))).im =
      -b * ((normAmp (realQuadrature f))^2 + (normAmp (imagQuadrature f))^2) +
      d * ((normAmp (realQuadrature f))^2 - (normAmp (imagQuadrature f))^2) := by
  obtain ⟨hR, hI⟩ := grazing_quadrature_masses hf
  rw [ordinaryPacket_frozenRate_pair hlam hf, hR, hI]
  ring

/-- Finite reflected-carrier overlap and total mass defect bound the
individual errors in the two quadratures. -/
theorem grazing_quadrature_mass_error {f : Amp} (hf : Amplitude f) {em er : ℝ}
    (hm : |(normAmp f)^2 - 1| ≤ em) (hr : |(pairAmp f (realMate f)).re| ≤ er) :
    |(normAmp (realQuadrature f))^2 - 1/2| ≤ (em+er)/2 ∧
    |(normAmp (imagQuadrature f))^2 - 1/2| ≤ (em+er)/2 := by
  obtain ⟨hR, hI⟩ := grazing_quadrature_masses hf
  rw [hR, hI]
  constructor
  · rw [show ((normAmp f)^2 + (pairAmp f (realMate f)).re) / 2 - 1/2 =
      (((normAmp f)^2 - 1) + (pairAmp f (realMate f)).re) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
      (div_le_div_of_nonneg_right (add_le_add hm hr) (by norm_num))
  · rw [show ((normAmp f)^2 - (pairAmp f (realMate f)).re) / 2 - 1/2 =
      (((normAmp f)^2 - 1) - (pairAmp f (realMate f)).re) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)).trans
      (div_le_div_of_nonneg_right (add_le_add hm hr) (by norm_num))

/-- Stability of the physical skew under input and velocity freezing.
The velocity budget can be the sum of a scaled lower-order generator
remainder and the coefficient and frequency freezing remainder. -/
theorem grazing_frozen_pair_error {u v u₀ v₀ : Amp}
    (hu : Amplitude u) (hv : Amplitude v) (hu₀ : Amplitude u₀) (hv₀ : Amplitude v₀)
    {ep ev : ℝ} (hp : normAmp (u-u₀) ≤ ep) (he : normAmp (v-v₀) ≤ ev) :
    |(pairAmp u v).im - (pairAmp u₀ v₀).im| ≤
      ep * (normAmp v₀ + ev) + normAmp u₀ * ev := by
  have hV : normAmp v ≤ normAmp v₀ + ev := by
    rw [← ampLp_norm (amplitude_sub hv hv₀), ampLp_sub hv hv₀] at he
    rw [← ampLp_norm hv, ← ampLp_norm hv₀]
    calc
      ‖ampLp v‖ = ‖ampLp v₀ + (ampLp v - ampLp v₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ampLp v₀‖ + ‖ampLp v - ampLp v₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right he _
  have hsplit : (pairAmp u v).im - (pairAmp u₀ v₀).im =
      (pairAmp (u-u₀) v).im + (pairAmp u₀ (v-v₀)).im := by
    rw [← ampLp_inner hu hv, ← ampLp_inner hu₀ hv₀,
      ← ampLp_inner (amplitude_sub hu hu₀) hv,
      ← ampLp_inner hu₀ (amplitude_sub hv hv₀), ampLp_sub hu hu₀, ampLp_sub hv hv₀,
      inner_sub_left, inner_sub_right]
    simp only [Complex.sub_im]
    ring
  have hterm₁ := (Complex.abs_im_le_norm (pairAmp (u-u₀) v)).trans
    (pair_bound (amplitude_sub hu hu₀) hv)
  have hterm₂ := (Complex.abs_im_le_norm (pairAmp u₀ (v-v₀))).trans
    (pair_bound hu₀ (amplitude_sub hv hv₀))
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add (hterm₁.trans ?_) (hterm₂.trans ?_))
  · exact mul_le_mul hp hV (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hp)
  · exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)

/-- Compare the actual selected gradient jet in the chronological
integral with the differentiated, frozen radial principal symbol. The
two errors are in the physical order-zero amplitude norm after `toAmp`. -/
theorem grazing_scaled_omega_error {c : Constants} (F : EinsteinFlow c)
    (Y a z f : Amp) {κ lam b d ep ev em er : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : Amplitude f) (hz : Amplitude (toAmp c z))
    (hg : Amplitude (toAmp c (vectorField (gradientRate F Y a z))))
    (hp : normAmp (toAmp c z - ordinaryPacket lam f) ≤ ep)
    (he : normAmp (((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField (gradientRate F Y a z)) -
      ordinaryPacket lam (frozenRate b d f)) ≤ ev)
    (hm : |(normAmp f)^2 - 1| ≤ em) (hr : |(pairAmp f (realMate f)).re| ≤ er) :
    let Ω := 2 * (pairAmp (toAmp c z) (toAmp c (vectorField (gradientRate F Y a z)))).im
    |-Ω / (2 * κ) - b| ≤
      ep * (normAmp (ordinaryPacket lam (frozenRate b d f)) + ev) +
        normAmp (ordinaryPacket lam f) * ev + (|b| * em + |d| * er) := by
  let u := toAmp c z
  let v := toAmp c (vectorField (gradientRate F Y a z))
  let u₀ := ordinaryPacket lam f
  let v₀ := ordinaryPacket lam (frozenRate b d f)
  have h := grazing_frozen_pair_error hz (amplitude_smul ((κ⁻¹ : ℝ) : ℂ) hg)
    (amplitude_ordinaryPacket lam hf) (amplitude_ordinaryPacket lam (amplitude_frozenRate b d hf)) hp he
  change |(pairAmp u (((κ⁻¹ : ℝ) : ℂ) • v)).im - (pairAmp u₀ v₀).im| ≤ _ at h
  have hscale : (pairAmp u (((κ⁻¹ : ℝ) : ℂ) • v)).im = (pairAmp u v).im / κ := by
    rw [pair_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, div_eq_mul_inv, mul_comm]
  have hm' : |-(pairAmp u₀ v₀).im - b| ≤ |b| * em + |d| * er := by
    change |-(pairAmp (ordinaryPacket lam f) (ordinaryPacket lam (frozenRate b d f))).im - b| ≤ _
    rw [ordinaryPacket_frozenRate_pair hlam hf,
      show -(-b * (normAmp f)^2 + d * (pairAmp f (realMate f)).re) - b =
        b * ((normAmp f)^2 - 1) - d * (pairAmp f (realMate f)).re by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hr (abs_nonneg _)))
  intro Ω
  change |-(2 * (pairAmp u v).im) / (2 * κ) - b| ≤ _
  rw [show -(2 * (pairAmp u v).im) / (2 * κ) - b =
    -((pairAmp u v).im / κ - (pairAmp u₀ v₀).im) + (-(pairAmp u₀ v₀).im - b) by
      field_simp
      ring]
  rw [hscale] at h
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add h hm')

/-- A Lipschitz coefficient can be frozen at the centre at the cost of
the actual first spatial or frequency moment of the packet. -/
theorem grazing_coefficient_freeze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Space3 → ℝ} {u : Space3 → E} (y : Space3) {L : ℝ} (hL : 0 ≤ L)
    (hu : MemLp (fun x => dist x y * ‖u x‖) 2 volume)
    (hA : ∀ x, |A x - A y| ≤ L * dist x y) :
    lpNorm (fun x => (A x - A y) • u x) 2 volume ≤
      L * lpNorm (fun x => dist x y * ‖u x‖) 2 volume := by
  refine (lpNorm_mono_real (hu.const_mul L) (fun x => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  · change lpNorm (L • (fun x => dist x y * ‖u x‖)) 2 volume = _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hL]

/-- The chronological skew reduces to the parameter derivative of the
actual cone symbol, with the contracted Hessian evaluated on the same
input. The two velocity budgets isolate the lower-order generator and
the freezing of its principal action. -/
theorem grazing_scaled_omega_cone_derivative {c : Constants} (F : EinsteinFlow c)
    (Y a z f principal : Amp) {g : ℝ → Metric4} {t : ℝ} {y p : Space3}
    {ψ N V : ℝ → ℝ} {dψ dv dV κ ep eLower eFreeze em er : ℝ}
    (hκ : 0 < κ) (hψ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < ψ s)
    (hN : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < N s)
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), g s (t,y) =
      assemble (ψ s ^ 4 • (1 : Mat3)) (N s) (fun i => V s * grazingUnitRadius y i))
    (hψ' : HasDerivAt ψ dψ 0)
    (hv : HasDerivAt (fun s => N s / ψ s ^ 2) dv 0) (hV : HasDerivAt V dV 0)
    (hf : Amplitude f) (hz : Amplitude (toAmp c z)) (hP : Amplitude principal)
    (hY : Amplitude (toAmp c (vectorField (gradientRate F Y a z))))
    (hp : normAmp (toAmp c z - ordinaryPacket (ψ 0 ^ 4) f) ≤ ep)
    (hLower : normAmp (((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField (gradientRate F Y a z)) -
      principal) ≤ eLower)
    (hFreeze :
      let b := ‖p‖ * dv - dV * ⟪grazingUnitRadius y,p⟫_ℝ
      let d := ‖p‖ * (N 0 / ψ 0 ^ 2) * deriv (fun s => Real.log (ψ s ^ 4)) 0
      normAmp (principal - ordinaryPacket (ψ 0 ^ 4) (frozenRate b d f)) ≤ eFreeze)
    (hm : |(normAmp f)^2 - 1| ≤ em) (hr : |(pairAmp f (realMate f)).re| ≤ er) :
    let Ω := 2 * (pairAmp (toAmp c z) (toAmp c (vectorField (gradientRate F Y a z)))).im
    let b := deriv (fun s => ScalarModel.Stations.coneFrequency (g s) t y p) 0
    let d := ‖p‖ * (N 0 / ψ 0 ^ 2) * deriv (fun s => Real.log (ψ s ^ 4)) 0
    let v₀ := ordinaryPacket (ψ 0 ^ 4) (frozenRate b d f)
    |-Ω / (2 * κ) - b| ≤ ep * (normAmp v₀ + (eLower + eFreeze)) +
        normAmp (ordinaryPacket (ψ 0 ^ 4) f) * (eLower + eFreeze) + (|b| * em + |d| * er) ∧
    deriv (fun s => Real.log (ψ s ^ 4)) 0 = (4 * ψ 0 ^ 3 * dψ) / ψ 0 ^ 4 := by
  have hψ₀ : 0 < ψ 0 := hψ.self_of_nhds
  have hlam : 0 < ψ 0 ^ 4 := pow_pos hψ₀ _
  have hb := (grazing_cone_derivative (p := p) hψ hN hg hv hV).deriv
  have hlam' : HasDerivAt (fun s => ψ s ^ 4) (4 * ψ 0 ^ 3 * dψ) 0 :=
    hψ'.pow 4
  have hlog := (grazing_symbol_offDiagonal_derivative hv hlam' hlam).2.2.deriv
  intro Ω b d v₀
  have hb' : b = ‖p‖ * dv - dV * ⟪grazingUnitRadius y,p⟫_ℝ := hb
  have hFr : normAmp (principal - v₀) ≤ eFreeze := by simpa only [v₀, hb', d] using hFreeze
  let v := (((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField (gradientRate F Y a z)))
  have hAv : Amplitude v := amplitude_smul _ hY
  have hA₀ : Amplitude v₀ := amplitude_ordinaryPacket _ (amplitude_frozenRate _ _ hf)
  have hE : normAmp (v-v₀) ≤ eLower + eFreeze := by
    change normAmp (v-principal) ≤ eLower at hLower
    rw [← ampLp_norm (amplitude_sub hAv hA₀), ampLp_sub hAv hA₀]
    rw [← ampLp_norm (amplitude_sub hAv hP), ampLp_sub hAv hP] at hLower
    rw [← ampLp_norm (amplitude_sub hP hA₀), ampLp_sub hP hA₀] at hFr
    calc
      _ = ‖(ampLp v - ampLp principal) + (ampLp principal - ampLp v₀)‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hLower hFr)
  exact ⟨grazing_scaled_omega_error F Y a z f hκ hlam hf hz hY hp hE hm hr, hlog⟩

end QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
