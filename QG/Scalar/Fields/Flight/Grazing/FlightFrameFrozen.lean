import QG.Scalar.Fields.Flight.Grazing.FlightGrazingDifference
import QG.Scalar.Geometry.Flow.TangentLaws
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingBand
import QG.Scalar.Fields.Slices.SliceProbeEnergy

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

set_option autoImplicit false

open scoped ComplexConjugate

open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option maxHeartbeats 1300000 in
theorem flight_frame_frozen (c : Constants) {M l lam : ℝ} (hM : 1 ≤ M) (hl : 16 ≤ l)
    (hs : Real.sqrt lam ≤ M) (hi : (Real.sqrt lam)⁻¹ ≤ M)
    {u : Amp} (hu : Amplitude u) (hu' : normAmp u ≤ M)
    (hBand : ∀ k : Space3, u k ≠ 0 → l^2/4 ≤ ‖k‖ ∧ ‖k‖ ≤ 3*l^2) (q : ℝ) :
    let w := toEnergy c (ordinaryPacket lam u)
    let v := (l^2*q) • ordinaryPacket lam (-Complex.I • u)
    let z := flightGrazingFrozen c (l^2) lam q 0 u
    X 2 w ∧ normAmp w ≤ (4 * Real.sqrt c.hbar * M^2) * l ∧
    Amplitude v ∧ {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator v = v ∧
    Amplitude z ∧ toEnergy c v =ᵐ[volume] vectorField z ∧
    ∀ k : Space3, ‖k‖ < l^2/4 → w k = 0 ∧ z k = 0 := by
  intro w v z
  let S : Set Space3 := {k | l^2/4 ≤ ‖k‖ ∧ ‖k‖ ≤ 3*l^2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  let p := ordinaryPacket lam u
  let d := ordinaryPacket lam (-Complex.I • u)
  have hOff (a : ℂ) (k : Space3) (hk : k ∉ S) : ordinaryPacket lam (a • u) k = 0 := by
    have hu₀ : u k = 0 := by
      by_contra h
      exact hk (hBand k h)
    have hu₁ : u (-k) = 0 := by
      by_contra h
      apply hk
      change l^2/4 ≤ ‖k‖ ∧ ‖k‖ ≤ 3*l^2
      simpa only [norm_neg] using hBand (-k) h
    funext i
    simp [ordinaryPacket, realMate, Pi.smul_apply, hu₀, hu₁]
  have hpOff (k : Space3) (hk : k ∉ S) : p k = 0 := by
    simpa only [p, one_smul] using hOff (1 : ℂ) k hk
  have hvOff (k : Space3) (hk : k ∉ S) : v k = 0 := by
    have hdOff : d k = 0 := hOff (-Complex.I) k hk
    change (l^2*q) • d k = 0
    rw [hdOff, smul_zero]
  obtain ⟨hp, hpNorm⟩ := packet_bound hs hi hu
  have hv : Amplitude v := by
    change Amplitude ((l^2*q) • d)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact amplitude_smul _ (packet_bound hs hi (amplitude_smul (-Complex.I) hu)).1

  have hWeight {a : Amp} (ha : Amplitude a) (haOff : ∀ k ∉ S, a k = 0)
      {η : Space3 → ℝ} (hm : Measurable η) {B : ℝ} (hB : 0 ≤ B)
      (hDom : ∀ k ∈ S, |η k| ≤ B) :
      Amplitude (weightedAmp a η) ∧ normAmp (weightedAmp a η) ≤ B * normAmp a := by
    have hX : X 0 a := by simpa only [X, xWeight_zero_eq] using ha
    have he : weightedAmp a (S.indicator η) = weightedAmp a η := by
      funext k
      change S.indicator η k • a k = η k • a k
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
      · rw [haOff k hk, smul_zero, smul_zero]
    have hBound (k : Space3) : |S.indicator η k| ≤ B * bracket k^0 := by
      rw [pow_zero, mul_one]
      by_cases hk : k ∈ S
      · simpa only [indicator_of_mem hk] using hDom k hk
      · simpa only [indicator_of_notMem hk, abs_zero] using hB
    rw [← he]
    simpa only [xNorm_zero_eq_normAmp] using
      weighted_amplitude_of_X hX (hm.indicator hS) hBound

  let e (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let U := 2 * Real.sqrt c.hbar * l
  have heM : Measurable e := by dsimp only [e]; fun_prop
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 16).trans_le hl
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have heUpper (k : Space3) (hk : k ∈ S) : e k ≤ U := by
    have hk' : ‖k‖ ≤ 3*l^2 := hk.2
    have hroot : Real.sqrt ‖k‖ ≤ 2*l := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [hk', sq_nonneg l]⟩
    change Real.sqrt (c.hbar * ‖k‖) ≤ U
    rw [Real.sqrt_mul c.quantum.le]
    exact (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)).trans_eq (by dsimp only [U]; ring)
  have hNW : normAmp w ≤ (4 * Real.sqrt c.hbar * M^2) * l := by
    have hN := (hWeight hp hpOff heM hU (fun k hk => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact heUpper k hk)).2
    change normAmp w ≤ U * normAmp p at hN
    calc
      _ ≤ U * normAmp p := hN
      _ ≤ U * ((2*M)*M) :=
        mul_le_mul_of_nonneg_left (hpNorm.trans (mul_le_mul_of_nonneg_left hu' (by positivity))) hU
      _ = _ := by dsimp only [U]; ring
  have hW : X 2 w := by
    let η (k : Space3) := bracket k^2 * e k
    have hη : Measurable η := by dsimp only [η, e, bracket]; fun_prop
    have hBR : 0 ≤ (1 + (3*l^2)^2) * U := mul_nonneg (by positivity) hU
    have hDom (k : Space3) (hk : k ∈ S) : |η k| ≤ (1 + (3*l^2)^2) * U := by
      have hBracket : bracket k^2 = 1 + ‖k‖^2 := Real.sq_sqrt (by positivity)
      have hk' : ‖k‖ ≤ 3*l^2 := hk.2
      change |bracket k^2 * e k| ≤ _
      rw [hBracket, abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
      exact mul_le_mul (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hk' 2))
        (heUpper k hk) (Real.sqrt_nonneg _) (by positivity)
    have he : xWeight 2 w = weightedAmp p η := by
      funext k
      simp only [w, p, η, e, xWeight, toEnergy, weightedAmp, smul_smul]
    change Amplitude (xWeight 2 w)
    rw [he]
    exact (hWeight hp hpOff hη hBR hDom).1

  let D : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hSub : S ⊆ D := by
    have hlsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hl 2
    have hLower : 1 ≤ l^2/4 := by nlinarith only [hlsq]
    have hUpper : 3*l^2 ≤ l^4 := by
      calc
        _ ≤ l^2 * l^2 := mul_le_mul_of_nonneg_right (by nlinarith only [hlsq]) (sq_nonneg l)
        _ = _ := by ring
    exact fun k hk => ⟨hLower.trans hk.1, hk.2.trans hUpper⟩
  have hCut : D.indicator v = v := by
    funext k
    by_cases hk : k ∈ D
    · exact indicator_of_mem hk _
    · rw [indicator_of_notMem hk, hvOff k (fun h => hk (hSub h))]

  have hOrd : ordinaryPacket lam (frozenRate q 0 u) = q • d := by
    have hRate : frozenRate q 0 u = q • (-Complex.I • u) := by
      funext k i
      simp only [frozenRate, Complex.ofReal_zero, zero_mul, zero_smul, add_zero,
        Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [hRate]
    funext k i
    simp only [d, ordinaryPacket, realMate, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  have hZ : z = (Complex.I * (c.hbar : ℂ)) • toAmp c v := by
    dsimp only [z, flightGrazingFrozen]
    rw [hOrd]
    funext k i
    simp only [v, d, toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  let E := Real.sqrt (c.hbar * (l^2/4))
  have hE : 0 < E := Real.sqrt_pos.2 (mul_pos c.quantum (by positivity))
  have hvInv : Amplitude (toAmp c v) := by
    refine (hWeight hv hvOff heM.inv (inv_nonneg.mpr hE.le) ?_).1
    intro k hk
    have heLo : E ≤ e k := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk.1 c.quantum.le)
    change |(e k)⁻¹| ≤ E⁻¹
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ hE heLo
  have hz : Amplitude z := hZ.symm ▸ amplitude_smul _ hvInv

  have hVel : toEnergy c v = vectorField z := by
    rw [hZ]
    funext k i
    by_cases hk : k = 0
    · simp [hk, toEnergy, weightedAmp, vectorField, Pi.smul_apply]
    · have hePos : 0 < e k := Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.2 hk))
      have heNe : (e k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hePos.ne'
      have heSq : (e k : ℂ)^2 = (c.hbar : ℂ) * (‖k‖ : ℂ) := by
        exact_mod_cast (Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)))
      change (e k : ℂ) * v k i = -Complex.I * (‖k‖ : ℂ) *
        ((Complex.I * (c.hbar : ℂ)) * ((((e k)⁻¹ : ℝ) : ℂ) * v k i))
      rw [Complex.ofReal_inv]
      calc
        _ = (e k : ℂ)^2 * ((e k : ℂ)⁻¹ * v k i) := by field_simp [heNe]
        _ = (-Complex.I * Complex.I) * ((c.hbar : ℂ) * (‖k‖ : ℂ)) *
            ((e k : ℂ)⁻¹ * v k i) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, heSq]
        _ = _ := by ring

  refine ⟨hW, hNW, hv, hCut, hz, Filter.EventuallyEq.of_eq hVel, ?_⟩
  intro k hk
  have hkS : k ∉ S := fun h => (not_le_of_gt hk) h.1
  constructor
  · change e k • p k = 0
    rw [hpOff k hkS, smul_zero]
  · rw [hZ]
    change (Complex.I * (c.hbar : ℂ)) • ((e k)⁻¹ • v k) = 0
    rw [hvOff k hkS, smul_zero, smul_zero]

end QG.Scalar.Fields
