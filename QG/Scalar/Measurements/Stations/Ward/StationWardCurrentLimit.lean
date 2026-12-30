import QG.Scalar.Measurements.Stations.Ward.StationWardSigmaCost
import QG.Scalar.Measurements.Stations.Ward.StationWardForm
import QG.Scalar.Measurements.Stations.Ward.StationWardSmooth
import QG.Scalar.Measurements.Stations.Ward.StationWardTestLimit

/-! The signed comparison before the positive energy and norm estimates.
One smooth quadrature suffices. Only a qualitative finite-order price at
the given mark is used to pass between the two dense domains. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Fields
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {b d : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}
  {ι : Type} {r : ι → Profile} {y : ι → Amp}

/-- On a fixed compact cut s, replace its affine data by a compact-source
read r i. Test the resulting error on a cut v with a known amplitude u. -/
private theorem wardCurrentApprox (hd : 0 < d) {K L : ℝ} (hK : 0 ≤ K)
    (hr : ∀ i, energyDomain true d (r i)) (hy : ∀ i, Amplitude (y i))
    (smooth : ∀ i, SmoothEnergy (y i))
    (dense : ∀ G, energyDomain true d G → ∀ ε > (0:ℝ),
      ∃ i, energyForm true d (r i-G) < ENNReal.ofReal ε)
    (skew : ∀ i k, 2 * (pairAmp (y i) (y k)).im = faceSigma d (r i) (r k))
    (T : Amp → FaceAffineL2 d)
    (test : ∀ i f, Annular f → (pairAmp f (y i)).im = ⟪facePosition hd (hr i),T f⟫_ℝ)
    {j : ℕ} (price : ∀ i w, |(pairAmp (amplitude c.hbar w) (y i)).im| ≤
      K * ‖faceEnergy (hr i)‖ * xNorm j (energyData c w))
    (X : Label → StationCutList b S P) (G : StationCutList b S P → Profile)
    (chart : ∀ z, StationCauchyTest true z → ∃ hG : energyDomain true d (G z),
      ‖faceEnergy hG‖ ≤ L * ‖z‖ ∧ ∀ w : Label, Annular (amplitude c.hbar w) →
        (X w).form z = -2 * ⟪facePosition hd hG,T (amplitude c.hbar w)⟫_ℝ)
    (form : ∀ z, StationCauchyTest true z → ∀ v, StationCauchyTest true v →
      z.form v = -faceSigma d (G z) (G v))
    {v : StationCutList b S P} (hv : v ∈ closure {w | StationCauchyTest true w})
    {u : Amp} (hu : Amplitude u)
    (read : ∀ w : Label, Annular (amplitude c.hbar w) →
      (X w).form v = -2 * (pairAmp (amplitude c.hbar w) u).im)
    {s : StationCutList b S P} (hs : StationCauchyTest true s)
    (hG : energyDomain true d (G s)) (i : ι) :
    |-2 * (pairAmp (y i) u).im - s.form v| ≤
      (2*d * dist (faceEnergy (hr i)) (faceEnergy hG)) * L * ‖v‖ := by
  have hQ : Continuous (fun z : StationCutList b S P => s.form z) :=
    (StationCutList.continuous_form b S P).comp (continuous_const.prodMk continuous_id)
  apply stationWardTestLimit X hv hu read (hy i) (smooth i) _ hQ (j := j) (M := 2*K)
  intro z hz w hw
  obtain ⟨hZ,size,hX⟩ := chart z hz
  let f := amplitude c.hbar w
  let B := 2*K*xNorm j (energyData c w - toEnergy c (y i)) +
    2*d * dist (faceEnergy (hr i)) (faceEnergy hG)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hK) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) dist_nonneg)
  have estimate (k : ι) :
      |-2 * (pairAmp f (y k)).im - -faceSigma d (G s) (r k)| ≤ B * ‖faceEnergy (hr k)‖ := by
    have hp := stationWardApproxCost (hy k) (mul_nonneg hK (norm_nonneg _))
      (price k) w (hy i) (smooth i)
    have hσ := stationWardSigmaCost hd (hr i) hG (hr k)
    rw [← skew i k] at hσ
    change |(pairAmp f (y k)).im - (pairAmp (y i) (y k)).im| ≤ _ at hp
    unfold B
    rw [abs_le] at hp hσ ⊢
    constructor <;> linarith only [hp.1,hp.2,hσ.1,hσ.2]
  obtain ⟨k,hk⟩ := faceEnergy_approx hd hr dense hZ
  have hPair : Tendsto (fun n => (pairAmp f (y (k n))).im) atTop
      (𝓝 ⟪facePosition hd hZ,T f⟫_ℝ) :=
    ((facePosition_tendsto hd hZ (fun n => hr (k n)) hk).inner (𝕜 := ℝ) tendsto_const_nhds).congr
      (fun n => (test (k n) f hw).symm)
  have hSigma := faceSigma_tendsto hd hG hZ (fun _ => hG) (fun n => hr (k n))
    tendsto_const_nhds hk
  rw [hX w hw,form s hs z hz]
  exact (le_of_tendsto_of_tendsto' (((hPair.const_mul (-2)).sub hSigma.neg).abs)
    (hk.norm.const_mul B) (fun n => estimate (k n))).trans
      ((mul_le_mul_of_nonneg_left size hB).trans_eq (mul_assoc B L ‖z‖).symm)

/-- Annular readings of two zero-rim cuts determine their signed form.
The bound used to pass to the limit may depend on the cone and the order. -/
theorem stationWardCurrentLimit (hd : 0 < d) {K L : ℝ} (hK : 0 ≤ K)
    (hr : ∀ i, energyDomain true d (r i)) (hy : ∀ i, Amplitude (y i))
    (smooth : ∀ i, SmoothEnergy (y i))
    (dense : ∀ G, energyDomain true d G → ∀ ε > (0:ℝ),
      ∃ i, energyForm true d (r i-G) < ENNReal.ofReal ε)
    (skew : ∀ i k, 2 * (pairAmp (y i) (y k)).im = faceSigma d (r i) (r k))
    (T : Amp → FaceAffineL2 d)
    (test : ∀ i f, Annular f → (pairAmp f (y i)).im = ⟪facePosition hd (hr i),T f⟫_ℝ)
    {j : ℕ} (price : ∀ i w, |(pairAmp (amplitude c.hbar w) (y i)).im| ≤
      K * ‖faceEnergy (hr i)‖ * xNorm j (energyData c w))
    (X : Label → StationCutList b S P) (G : StationCutList b S P → Profile)
    (chart : ∀ z, StationCauchyTest true z → ∃ hG : energyDomain true d (G z),
      ‖faceEnergy hG‖ ≤ L * ‖z‖ ∧ ∀ w : Label, Annular (amplitude c.hbar w) →
        (X w).form z = -2 * ⟪facePosition hd hG,T (amplitude c.hbar w)⟫_ℝ)
    (form : ∀ z, StationCauchyTest true z → ∀ v, StationCauchyTest true v →
      z.form v = -faceSigma d (G z) (G v))
    {z v : StationCutList b S P}
    (hz : z ∈ closure {w | StationCauchyTest true w})
    (hv : v ∈ closure {w | StationCauchyTest true w})
    {a u : Amp} (ha : Amplitude a) (hu : Amplitude u) (su : SmoothEnergy u)
    (read : ∀ w : Label, Annular (amplitude c.hbar w) →
      (X w).form z = -2 * (pairAmp (amplitude c.hbar w) a).im ∧
      (X w).form v = -2 * (pairAmp (amplitude c.hbar w) u).im) :
    z.form v = -2 * (pairAmp a u).im := by
  have hQ : Continuous (fun s : StationCutList b S P => -s.form v) :=
    ((StationCutList.continuous_form b S P).comp (continuous_id.prodMk continuous_const)).neg
  have bound (s : StationCutList b S P) (hs : StationCauchyTest true s)
      (w : Label) (hw : Annular (amplitude c.hbar w)) :
      |(X w).form s - -s.form v| ≤
        (2*K * xNorm j (energyData c w - toEnergy c u) + 0) * L * ‖s‖ := by
    obtain ⟨hG,size,hX⟩ := chart s hs
    let f := amplitude c.hbar w
    let B := 2*K * xNorm j (energyData c w - toEnergy c u)
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two hK) (Real.sqrt_nonneg _)
    have estimate (i : ι) :
        |-2 * (pairAmp f (y i)).im - -s.form v| ≤
          B * ‖faceEnergy (hr i)‖ +
            (2*d * dist (faceEnergy (hr i)) (faceEnergy hG)) * L * ‖v‖ := by
      have hp := stationWardApproxCost (hy i) (mul_nonneg hK (norm_nonneg _))
        (price i) w hu su
      have hσ := wardCurrentApprox hd hK hr hy smooth dense skew T test price X G chart form
        hv hu (fun w hw => (read w hw).2) hs hG i
      rw [← pair_conj u (y i),Complex.conj_im] at hσ
      change |(pairAmp f (y i)).im - (pairAmp u (y i)).im| ≤ _ at hp
      unfold B
      rw [abs_le] at hp hσ ⊢
      constructor <;> linarith only [hp.1,hp.2,hσ.1,hσ.2]
    obtain ⟨i,hi⟩ := faceEnergy_approx hd hr dense hG
    have hPair : Tendsto (fun n => (pairAmp f (y (i n))).im) atTop
        (𝓝 ⟪facePosition hd hG,T f⟫_ℝ) :=
      ((facePosition_tendsto hd hG (fun n => hr (i n)) hi).inner (𝕜 := ℝ) tendsto_const_nhds).congr
        (fun n => (test (i n) f hw).symm)
    have err := (((tendsto_iff_dist_tendsto_zero.mp hi).const_mul (2*d)).mul_const L).mul_const ‖v‖
    have result := le_of_tendsto_of_tendsto'
      (((hPair.const_mul (-2)).sub_const (-s.form v)).abs)
      ((hi.norm.const_mul B).add err) (fun n => estimate (i n))
    rw [mul_zero,zero_mul,zero_mul,add_zero] at result
    rw [hX w hw,add_zero]
    exact result.trans ((mul_le_mul_of_nonneg_left size hB).trans_eq (mul_assoc B L ‖s‖).symm)
  have finalCost := stationWardTestLimit X hz ha (fun w hw => (read w hw).1) hu su _ hQ bound
  rw [zero_mul,zero_mul,abs_nonpos_iff,sub_eq_zero,← pair_conj a u,Complex.conj_im] at finalCost
  linarith only [finalCost]

end QG.Scalar.Measurements.Stations
