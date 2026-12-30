import QG.Scalar.Measurements.Stations.Ward.StationWardCurrentLimit
import QG.Scalar.Measurements.Stations.Ward.StationWardPair
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! The price and real linearity of a Ward cut reading extend to the compact-cut closure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Fields
open QG.Scalar.Geometry (xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma
open private annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis

theorem stationWardCutLimit {c : Constants} {b d : ℝ} (hd : 0 < d)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex} {K L : ℝ} (hK : 0 ≤ K)
    {ι : Type} {r : ι → Profile} {y : ι → Amp}
    (hr : ∀ i, energyDomain true d (r i)) (hy : ∀ i, Amplitude (y i))
    (dense : ∀ G, energyDomain true d G → ∀ ε > (0:ℝ),
      ∃ i, energyForm true d (r i-G) < ENNReal.ofReal ε)
    (T : Amp → FaceAffineL2 d)
    (test : ∀ i f, Annular f → (pairAmp f (y i)).im = ⟪facePosition hd (hr i),T f⟫_ℝ)
    {j : ℕ} (price : ∀ i f, Annular f → |(pairAmp f (y i)).im| ≤
      K * ‖faceEnergy (hr i)‖ * xNorm j (toEnergy c f))
    (X : Amp → StationCutList b S P) (G : StationCutList b S P → Profile)
    (chart : ∀ z, StationCauchyTest true z → ∃ hG : energyDomain true d (G z),
      ‖faceEnergy hG‖ ≤ L * ‖z‖ ∧ ∀ f, Annular f →
        (X f).form z = -2 * ⟪facePosition hd hG,T f⟫_ℝ)
    {z : StationCutList b S P} (hz : z ∈ closure {q | StationCauchyTest true q}) :
    (∀ f, Annular f → |(X f).form z| ≤ 2*K*L*‖z‖ * xNorm j (toEnergy c f)) ∧
    ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      (X (f + t • g)).form z = (X f).form z + t * (X g).form z := by
  have hAnnular {f g : Amp} (hf : Annular f) (hg : Annular g) (t : ℝ) :
      Annular (f + t • g) := annular_add hf (annular_const_smul t hg)
  have hCompact (v : StationCutList b S P) (hv : StationCauchyTest true v) :
      (∀ f, Annular f → |(X f).form v| ≤ 2*K*L*‖v‖ * xNorm j (toEnergy c f)) ∧
      ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
        (X (f + t • g)).form v = (X f).form v + t * (X g).form v := by
    obtain ⟨hG, hSize, hRead⟩ := chart v hv
    obtain ⟨i, hi⟩ := faceEnergy_approx hd hr dense hG
    let Q (f : Amp) (n : ℕ) : ℝ := -2 * (pairAmp f (y (i n))).im
    have hLimit (f : Amp) (hf : Annular f) : Tendsto (Q f) atTop (𝓝 ((X f).form v)) := by
      rw [hRead f hf]
      have hPosition := facePosition_tendsto hd hG (fun n => hr (i n)) hi
      have hPair : Tendsto (fun n => (pairAmp f (y (i n))).im) atTop
          (𝓝 ⟪facePosition hd hG,T f⟫_ℝ) :=
        (hPosition.inner (𝕜 := ℝ) tendsto_const_nhds).congr
          (fun n => (test (i n) f hf).symm)
      exact hPair.const_mul (-2:ℝ)
    constructor
    · intro f hf
      have hBound (n : ℕ) : |Q f n| ≤
          (2*K * ‖faceEnergy (hr (i n))‖) * xNorm j (toEnergy c f) := by
        dsimp only [Q]
        rw [abs_mul, abs_neg, abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2)]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (price (i n) f hf) (zero_le_two : (0:ℝ) ≤ 2)
      have hUpper := (hi.norm.const_mul (2*K)).mul_const (xNorm j (toEnergy c f))
      calc
        |(X f).form v| ≤ (2*K * ‖faceEnergy hG‖) * xNorm j (toEnergy c f) :=
          le_of_tendsto_of_tendsto' (hLimit f hf).abs hUpper hBound
        _ ≤ (2*K * (L * ‖v‖)) * xNorm j (toEnergy c f) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSize (mul_nonneg zero_le_two hK)) (xNorm_nonneg _ _)
        _ = _ := by simp only [mul_assoc]
    · intro f hf g hg t
      have hLinear (n : ℕ) : Q (f + t • g) n = Q f n + t * Q g n := by
        dsimp only [Q]
        rw [← Complex.coe_smul t g,
          pair_add_left hf.1 (annular_const_smul t hg).1 (hy (i n)), pair_smul_left]
        simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      exact tendsto_nhds_unique (hLimit _ (hAnnular hf hg t))
        (((hLimit f hf).add ((hLimit g hg).const_mul t)).congr (fun n => (hLinear n).symm))
  have hForm (f : Amp) : Continuous (fun v : StationCutList b S P => (X f).form v) :=
    (StationCutList.continuous_form b S P).comp (continuous_const.prodMk continuous_id)
  constructor
  · intro f hf
    have hClosed : IsClosed {v : StationCutList b S P |
        |(X f).form v| ≤ 2*K*L*‖v‖ * xNorm j (toEnergy c f)} :=
      isClosed_le (hForm f).abs ((continuous_const.mul continuous_norm).mul continuous_const)
    exact closure_minimal (fun v hv => (hCompact v hv).1 f hf) hClosed hz
  · intro f hf g hg t
    have hClosed : IsClosed {v : StationCutList b S P |
        (X (f + t • g)).form v = (X f).form v + t * (X g).form v} :=
      isClosed_eq (hForm (f + t • g)) ((hForm f).add (continuous_const.mul (hForm g)))
    exact closure_minimal (fun v hv => (hCompact v hv).2 f hf g hg t) hClosed hz

end QG.Scalar.Measurements.Stations
