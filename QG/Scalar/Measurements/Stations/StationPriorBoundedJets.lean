import QG.Scalar.Measurements.Stations.Optics.StationInverseJets
import QG.Scalar.Measurements.Survey.Rim.StationJetCosts
import QG.Scalar.Measurements.Survey.Rim.StationHessian

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations Set
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry

set_option autoImplicit false

open QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

theorem stationPrior_boundedJets {c : Constants} {x : Realized c} {F : EinsteinFlow c}
    {e : Canonical.Background x} {S : History → Tangent} (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ K ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
    ∀ (f : Amp), Amplitude f → SmoothEnergy (toEnergy c f) →
    let z := P.z θ.val
    let R := fun s => S [(z,s)]
    let q := toEnergy c f
    let g₀ (s : ℝ) := (R s).inverse f
    let g₁ (s : ℝ) := stationInverseVelocity F (energyData c z) R s f
    ∃ g₂ g₃ : ℝ → Amp, ∀ t ∈ Ioo 0 P.time,
      Amplitude (g₀ t) ∧ Amplitude (g₁ t) ∧ Amplitude (g₂ t) ∧ Amplitude (g₃ t) ∧
      HasDerivAt (fun s => ampLp (g₀ s)) (ampLp (g₁ t)) t ∧
      HasDerivAt (fun s => ampLp (g₁ s)) (ampLp (g₂ t)) t ∧
      HasDerivAt (fun s => ampLp (g₂ s)) (ampLp (g₃ t)) t ∧
      normAmp (g₀ t) ≤ K * normAmp f ∧
      (normAmp (g₁ t))^2 ≤ K^2 * (xNorm 0 q * xNorm 1 q) ∧
      (normAmp (g₂ t))^2 ≤ K^2 * (xNorm 1 q * xNorm 2 q) ∧
      (normAmp (g₃ t))^2 ≤ K^2 * (xNorm 2 q * xNorm 3 q) := by
  obtain ⟨r, hr, _, C, hC, hCosts⟩ := stationJet_costs F
  obtain ⟨L, hL, hTransport⟩ := stationPrior_transport hF
  have hGrowth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let δ := (r / 2) / F.growth
  have hδ : 0 < δ := div_pos (half_pos hr) hGrowth
  let K := L * C
  have hLK : L ≤ K := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hC (zero_le_one.trans hL)
  have hC₂ : C ≤ C^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hC (zero_le_one.trans hC)
  refine ⟨δ, hδ, K, hL.trans hLK, ?_⟩
  intro χ b H P θ hSize f hf hs z R q g₀ g₁
  let y := F.flow (energyData c z)
  let u (t : ℝ) := vectorField (F.gradient.grad (y t))
  let A (t : ℝ) := F.gradient.linearization (y t)
  let D₁ (t : ℝ) := gradientRate F (y t) (u t)
  let D₂ (t : ℝ) := gradientSecondRate F (y t) (u t) (u t) (vectorField (A t (u t))) q
  let B (t : ℝ) := A t (vectorField (A t q))
  let B₁ (t : ℝ) := D₁ t (vectorField (A t q)) + A t (vectorField (D₁ t q))
  let V (p : Amp) := toAmp c (vectorField p)
  let H₂ (t : ℝ) := V (B t) - V (D₁ t q)
  let H₃ (t : ℝ) := V (B₁ t) - V (D₂ t) - V (A t (toEnergy c (H₂ t)))
  let g₂ (t : ℝ) := (R t).inverse (H₂ t)
  let g₃ (t : ℝ) := (R t).inverse (H₃ t)
  refine ⟨g₂, g₃, ?_⟩
  intro t ht
  have htClosed : t ∈ Icc 0 P.time := Ioo_subset_Icc_self ht
  obtain ⟨hy, hySize⟩ := stationPrior_growth hF (stationPrior_regular θ) htClosed hδ hSize
  have hySmall : xNorm 6 (y t) < r := by
    have hδGrowth : F.growth * δ = r / 2 := by
      dsimp only [δ]
      field_simp
    rw [hδGrowth] at hySize
    exact hySize.trans_lt (half_lt_self hr)
  obtain ⟨hFirst, hSecond, hThird⟩ := hCosts (y := y t) hy hySmall (q := q) hs
  obtain ⟨hg₁, hg₂, hg₃, dg₀, dg₁, dg₂⟩ := stationPrior_inverseJets hF θ hf hs t ht
  have hInverse {p : Amp} (hp : Amplitude p) : normAmp ((R t).inverse p) ≤ L * normAmp p :=
    ((((hTransport θ).1 t htClosed).1.2 p hp).2)
  have hg₀ : Amplitude (g₀ t) := mapValid (R t).continuous.2 hf

  -- The transport bound requires amplitude of each literal unreturned input.
  have hV {p : Amp} (hp : X 2 p) : Amplitude (V p) := amplitude_velocity c hp
  have hA (p : Amp) : X 2 (A t p) := F.gradient.linearization_X _ _
  have hD₁ (p : Amp) : X 2 (D₁ t p) := F.gradient.jet_X _ _
  have hB₁ : X 2 (B₁ t) := x_add (hD₁ _) (hA _)
  have hD₂ : X 2 (D₂ t) := x_add (F.gradient.jet_X _ _) (F.gradient.jet_X _ _)
  have hV₁ := hV (hA q)
  have hH₂ : Amplitude (H₂ t) := amplitude_sub (hV (hA _)) (hV (hD₁ q))
  have hH₃ : Amplitude (H₃ t) :=
    amplitude_sub (amplitude_sub (hV hB₁) (hV hD₂)) (hV (hA _))
  have hSquare {p : Amp} (hp : Amplitude p) {M : ℝ} (hM : 0 ≤ M)
      (hPrice : (normAmp p)^2 ≤ C * M) : (normAmp ((R t).inverse p))^2 ≤ K^2 * M := by
    calc
      _ ≤ (L * normAmp p)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hInverse hp) 2
      _ = L^2 * (normAmp p)^2 := mul_pow _ _ _
      _ ≤ L^2 * (C * M) := mul_le_mul_of_nonneg_left hPrice (sq_nonneg L)
      _ ≤ L^2 * (C^2 * M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₂ hM) (sq_nonneg L)
      _ = K^2 * M := by dsimp only [K]; ring
  have hg₁Norm : normAmp (g₁ t) = normAmp ((R t).inverse (V (A t q))) := by
    have h := mapValid (R t).continuous.2 hV₁
    change normAmp (-((R t).inverse (V (A t q)))) = _
    rw [← ampLp_norm (amplitude_neg h), ampLp_neg h, norm_neg, ampLp_norm h]
  have h₁ : (normAmp (g₁ t))^2 ≤ K^2 * (xNorm 0 q * xNorm 1 q) := by
    rw [hg₁Norm]
    exact hSquare hV₁ (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)) hFirst
  exact ⟨hg₀, hg₁, hg₂, hg₃, dg₀, dg₁, dg₂,
    (hInverse hf).trans (mul_le_mul_of_nonneg_right hLK (Real.sqrt_nonneg _)), h₁,
    hSquare hH₂ (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)) hSecond,
    hSquare hH₃ (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)) hThird⟩

end QG.Scalar.Measurements.Stations
