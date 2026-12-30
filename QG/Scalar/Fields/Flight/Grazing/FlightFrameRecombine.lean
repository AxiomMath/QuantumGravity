import QG.Scalar.Fields.Flight.Grazing.FlightFrameSqueeze
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Dirichlet.VariationForcing

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol

set_option autoImplicit false

open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_real_smul from QG.Scalar.Geometry.Dirichlet.VariationQuotient

theorem flight_frame_recombine {c : Constants} (F : EinsteinFlow c)
    {y : Amp} (hy : inBall F.gradient.radius y) {M lam lam' : ℝ}
    (hl : 0 < lam) (hl' : 0 < lam') (hs : Real.sqrt lam ≤ M) (hi : (Real.sqrt lam)⁻¹ ≤ M)
    (hs' : Real.sqrt lam' ≤ M) (hi' : (Real.sqrt lam')⁻¹ ≤ M)
    (v σ κ : ℝ) (u : Amp) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ (f : Amp) (d : ℝ), (f = u ∧ d = v-σ) ∨ (f = realMate u ∧ d = v+σ) →
      let w := toEnergy c (ordinaryPacket lam' f)
      let z := flightGrazingFrozen c κ lam' d 0 f
      X 2 w ∧ Amplitude z ∧ normAmp (F.gradient.linearization y w - z) ≤ ε) :
    let q := (v*lam'/lam + v/lam'*lam)/2 - σ
    let d := (v*lam'/lam - v/lam'*lam)/2
    normAmp (F.gradient.linearization y (toEnergy c (ordinaryPacket lam u)) -
      flightGrazingFrozen c κ lam q d u) ≤ 2*M^2*ε := by
  intro q d
  let r := Real.sqrt lam / Real.sqrt lam'
  let a := (r + r⁻¹) / 2
  let b := (r - r⁻¹) / 2
  let w₁ := toEnergy c (ordinaryPacket lam' u)
  let w₂ := toEnergy c (ordinaryPacket lam' (realMate u))
  let z₁ := flightGrazingFrozen c κ lam' (v - σ) 0 u
  let z₂ := flightGrazingFrozen c κ lam' (v + σ) 0 (realMate u)
  let G := F.gradient
  let e₁ := G.linearization y w₁ - z₁
  let e₂ := G.linearization y w₂ - z₂
  obtain ⟨hw₁, hz₁, he₁⟩ : X 2 w₁ ∧ Amplitude z₁ ∧ normAmp e₁ ≤ ε :=
    h u (v - σ) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hw₂, hz₂, he₂⟩ : X 2 w₂ ∧ Amplitude z₂ ∧ normAmp e₂ ≤ ε :=
    h (realMate u) (v + σ) (Or.inr ⟨rfl, rfl⟩)
  have hLin :
      G.linearization y (a • w₁ + b • w₂) =ᵐ[volume]
        a • G.linearization y w₁ + b • G.linearization y w₂ := by
    have hL₁ := G.linearization_X y w₁
    have hL₂ := G.linearization_X y w₂
    apply QG.Canonical.SmallBranch.ae_eq_of_coordinates_eq (G.linearization_X _ _)
      (x_add (x_smul a hL₁) (x_smul b hL₂))
    simp only [coordinates_add (x_smul a hw₁) (x_smul b hw₂),
      coordinates_add (x_smul a hL₁) (x_smul b hL₂), coordinates_smul a hw₁,
      coordinates_smul b hw₂, coordinates_smul a hL₁, coordinates_smul b hL₂,
      G.coordinates_linearization hy, map_add, map_smul]
  have hErr :
      G.linearization y (a • w₁ + b • w₂) - (a • z₁ + b • z₂) =ᵐ[volume] a • e₁ + b • e₂ := by
    refine (hLin.sub EventuallyEq.rfl).trans (.of_forall fun k => ?_)
    change (a • G.linearization y w₁ + b • G.linearization y w₂ - (a • z₁ + b • z₂)) k =
      (a • e₁ + b • e₂) k
    simp only [e₁, e₂, smul_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    abel
  have hLp₁ : Amplitude e₁ := amplitude_sub (amplitude_norm_of_X (G.linearization_X _ _)).1 hz₁
  have hLp₂ : Amplitude e₂ := amplitude_sub (amplitude_norm_of_X (G.linearization_X _ _)).1 hz₂
  have hScale₁ : Amplitude (a • e₁) := amplitude_smul (a : ℂ) hLp₁
  have hScale₂ : Amplitude (b • e₂) := amplitude_smul (b : ℂ) hLp₂
  have hTriangle : normAmp (a • e₁ + b • e₂) ≤ |a| * normAmp e₁ + |b| * normAmp e₂ := by
    rw [← normAmp_real_smul a hLp₁, ← normAmp_real_smul b hLp₂,
      ← ampLp_norm (amplitude_add hScale₁ hScale₂), ampLp_add hScale₁ hScale₂,
      ← ampLp_norm hScale₁, ← ampLp_norm hScale₂]
    exact norm_add_le _ _
  have hM : 0 ≤ M := (Real.sqrt_nonneg lam).trans hs
  have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrInv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr
  have hrBound : r ≤ M ^ 2 := by
    dsimp only [r]
    rw [div_eq_mul_inv, pow_two]
    exact mul_le_mul hs hi' (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM
  have hrInvBound : r⁻¹ ≤ M ^ 2 := by
    dsimp only [r]
    rw [inv_div, div_eq_mul_inv, pow_two]
    exact mul_le_mul hs' hi (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM
  have ha : |a| ≤ M ^ 2 := by
    dsimp only [a]
    rw [abs_div, abs_of_nonneg (add_nonneg hr hrInv), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hrBound, hrInvBound]
  have hb : |b| ≤ M ^ 2 := by
    dsimp only [b]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hAbs := abs_sub r r⁻¹
    rw [abs_of_nonneg hr, abs_of_nonneg hrInv] at hAbs
    linarith only [hAbs, hrBound, hrInvBound]
  obtain ⟨hSeed, hFrozen⟩ := flight_frame_squeeze c hl hl' v σ κ u
  change toEnergy c (ordinaryPacket lam u) = a • w₁ + b • w₂ at hSeed
  change flightGrazingFrozen c κ lam q d u = a • z₁ + b • z₂ at hFrozen
  rw [hSeed, hFrozen, norm_congr hErr]
  calc
    _ ≤ |a| * normAmp e₁ + |b| * normAmp e₂ := hTriangle
    _ ≤ |a| * ε + |b| * ε :=
      add_le_add (mul_le_mul_of_nonneg_left he₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left he₂ (abs_nonneg _))
    _ ≤ M ^ 2 * ε + M ^ 2 * ε :=
      add_le_add (mul_le_mul_of_nonneg_right ha hε) (mul_le_mul_of_nonneg_right hb hε)
    _ = 2 * M ^ 2 * ε := by ring

end QG.Scalar.Fields
