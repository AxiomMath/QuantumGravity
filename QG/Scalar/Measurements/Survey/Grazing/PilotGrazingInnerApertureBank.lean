import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingInnerApertureJet
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingApertureApprox
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialLinear

/-! Approximation of a cut modulated grazing aperture in the installed bank. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Boson QG.Canonical QG.Scalar.Geometry
open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap Topology

set_option autoImplicit false

theorem pilotGrazingInnerApertureBank (c : Constants) (cut : ContDiffBump (0 : Space3)) (hi : ℝ)
    {δ κ₀ radius : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hB : 0 < radius)
    {V : Set 𝓢(Space3, ℂ)} (hV : IsCompact V) (q r : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {x : Realized c} {w : Field x}
      {lo α U Cgram Agram ε : ℝ} {z κ : Space3}
      (input : PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi α U Cgram Agram ε z κ)
      {W : PilotGrazingInstalledCosts} {C L d cap err K : ℝ} {rawBand band : Annulus} {E : BumpFrame w},
    PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band input.tensor E →
    0 < K →
    let D := δ*ε^4
    let Kraw := κ₀*(ε^9)⁻¹
    let l := Real.sqrt Kraw
    ∀ y p : Space3, ‖p‖ ≤ 2 → ‖Kraw • p - κ‖ ≤ radius*Kraw*D/2 →
    ∀ f : Bool → 𝓢(Space3, ℂ), (∀ s, f s ∈ V) →
    let h := fun s (u : Space3) => (N:ℂ)^q * (pilotGrazingInnerCut (D⁻¹ • (u-z)) : ℂ) *
      pilotGrazingModulate l y p (f s) u
    ∃ (v : Fin E.n → Bool → ℝ) (q₀ p₀ : TT),
      (∀ i j u, q₀.val i j u = (grazingPolynomialTensor i j (h false) u).re) ∧
      (∀ i j u, p₀.val i j u = (grazingPolynomialTensor i j (h true) u).re) ∧
      normAmp (energyData c ((q₀,0),(p₀,0)) - grazingEnergySynthesis E K v) ≤ ((N:ℝ)⁻¹)^r := by
  let m := 8*(q+r+16)
  let S := δ * Real.sqrt κ₀
  obtain ⟨J, _, jet⟩ := pilotGrazingInnerApertureJet hV (m+8)
  let M := max 1 (J * S^(m+8))
  have hM : 1 ≤ M := le_max_left _ _
  filter_upwards [pilotGrazingApertureApprox c cut hi hδ hκ₀ hB q r hM] with N approx
  intro x w lo α U Cgram Agram ε z κ input W C L d cap err K rawBand band E bank hK
    D Kraw l y p hp hClose f hf h
  let b : ℝ := N
  have hb : 0 < b := Nat.cast_pos.mpr input.N_pos
  have hD : 0 < D := input.d_pos
  have hRaw : 0 ≤ Kraw := zero_le_one.trans input.K_ge
  have eD : D = δ/b := input.d_eq
  have eK : Kraw = κ₀ * b^(9/4:ℝ) := input.K_eq
  have eSquare : l^2 = Kraw := Real.sq_sqrt hRaw
  have hScale : 1 ≤ l*D := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (Real.sqrt_nonneg _) hD.le)).mp
    rw [one_pow, mul_pow, eSquare]
    exact input.scale
  have eScale : l*D = S*b^(1/8:ℝ) := by
    have hSqrt : Real.sqrt (b^(9/4:ℝ)) = b^(9/8:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
      norm_num
    change Real.sqrt Kraw * D = _
    rw [eD, eK, Real.sqrt_mul hκ₀.le, hSqrt]
    calc
      _ = S * (b^(9/8:ℝ) / b^(1:ℝ)) := by rw [Real.rpow_one]; dsimp only [S]; ring
      _ = _ := by rw [← Real.rpow_sub hb]; norm_num
  let ξ := D • (l^2 • p)
  have hξ : ‖ξ‖ ≤ 3*D*Kraw := by
    dsimp only [ξ]
    rw [eSquare, norm_smul, norm_smul, Real.norm_of_nonneg hD.le, Real.norm_of_nonneg hRaw]
    calc
      _ ≤ D*(Kraw*2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hRaw) hD.le
      _ ≤ _ := by nlinarith [mul_nonneg hD.le hRaw]
  have hDetuning : ‖ξ-D • κ‖ ≤ radius*Kraw*D^2/2 := by
    dsimp only [ξ]
    rw [eSquare, ← smul_sub, norm_smul, Real.norm_of_nonneg hD.le]
    exact (mul_le_mul_of_nonneg_left hClose hD.le).trans_eq (by ring)
  let F (s : Bool) := pilotGrazingInnerAperture l D y p z ((N:ℂ)^q) (f s)
  have hSmooth (s : Bool) : ContDiff ℝ ∞ (F s) := pilotGrazingInnerAperture_smooth ..
  have hSupport (s : Bool) (X : Space3) (hX : X ∈ tsupport (F s)) (i : Fin 3) :
      |X i| ≤ 1/3 := pilotGrazingInnerAperture_support l D y p z ((N:ℂ)^q) (f s) X hX i
  have hJet (s : Bool) (X : Space3) :
      ‖iteratedFDeriv ℝ (m+8) (fun u => grazingCarrierPhase (-ξ) u * F s u) X‖ ≤
        M * b^(q + ((m+8:ℕ):ℝ)/8) := by
    calc
      _ ≤ J * ‖(N:ℂ)^q‖ * (l*D)^(m+8) := jet hScale y p z _ (f s) (hf s) X
      _ = (J * S^(m+8)) * b^(q+((m+8:ℕ):ℝ)/8) := by
        rw [norm_pow, Complex.norm_natCast, eScale, mul_pow, ← Real.rpow_mul_natCast hb.le]
        change J * b^q * (S^(m+8) * b^((1/8:ℝ)*((m+8:ℕ):ℝ))) = _
        rw [← Real.rpow_natCast b q, Real.rpow_add hb,
          show (1/8:ℝ)*((m+8:ℕ):ℝ) = ((m+8:ℕ):ℝ)/8 by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨v, q₀, p₀, hq, hp₀, hEnergy⟩ :=
    approx input bank hK ξ hξ hDetuning F hSmooth hSupport hJet
  have hCoordinates (u : Space3) : z + D • (D⁻¹ • (u-z)) = u := by
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul, add_sub_cancel]
  have hProfile (s : Bool) : (fun u : Space3 => F s (D⁻¹ • (u-z))) = h s := by
    funext u
    simp only [F, h, pilotGrazingInnerAperture, hCoordinates]
  let H := grazingDilatedSupport pilotGrazingCubeSupport z D
  have hH : IsCompact H := grazingDilatedSupport_compact pilotGrazingCubeSupport_compact z D
  have hPhysicalSupport (s : Bool) : tsupport (h s) ⊆ H := by
    apply closure_minimal _ hH.isClosed
    intro u hu
    let X := D⁻¹ • (u-z)
    have hX : X ∈ tsupport (F s) := by
      apply subset_tsupport
      change F s X ≠ 0
      rw [show F s X = h s u from congrFun (hProfile s) u]
      exact hu
    have hCube : X ∈ pilotGrazingCubeSupport :=
      fun i => (hSupport s X hX i).trans (by norm_num)
    exact ⟨X, hCube, hCoordinates u⟩
  have hTensor (s : Bool) (i j : Axis) :
      grazingCartesianTensor cut i j (fun u => F s (D⁻¹ • (u-z))) =
        grazingPolynomialTensor i j (h s) := by
    have hs : ContDiff ℝ ∞ (h s) := by
      rw [← hProfile s]
      exact (hSmooth s).comp ((contDiff_id.sub contDiff_const).const_smul D⁻¹)
    rw [hProfile s]
    exact pilotGrazingPolynomialCompact cut hs
      (fun u hu => input.annular u (hPhysicalSupport s hu)) i j
  refine ⟨v, q₀, p₀, fun i j u => ?_, fun i j u => ?_, hEnergy⟩
  · rw [hq, hTensor]
  · rw [hp₀, hTensor]

end QG.Scalar.Measurements.Stations
