import QG.Scalar.Fields.Flight.Instruments.FlightVacuumRotation
import QG.Scalar.Fields.Flight.Instruments.FlightMean
import QG.Scalar.Fields.Flight.Instruments.FlightPhaseUnwrap
import QG.Scalar.Fields.Flight.Instruments.FlightOrbit
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! The uncalibrated overlaps agree exactly, so the two fitted
characters agree asymptotically as real phases on compact tests. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Recognition QG.Scalar.Laboratory QG.Scalar.Binding
open Geometry.DifferenceProof (mapValid)
open private wickVertexDyadic_restFrame from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

/-- The tolerance depends only on the Green bound and the size of the
compact label list. No choice of mark or date occurs in it. -/
theorem flight_slope (w : Field x) {A : Shear c} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {factors : Factors x} (hAssign : Assigned x factors)
    {χ : Test} (hχ : Completion χ) {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hValid : ∀ f ∈ K, Amplitude f) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {p : Param} {z : Label}, Seed c χ p z →
      ∀ {l : ℝ}, 0 < l → ∀ (t : ℝ) (T : Tangent),
      (∀ f, Amplitude f → normAmp (T.inverse f) ≤ M * normAmp f) →
      ∀ a : Amp, Amplitude a →
      (∀ f ∈ flightOrbit K,
        ‖(cis (-2*l*(pairAmp a f).im) •
          (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)))) S.vac -
          unitaryOp (x.F.D (T.inverse f)) S.vac‖ ≤ δ) →
      ∀ f ∈ K, |-2*l*(pairAmp a f).im -
        -2*l*(⟪ampLp a, flightSphericalPart f⟫_ℂ).im| ≤ ε := by
  obtain ⟨hc,hv,_⟩ := flight_orbit hK hValid
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  let m := Real.exp (-(M*C)^2 / 2)
  obtain ⟨δ,hδ,unwrap⟩ := flight_phase_unwrap (show 0 < m from Real.exp_pos _) hε
  refine ⟨δ,hδ,?_⟩
  intro p z hz l hl t T hT a ha hFit f hf
  let U (u : Amp) := (faceFlight w z l t).pull (unitaryOp (w.W (dilate l u)))
  let P (u : Amp) := Real.exp (-(normAmp (T.inverse u))^2 / 2)
  let Z (u : Amp) := ⟪S.vac, U u S.vac⟫_ℂ
  let μ (u : Amp) := -2*l*(pairAmp a u).im
  have hLow (u : Amp) (hu : u ∈ flightOrbit K) : m ≤ P u := by
    have h := hC (ampLp u) (mem_image_of_mem _ hu)
    rw [ampLp_norm (hv u hu)] at h
    have hBound := (hT u (hv u hu)).trans (mul_le_mul_of_nonneg_left h hM)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBound 2)) (by norm_num))
  have hTest (u : Amp) (hu : u ∈ flightOrbit K) : ‖cis (μ u) * Z u - (P u:ℂ)‖ ≤ δ := by
    let v := (cis (μ u) • U u) S.vac - x.F.D (T.inverse u) S.vac
    have hinv := mapValid T.continuous.2 (hv u hu)
    have hVac : ⟪S.vac,x.F.D (T.inverse u) S.vac⟫_ℂ = (P u : ℂ) := by
      rw [hF]
      change ⟪S.expVec 0,S.displacement _ (S.expVec 0)⟫_ℂ = _
      rw [S.displacement_expect hinv,pair_norm_sq hinv]
      simp only [P,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
        Complex.ofReal_pow,Complex.ofReal_ofNat]
    have he : ⟪S.vac,v⟫_ℂ = cis (μ u) * Z u - (P u:ℂ) := by
      change ⟪S.vac,cis (μ u) • U u S.vac - x.F.D (T.inverse u) S.vac⟫_ℂ = _
      rw [inner_sub_right,inner_smul_right,hVac]
    rw [← he]
    exact (norm_inner_le_norm _ _).trans (by rw [S.vac_norm,one_mul]; exact hFit u hu)
  have hScale (s : ℝ) (u : Amp) : μ (s • u) = s * μ u := by
    simp only [μ,← Complex.coe_smul,pair_smul_right,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    ring
  refine flight_mean_bound ha (hValid f hf) ?_
  intro g
  let R := wickVertexDyadic_restFrame g
  let u := transformAmp R f
  refine unwrap (μ f) (μ u) ?_
  intro s hs
  have hs₁ : s • f ∈ flightOrbit K := Or.inl ⟨f,hf,s,hs,rfl⟩
  have hs₂ : s • u ∈ flightOrbit K := Or.inr ⟨f,hf,g,s,hs,rfl⟩
  have he : Z (s • u) = Z (s • f) := by
    change Z (s • transformAmp R f) = _
    rw [← flight_transform_real]
    exact flight_vacuum_rotation w hx hF hAssign hχ hz hl t R
      (wickVertexDyadic_restFrame_fixes_time g 1) (hv _ hs₁)
  refine ⟨Z (s • f),P (s • f),P (s • u),hLow _ hs₁,(Real.exp_pos _).le,?_,?_⟩
  · rw [← hScale]
    exact hTest _ hs₁
  · rw [← hScale,← he]
    exact hTest _ hs₂

end QG.Scalar.Fields
