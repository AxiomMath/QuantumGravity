import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockRadialAlgebra
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFirstKickTail

/-! The high input of the installed closing-clock radial column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c}

/-- A laboratory high-input graph pays for the exact radial conjugate
column after signed free flight, inverse registration and displacement. -/
theorem rareReturn_closing_radial_column_after_carry {factors : Factors x}
    (hfactors : Assigned x factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hR : GraphControl x.F.energy factors.radial)
    (m : ℕ) {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ p : ℝ, ∃ j : ℕ, ∃ C > (0 : ℝ), 0 ≤ p ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {α : Amp}, Amplitude α →
        (∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0) →
        normAmp α ≤ L*N →
        ∀ (t : ℝ) {v z : x.H.E},
          let E := x.F.energy
          let R := factors.radial
          let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
          let D := (x.F.scaling L).symm
          let U := x.J.trans x.energyMap
          let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D)
          Graph (E.power p) v z →
          ∃ y k, Graph E.operator v y ∧ Graph Hₚ.operator v (y+k) ∧
            E.graphBound m (Q (D (x.F.free t (R k)))) (C*L^(j+3*m)*‖z‖) := by
  obtain ⟨j, C, hC, hCarry⟩ :=
    rareReturn_closing_clock_inverse_carry hfactors S hF m hδ hM hN
  obtain ⟨p, hp, K, hK, hColumn⟩ :=
    rareReturn_closing_radial_column factors.radial hR (Nat.cast_nonneg j)
  refine ⟨p, j, C*K, mul_pos hC hK, hp, ?_⟩
  intro L hL α hα hBand hNorm t v z E R Hₚ D U Q hz
  obtain ⟨y,k,hy,hk,u,hu,huN⟩ := hColumn hz
  obtain ⟨hV, hVN⟩ := response_free_energyGraph j t hu
  rw [hF] at hV
  obtain ⟨w,hw,hwN⟩ :=
    sharpReturn_inverseScaling_power c S (zero_lt_one.trans_le hL) (Nat.cast_nonneg j) hV
  rw [hF] at hVN
  rw [max_eq_right hL, Real.rpow_natCast, hVN] at hwN
  have hScale : (S.scaling L).symm = D := by
    dsimp only [D]
    rw [hF]
    rfl
  rw [← hF, hScale] at hw
  obtain ⟨s,hs,hsN⟩ := hCarry hL hα hBand hNorm hw
  refine ⟨y,k,hy,hk,s,hs,hsN.trans ?_⟩
  calc
    _ ≤ C*L^(3*m)*(L^j*(K*‖z‖)) := by
      exact mul_le_mul_of_nonneg_left (hwN.trans (mul_le_mul_of_nonneg_left huN (by positivity)))
        (by positivity)
    _ = C*K*L^(j+3*m)*‖z‖ := by rw [pow_add]; ring

set_option maxHeartbeats 1800000 in
/-- The installed dressed tail of the literal incident remainder, with
any specified spectral output projection, has arbitrary inverse powers
after the original closing carry. A fixed cap transfer identifies the
strict high projection of this tail with that of the full dressed input. -/
theorem rareReturn_closing_clock_radial_high {factors : Factors x}
    (hfactors : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (Z O : Unitary x.H x.H) (hRegular : factors.regular = Z.trans O)
    (hFactors : Canonical.FactorBounds factors)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0)) (m j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) {d : ℝ} (hd : 0 < d) :
    let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement)
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ n in atTop,
      let g := L n • dilate (L n) (amplitude c.hbar z)
      let W₁ (β : ℝ) := A.W S B ((β : ℂ) • g)
      let opening := deriv (fun β : ℝ => W₁ β S.vac) 0
      let r := W₁ (b n) S.vac - S.vac - (b n : ℂ) • opening
      let t := L n*T
      let D := (x.F.scaling (L n)).symm
      let U := x.J.trans x.energyMap
      let q := freeFlight t g
      let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b n : ℂ) • q)))).trans D)
      let E := x.F.energy
      let Hₚ : Spectrum x.H := (Witness.carriedPVM factors.radial.symm E).spectral
      ∀ σ : ℝ,
        let v := E.P I (O (Z (P (E.P (Ioi d) (x.F.free (t*σ) r)))))
        ∃ y k, Graph E.operator v y ∧ Graph Hₚ.operator v (y+k) ∧
          E.graphBound m (Q (D (x.F.free (t-t*σ) (factors.radial k))))
            (G (L n)/(L n)^j*|b n|) := by
  intro P
  have hP : GraphControl x.F.energy P :=
    Canonical.graphControl_trans (Canonical.graphControl_trans
      (Canonical.graphControl_trans (Canonical.graphControl_trans
        (hFactors factors.emission (by simp)).1 (hFactors factors.occupied (by simp)).1)
        (hFactors factors.clockRotation (by simp)).2) (hFactors factors.binding (by simp)).1)
      (hFactors factors.placement (by simp)).1
  let V := P.trans factors.regular
  have hV : GraphControl x.F.energy V :=
    Canonical.graphControl_trans hP (hFactors factors.regular (by simp)).1
  have hVeq (u : x.H.E) : V u = O (Z (P u)) := by
    rw [show V u = factors.regular (P u) from rfl, hRegular]
    rfl
  obtain ⟨δ,M,hδ,hδM,hBand⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  let f := amplitude c.hbar z
  let N := normAmp f
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  let η := min 1 (d/(2*(1+c.hbar*M*N^2)))
  have hη : 0 < η := by unfold η; positivity [c.quantum.le]
  obtain ⟨p, a, C, hC, hp, hCarry⟩ := rareReturn_closing_radial_column_after_carry hfactors S hF
    (hFactors factors.radial (by simp)).1 m hδ hM hN
  obtain ⟨k, K, hK, hHigh⟩ := rareReturn_closing_radial_projected_input V hV hI hp
  obtain ⟨G,hG,hTail⟩ := rareReturn_closing_firstKick_tail hfactors w A S hF k (a+3*m+j)
    hδ hM hN hd
  refine ⟨fun L => (C*K)*G L, radialSubpower_mul (radialSubpower_const _) hG, ?_⟩
  filter_upwards [hsmall.1.eventually hTail, hcount.eventually (ge_mem_nhds hη),
    hsmall.1.eventually (eventually_ge_atTop (1 : ℝ))] with n hTail hCount hL
  intro g W₁ opening r t D U q Q E Hₚ σ v
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hOpening,_,_⟩ := rareReturn_closing_clock_compensated_identity hfactors w A S B hx
    z hz hscalar T hL₀
  obtain ⟨u,hu,huN⟩ := hTail B hx hz.1 (fun a ha => hBand a ha) (le_refl N) hOpening hCount
  have hProj : E.P (Ioi d) (x.F.free (t*σ) r) = x.F.free (t*σ) (E.P (Ioi d) r) := by
    change E.P (Ioi d) (E.bounded (forward c.hbar (t*σ)) r) =
      E.bounded (forward c.hbar (t*σ)) (E.P (Ioi d) r)
    rw [← boundedInd E measurableSet_Ioi, boundedMul E (indBB measurableSet_Ioi) (forwardBB _ _),
      mul_comm, ← boundedMul E (forwardBB _ _) (indBB measurableSet_Ioi)]
  obtain ⟨hU,hUN⟩ := response_free_energyGraph k (t*σ) hu
  rw [← hProj] at hU
  obtain ⟨w₁,hw₁,hw₁N⟩ := hHigh hU
  rw [hVeq] at hw₁
  rw [hUN] at hw₁N
  let α := -(((L n*b n : ℝ) : ℂ)) • freeFlight T f
  have hα : Amplitude α := amplitude_smul _ (freeFlight_valid _ hz.1)
  have hαBand : ∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0 := by
    apply ae_of_all
    intro a ha
    funext i
    change (-(((L n*b n : ℝ) : ℂ))) * freeFlight T f a i = 0
    have hf₀ : f a = 0 := hBand a ha
    rw [freeFlight, congrFun hf₀ i]
    simp
  have hb : |b n| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) hL).trans (hCount.trans (min_le_left _ _))
  have hαN : normAmp α ≤ L n*N := by
    rw [← ampLp_norm hα, ampLp_smul _ (freeFlight_valid T hz.1), norm_smul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm (freeFlight_valid T hz.1),
      normAmp_flight, abs_mul, abs_of_pos hL₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hN hb) hL₀.le
  have hLabel : dilate (L n) α = -((b n : ℂ) • q) := by
    change dilate (L n) (-(((L n*b n : ℝ) : ℂ)) • freeFlight T f) =
      -((b n : ℂ) • freeFlight (L n*T) ((L n : ℂ) • dilate (L n) f))
    have hFlight : freeFlight (L n*T) ((L n : ℂ) • dilate (L n) f) =
        (L n : ℂ) • freeFlight (L n*T) (dilate (L n) f) := by
      funext a i
      simp only [freeFlight, Pi.smul_apply, smul_eq_mul]
      ring
    rw [dilate_smul_amp, hFlight, flight_dilate hL₀, Complex.ofReal_mul,
      smul_smul, mul_comm (b n : ℂ), neg_smul]
  obtain ⟨y,k,hy,hk,w₂,hw₂,hw₂N⟩ := hCarry hL hα hαBand hαN (t-t*σ) hw₁
  rw [hLabel] at hw₂
  refine ⟨y,k,hy,hk,w₂,hw₂,hw₂N.trans ?_⟩
  calc
    _ ≤ C*(L n)^(a+3*m)*(K*(G (L n)/(L n)^(a+3*m+j)*|b n|)) :=
      mul_le_mul_of_nonneg_left (hw₁N.trans (mul_le_mul_of_nonneg_left huN hK.le)) (by positivity)
    _ = (C*K*G (L n))/(L n)^j*|b n| := by
      rw [pow_add (L n) (a+3*m) j]
      field_simp

end QG.Scalar.Fields
