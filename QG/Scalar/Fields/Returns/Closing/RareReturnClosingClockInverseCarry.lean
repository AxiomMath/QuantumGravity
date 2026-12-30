import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockInstalled
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrength

/-! Polynomial cost of the inverse carry for rapid generator residuals. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory
open ScalarModel Boson QG.Spectral Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private radialSubpower_mul radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

variable {c : Constants} {x : Realized c}

/-- A rapid energy graph price after the remaining free flight and
inverse dilation survives inverse registration and the exact annular
closing displacement. The loss is a fixed power of the physical scale,
with the input graph order chosen before the scale. -/
theorem rareReturn_closing_clock_inverse_carry {f : Factors x} (hf : Assigned x f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (m : ℕ)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {α : Amp},
      Amplitude α →
      (∀ᵐ a ∂MeasureTheory.volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0) →
      normAmp α ≤ L*N →
      ∀ {v w : x.H.E},
        let D := (x.F.scaling L).symm
        let U := x.J.trans x.energyMap
        let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D)
        Graph (x.F.energy.power k) v w →
        x.F.energy.graphBound m (Q v) (C * L^(3*m) * ‖w‖) := by
  let E := x.F.energy
  let U := x.J.trans x.energyMap
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨p, B, _, hB, hU⟩ := hf.2.2.2.2 m (Nat.cast_nonneg m)
  obtain ⟨k, hk⟩ := exists_nat_ge p
  obtain ⟨C, hC, hDisp⟩ := rareReturn_closing_annular_displacement_power S c.quantum m
  let W := (1+M)^m * (1+δ^(-3/4 : ℝ))
  let P := 3 + C*(c.hbar*M*W*N) + c.hbar*M*N^2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity [c.quantum.le]
  refine ⟨k, B*P^m, by positivity, ?_⟩
  intro L hL α hα hBand hNorm v w D U₀ Q hv
  have hL₀ := zero_lt_one.trans_le hL
  have h1 : max 1 L⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hL)
  have h₂ : max 1 L = L := max_eq_right hL
  have hvS : Graph ((S.fock c.hbar).energy.power k) v w := by rwa [← hF]
  obtain ⟨w₀, hw₀, hw₀N⟩ := sharpReturn_scaling_power c S hL₀ (Nat.cast_nonneg k) hvS
  rw [h1, Real.one_rpow, one_mul] at hw₀N
  have hw₀' : Graph (E.power k) (D.symm v) w₀ := by
    dsimp only [E, D]
    rwa [hF, LinearIsometryEquiv.symm_symm]
  obtain ⟨w₁, hw₁, hw₁N⟩ := powerMono hE hk hw₀'
  obtain ⟨w₂, hw₂, hw₂N⟩ := closing_apply_graphControl hU hw₁
  have hw₂' : Graph ((S.fock c.hbar).energy.power m) (U.symm (D.symm v)) w₂ := by
    rw [← hF]
    exact hw₂
  obtain ⟨w₃, hw₃, hw₃N⟩ := sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg m) hw₂'
  rw [h₂, Real.rpow_natCast] at hw₃N
  obtain ⟨w₄, hw₄, hw₄N⟩ := hDisp hδ hM hα hBand hw₃
  have hEq : Q v = S.displacement α ((S.scaling L).symm (U.symm (D.symm v))) := by
    let u := U.symm (D.symm v)
    change D (S.displacement (dilate L α) u) = S.displacement α ((S.scaling L).symm u)
    have hScale := S.scaling_displacement hL₀ hα ((S.scaling L).symm u)
    rw [LinearIsometryEquiv.apply_symm_apply] at hScale
    rw [← hScale]
    dsimp only [D]
    rw [hF]
    exact (S.scaling L).symm_apply_apply _
  have hα₀ : 0 ≤ normAmp α := Real.sqrt_nonneg _
  have hPα : 3 + C*(c.hbar*M*W*normAmp α) + c.hbar*M*(normAmp α)^2 ≤ P * L^2 := by
    have hL₂ : L ≤ L^2 := by nlinarith
    have hL₁ : 1 ≤ L^2 := hL.trans hL₂
    calc
      _ ≤ 3 + C*(c.hbar*M*W*(L*N)) + c.hbar*M*(L*N)^2 := by gcongr <;> positivity [c.quantum.le]
      _ = 3 + (C*(c.hbar*M*W*N))*L + c.hbar*M*N^2*L^2 := by ring
      _ ≤ 3*L^2 + (C*(c.hbar*M*W*N))*L^2 + c.hbar*M*N^2*L^2 := by
        gcongr <;> first | linarith | positivity [c.quantum.le]
      _ = P*L^2 := by dsimp only [P]; ring
  have hFactor : (3 + C*(c.hbar*M*W*normAmp α) + c.hbar*M*(normAmp α)^2)^m ≤
      P^m * L^(2*m) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity [c.quantum.le, hα₀]) hPα _
  refine ⟨w₄, ?_, ?_⟩
  · rw [hF, hEq]
    exact hw₄
  change ‖w₄‖ ≤ _ at hw₄N
  calc
    _ ≤ (P^m * L^(2*m)) * ‖w₃‖ :=
      hw₄N.trans (mul_le_mul_of_nonneg_right hFactor (norm_nonneg _))
    _ ≤ (P^m * L^(2*m)) * (L^m * (B*‖w‖)) := by
      have hNorm' : ‖w₂‖ ≤ B*‖w‖ := hw₂N.trans (mul_le_mul_of_nonneg_left
        (hw₁N.trans hw₀N) hB.le)
      gcongr
      exact hw₃N.trans (mul_le_mul_of_nonneg_left hNorm' (by positivity))
    _ = B*P^m*L^(3*m)*‖w‖ := by
      rw [show 3*m = 2*m+m by omega, pow_add]
      ring

/-- The exact hard-collision sum already estimated on the original
compensated incident orbit keeps an arbitrary inverse power after the
actual inverse closing displacement. -/
theorem rareReturn_closing_clock_collision_after_carry {factors : Factors x}
    (hfactors : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (m j : ℕ)
    {M₀ : UpperMesh} {δ M N a K : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        (d : Design c M₀) (F : Profiles) (start : ℝ)
        (χ : ℕ → ℝ → ℝ) (V : ℕ → Op x.H)
        {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ (b T σ : ℝ), L*b^2 ≤ 1 →
          let t := L*T
          let C i := movingOrderedWait_collisionSandwich x d F a start i (χ i) (V i)
          (∀ i, ‖C i‖ ≤ K*scale i) →
          let u := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
          let v := x.F.free (t*σ) u
          let D := (x.F.scaling L).symm
          let U := x.J.trans x.energyMap
          let q := freeFlight t g
          let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
          Summable (fun i => C i v) ∧
          x.F.energy.graphBound m (Q (D (x.F.free (t-t*σ) (∑' i, C i v)))) (G L/L^j * |b|) := by
  obtain ⟨k, P, hP, hCarry⟩ := rareReturn_closing_clock_inverse_carry hfactors S hF m hδ hM hN
  obtain ⟨G, hG, hSum⟩ := rareReturn_closing_incident_collision_strength_rapid
    hfactors w A S k (3*m+j) (M₀ := M₀) hδ hM hN ha hK
  refine ⟨fun L => P*G L, radialSubpower_mul (radialSubpower_const P) hG, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSum] with L hL hSumL
  intro B hx d F start χ V f hf hBand hfN g opening hOpen b T σ hb t C hC u v D U q Q
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hs, z, hz, hzN⟩ :=
    hSumL B hx d F start χ V hf hBand hfN hOpen b t σ hb hC
  obtain ⟨z₁, hz₁, hz₁N⟩ :=
    (rareReturn_reached_registration_joint_moments S hF hL₀
      (Nat.cast_nonneg k) le_rfl le_rfl (Nat.cast_nonneg k) (R := 0) hz).1
  let α := -(((L*b : ℝ) : ℂ)) • freeFlight T f
  have hα : Amplitude α := amplitude_smul _ (freeFlight_valid _ hf)
  have hαBand : ∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0 := by
    apply ae_of_all
    intro a ha
    funext i
    change (-(((L*b : ℝ) : ℂ))) * freeFlight T f a i = 0
    rw [freeFlight, congrFun (hBand a ha) i]
    simp
  have hb₁ : |b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg b) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg b) hL).trans hb
  have hNorm : normAmp α ≤ L*N := by
    rw [← ampLp_norm hα, ampLp_smul _ (freeFlight_valid T hf), norm_smul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm (freeFlight_valid T hf), normAmp_flight, abs_mul, abs_of_pos hL₀]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hb₁).trans hfN) hL₀.le
  have hLabel : dilate L α = -((b : ℂ) • q) := by
    change dilate L (-(((L*b : ℝ) : ℂ)) • freeFlight T f) =
      -((b : ℂ) • freeFlight (L*T) ((L : ℂ) • dilate L f))
    have hFlight : freeFlight (L*T) ((L : ℂ) • dilate L f) =
        (L : ℂ) • freeFlight (L*T) (dilate L f) := by
      funext a i
      simp only [freeFlight, Pi.smul_apply, smul_eq_mul]
      ring
    rw [dilate_smul_amp, hFlight, flight_dilate hL₀, Complex.ofReal_mul,
      smul_smul, mul_comm (b : ℂ), neg_smul]
  obtain ⟨y, hy, hyN⟩ := hCarry hL hα hαBand hNorm hz₁
  refine ⟨hs, y, ?_, ?_⟩
  · rw [hLabel] at hy
    exact hy
  · have hPos : 0 ≤ P * L^(3*m) := by positivity
    refine hyN.trans ((mul_le_mul_of_nonneg_left (hz₁N.trans hzN) hPos).trans_eq ?_)
    rw [pow_add L (3*m) j]
    field_simp [hL₀.ne']

end QG.Scalar.Fields
