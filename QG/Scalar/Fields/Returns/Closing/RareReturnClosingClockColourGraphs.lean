import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourLeakage
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-! Arbitrary inverse-power leakage in the laboratory energy graphs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice

private theorem closingColour_exp_inverse_power {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L →
      L^2 * Real.exp (-a*L^(1/16 : ℝ)) ≤ C/L^j := by
  let k := 16*(j+2)
  refine ⟨(k.factorial : ℝ)/a^k, by positivity, fun {L} hL => ?_⟩
  have hPower : (L^(1/16 : ℝ))^k = L^(j+2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_natCast]
    congr 1
    push_cast [k]
    ring
  have h := Real.pow_div_factorial_le_exp (a * L^(1/16 : ℝ)) (by positivity) k
  rw [mul_pow, hPower, div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))] at h
  have hDecay : L^(j+2) * Real.exp (-a*L^(1/16 : ℝ)) ≤ (k.factorial : ℝ)/a^k := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    simpa only [mul_comm] using h
  calc
    _ = (L^(j+2) * Real.exp (-a*L^(1/16 : ℝ)))/L^j := by
      rw [pow_add, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hL.ne')]
    _ ≤ _ := div_le_div_of_nonneg_right hDecay (by positivity)

variable {H : Hilbert} {c : Constants}

/-- For each fixed strict output floor, the incident cap can be fixed
before the graph order, inverse power, scale, strength, and signed date.
The maximal graph is that of the original laboratory energy. -/
theorem rareReturn_closing_colour_incident_leakage {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M J b₀ dMax : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hb₀ : 0 < b₀) (hMax : 0 < dMax) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∀ {m : ℝ}, 0 ≤ m → ∀ j : ℕ,
      ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {g : Amp}, Amplitude g →
      (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) → normAmp g ≤ L*J →
      ∀ {opening : H.E},
      HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
      ∀ b σ : ℝ,
      let E := (S.fock c.hbar).energy
      let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
      let v := E.P (Iic d) ((S.fock c.hbar).free σ r)
      E.graphBound m (E.P (Ioi b₀) (Z v)) (G L/L^j*|b|) := by
  obtain ⟨d, hd₀, hdb, hdMax, γ, hγ, hTail⟩ := rareReturn_closing_colour_incident_leakage_norm
    C R hρ hρ₀ hρ₁ w hd hcap S Z hZ A hδ hM hb₀ hMax
  obtain ⟨V, hProd, _, hFlow⟩ := rareReturn_splittingWindow_scaledFlows
    C R hρ hρ₀ hρ₁ w hd hcap S Z hZ
  obtain ⟨G₀, hG₀, hG₀pos, hStrength⟩ := rareReturn_closing_colour_annular_strength A S hδ hM hJ
  refine ⟨d, hd₀, hdb, hdMax, ?_⟩
  intro m hm j
  obtain ⟨D, hD, hFlow⟩ := hFlow (2*m) (by positivity)
  obtain ⟨C₀, hC₀, hDecay⟩ := closingColour_exp_inverse_power (half_pos hγ) j
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (Boson.freeOrbit _ c.quantum).positive
  have hOrbit (i : Fin 2) : RareReturnOrderedPowerFlow E (V i) (2*m) D := by
    have hi := hFlow (L := 1) le_rfl i
    rw [show 1*c.hbar = c.hbar from one_mul _] at hi
    exact hi
  have hTime : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  let K := D*(D*(1+d)^(2*m))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let G (L : ℝ) := (2 * Real.sqrt (2*K) * C₀) * G₀ L
  refine ⟨G, radialSubpower_mul (radialSubpower_const _) hG₀,
    fun L => mul_nonneg (by positivity) (hG₀pos L), ?_⟩
  filter_upwards [hTail, eventually_ge_atTop (1 : ℝ)] with L hTail hL
  intro B g hg hBand hNorm opening hOpening b σ
  let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
  let f := (S.fock c.hbar).free σ r
  let v := E.P (Iic d) f
  let u := E.P (Ioi b₀) (Z v)
  change E.graphBound m u (G L/L^j*|b|)
  obtain ⟨x, hx, hxn⟩ := positivePower_of_upper_support E hE (show 0 ≤ 2*m by positivity)
    hd₀.le (v := v) (by
      dsimp only [v]
      rw [projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic)
  obtain ⟨y, hy, hyn⟩ := hOrbit 0 1 hTime hx
  obtain ⟨z, hz, hzn⟩ := hOrbit 1 1 hTime hy
  have hzGraph : Graph (E.power (2*m)) (Z v) z := by
    rw [hProd]
    exact hz
  have hproj {I : Set ℝ} (hI : MeasurableSet I) (a : H.E) : ‖E.P I a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using (E.P I).le_of_opNorm_le (wickVertexDyadic_proj_norm E hI) a
  have hHigh : ‖E.P (Ioi b₀) z‖ ≤ K*‖v‖ := by
    dsimp only [K]
    rw [mul_assoc D _ ‖v‖, mul_assoc D _ ‖v‖]
    exact (hproj measurableSet_Ioi z).trans
      (hzn.trans (mul_le_mul_of_nonneg_left
        (hyn.trans (mul_le_mul_of_nonneg_left hxn hD.le)) hD.le))
  have hzTail : Graph (E.power (2*m)) u (E.P (Ioi b₀) z) :=
    projectionGraph measurableSet_Ioi (powerMeas _) hzGraph
  obtain ⟨q, hq, hqn⟩ := powerMidpoint hE (show 0 ≤ 2*m by positivity)
    ((powerZero E u u).mpr rfl) hzTail
  rw [show (0+2*m)/2 = m by ring] at hq
  let ε := Real.exp (-(γ/2)*L^(1/16 : ℝ))
  have hε : 0 ≤ ε := Real.exp_nonneg _
  have hε₂ : ε^2 = Real.exp (-γ*L^(1/16 : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hLow : ‖u‖ ≤ 2*ε^2*‖v‖ := by
    rw [hε₂]
    exact hTail B hg hBand hOpening b σ
  have hGraphNorm : ‖q‖ ≤ Real.sqrt (2*K)*ε*‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*K)]
    calc
      _ ≤ (2*ε^2*‖v‖)*(K*‖v‖) :=
        hqn.trans (mul_le_mul hLow hHigh (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hVNorm : ‖v‖ ≤ 2*G₀ L*L^2*|b| := by
    have hFree : ‖f‖ ≤ ‖r‖ := by
      change ‖E.bounded (forward c.hbar σ) r‖ ≤ ‖r‖
      simpa only [one_mul] using (E.bounded (forward c.hbar σ)).le_of_opNorm_le
        (boundedNorm E (forwardBB _ _) zero_le_one fun e => (forwardNorm _ _ e).le) r
    exact (hproj measurableSet_Iic f).trans
      (hFree.trans (hStrength L hL B hg hBand hNorm hOpening b))
  refine ⟨q, hq, hGraphNorm.trans ?_⟩
  calc
    _ ≤ Real.sqrt (2*K)*ε*(2*G₀ L*L^2*|b|) :=
      mul_le_mul_of_nonneg_left hVNorm (by positivity)
    _ = (2*Real.sqrt (2*K)*G₀ L*|b|)*(L^2*ε) := by ring
    _ ≤ (2*Real.sqrt (2*K)*G₀ L*|b|)*(C₀/L^j) :=
      mul_le_mul_of_nonneg_left (hDecay (zero_lt_one.trans_le hL)) (by positivity [hG₀pos L])
    _ = _ := by dsimp only [G]; ring

/-- The same leakage price at the literal scaled date, with the entered
prefix fixed on its laboratory energy floor. -/
theorem rareReturn_closing_colour_scaled_prefix_leakage {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z P : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M J b₀ dMax : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hb₀ : 0 < b₀) (hMax : 0 < dMax)
    (hPrefix : ∀ v, (S.fock c.hbar).energy.P (Iic dMax) v = v → P v = v) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∀ {m : ℝ}, 0 ≤ m → ∀ j : ℕ,
      ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
      (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ J →
      let g := L • dilate L f
      ∀ {opening : H.E},
      HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
      ∀ b T σ : ℝ,
      let E := (S.fock c.hbar).energy
      let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
      let v := E.P (Iic d) ((S.fock c.hbar).free (L*T*σ) r)
      E.graphBound m (E.P (Ioi b₀) (Z (P v))) (G L/L^j*|b|) := by
  obtain ⟨d, hd₀, hdb, hdMax, hGraph⟩ := rareReturn_closing_colour_incident_leakage
    C R hρ hρ₀ hρ₁ w hd hcap S Z hZ A hδ hM hJ hb₀ hMax
  refine ⟨d, hd₀, hdb, hdMax, ?_⟩
  intro m hm j
  obtain ⟨G, hG, hGpos, hGraph⟩ := hGraph hm j
  refine ⟨G, hG, hGpos, ?_⟩
  filter_upwards [hGraph, eventually_gt_atTop (0 : ℝ)] with L hGraph hL
  intro B f hf hBand hNorm g opening hOpening b T σ E r v
  obtain ⟨hg, hgBand, hgNorm⟩ := scaled_annular_label hL hf hBand hNorm
  have hFix : E.P (Iic dMax) v = v :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hdMax).1 ((S.fock c.hbar).free (L*T*σ) r)
  rw [hPrefix v hFix]
  exact hGraph B hg hgBand hgNorm hOpening b (L*T*σ)

end QG.Scalar.Fields
