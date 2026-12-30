import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerNorm
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSymbolMotion

/-! The power-small norm comparison on the original installed colour slots. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private innerPulseColour_time from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ}

set_option maxHeartbeats 1800000 in
/-- The symbol tests on a power-small path control the norm error of the
actual displaced colour letter on every incident ball of the selected order. -/
theorem powerMovingColour_prices (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (a : Shear c) (S : Sectors x.H) (B' : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (U : Fin 2 → ℕ → ℕ → Op x.H) (W : Fin 2 → ℕ → ℝ → Unitary x.H x.H)
    (V : Fin 2 → ℝ → Unitary x.H x.H)
    (hRows : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R₀ ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v)
    (hWindow : ∀ i M (s : ℝ) (u : x.H.E), Tendsto
      (fun k => exp (((s : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) u)
      atTop (𝓝 (W i M s u)))
    (hColour : ∀ i (u : x.H.E), TendstoUniformly
      (fun M s => W i M (-s/c.hbar) u) (fun s => V i s u) atTop)
    {B : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B)
    (A : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    ∃ k : ℕ, 3 ≤ k ∧ ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (T : ℝ) (f : Amp) (b : ℝ) (labels : ℕ → Amp) (θ : ℕ → ℝ)
      {j : ℕ} {i : Fin 2} {t : ℝ}, j < 11 → innerPulseColourSlot j = some (i,t) →
      ∀ X : IdealColourFinitePath (-1/c.hbar) t,
      Amplitude (labels j) → Amplitude (labels (j+1)) →
      X.centre 0 = dilate L (labels j) → X.centre t = dilate L (labels (j+1)) →
      X.action 0 = 0 → θ j = -X.action t →
      (∀ s ∈ uIcc 0 t, ∃ y, MovingPowerCentre c L A δ y ∧ X.centre s = dilate L (L • toAmp c y)) →
      ∀ {G : ℝ},
      (∀ᶠ M : ℕ in atTop, ∀ s ∈ uIcc 0 t,
        let J := wickVertexDyadic_colourBlockPrefix w.d i M
        PulseSymbolTest S c (pulseContactBlock S B J) L (X.centre s) (X.velocity s) (X.scalar s) ∧
        pulseQuadraticCost w L (X.centre s) J ≤ |G| *|b|) →
      ∀ {R D : ℝ}, 1 ≤ R → R ≤ 2*L^(1/100:ℝ) → 0 ≤ D →
      ∀ {u : x.H.E}, (∀ m : ℕ, m ≤ k → x.F.energy.graphBound m u (R^m*D)) →
      ‖idealMovingLetter S (innerPulseLetter x a S B' V T f L b) labels θ j u -
        innerPulseLetter x a S B' V T f L 0 j u‖ ≤
        C*(1+|G|)* (|b| *R + L^(-(2:ℝ))*R^3)*D := by
  have hcap (n : ℕ) :
      w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ := (hw.cap n).le
  obtain ⟨V₀,T₀,hRef,hLimit,hApprox⟩ := pulseColour_approx_power P R₀ hρ hρ₀ hρ₁ w hw S U hRows
  obtain ⟨C,hC,hPrice⟩ := innerPulseColour_finite_prices P R₀ hρ hρ₀ hρ₁ w hd hcap
    a S B' hF U W V hRows hWindow hColour
  obtain ⟨k,hk,hOrbit⟩ := (hApprox hδ hδ').orbit hF A
  obtain ⟨K,hK,hRun⟩ := idealColourFinite_scaledFlows_through P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows k
  obtain ⟨J₀,hJ₀,hShift⟩ := pulse_wick_shift P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef
  let K₀ := K*(1+2*|-1/c.hbar|)
  let F := 1+J₀+K₀
  have hK₀ : 0 ≤ K₀ := mul_nonneg (zero_le_one.trans hK) (by positivity)
  have hF₁ : 1 ≤ F := by dsimp only [F]; linarith
  refine ⟨k,hk,C*F,one_le_mul_of_one_le_of_one_le hC hF₁,?_⟩
  filter_upwards [hOrbit hC hK hRun,hShift,eventually_ge_atTop (1:ℝ)] with L hOrbit hShift hL
  intro T f b labels θ j i t hj hSlot X ha hb hIn hOut hStart hPhase hCentre G hTest R D hR hR' hD u hu
  let H := |J₀*G| + K₀
  have hH : 0 ≤ H := add_nonneg (abs_nonneg _) hK₀
  have hPay := hPrice T f hL b labels θ hj hSlot X ha hb hIn hOut hStart hPhase hH
    (fun m hm => hu m (hm.trans hk))
  refine (hPay ?_).trans ?_
  · filter_upwards [hTest] with M hM
    filter_upwards [hOrbit M] with n hn
    intro s hs
    obtain ⟨y,hy,hyX⟩ := hCentre s hs
    obtain ⟨hSym,hCost⟩ := hM s hs
    have hS : PulseWickShift S c (T₀ M i) L (X.centre s) (X.velocity s) (X.scalar s)
        (|J₀*G| *|b|) (L^(-(2:ℝ))) := by
      rw [abs_mul, abs_of_nonneg hJ₀, mul_assoc]
      exact hShift i M _ (hLimit M i) (X.velocity_amplitude s hs).1 hSym hCost
    intro z y' hz hy'
    exact hn i (ordered_signed_interval (innerPulseColour_time hj hSlot).le hs)
      hy hyX hS hR hR' hD hu hz hy'
  · have hH' : H ≤ F*(1+|G|) := by
      dsimp only [H]
      rw [abs_mul, abs_of_nonneg hJ₀]
      calc
        _ ≤ F*|G| + F := add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [F]; linarith)
          (abs_nonneg _)) (by dsimp only [F]; linarith)
        _ = _ := by ring
    have hBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH' (zero_le_one.trans hC))
      (by positivity : 0 ≤ |b| *R+L^(-(2:ℝ))*R^3)) hD
    simpa only [mul_assoc] using hBound

end QG.Scalar.Dynamics.Radiation
