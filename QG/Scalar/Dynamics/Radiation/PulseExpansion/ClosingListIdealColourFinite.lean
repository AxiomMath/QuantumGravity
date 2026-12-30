import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFiniteGraph

/-! The signed colour comparison on bounded compressions and its two strong limits. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open private innerPulseComoving from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
open private innerPulseColour_letter innerPulseColour_time innerPulseColour_endpoint from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- Laboratory centre and action on the signed comparison interval. These
data are fixed before the prefix and energy compression are chosen. -/
structure IdealColourFinitePath (κ t : ℝ) where
  centre : ℝ → Amp
  velocity : ℝ → Amp
  action : ℝ → ℝ
  scalar : ℝ → ℝ
  amplitude : ∀ s, Amplitude (centre s)
  weighted : ∀ s, Amplitude (weightAmp (labelWeight 1) (centre s))
  velocity_amplitude : ∀ s ∈ uIcc 0 t, Amplitude (velocity s) ∧
    Amplitude (weightAmp (labelWeight 1) (velocity s))
  centre_derivative : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => ampLp (centre r)) (ampLp (velocity s)) s
  weighted_derivative : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (centre r)))
    (ampLp (weightAmp (labelWeight 1) (velocity s))) s
  action_derivative : ∀ s ∈ uIcc 0 t, HasDerivAt action
    (κ * scalar s - (pairAmp (centre s) (velocity s)).im) s

/-- The bounded generator commutator on the reached reference column,
with the ordinary centre velocity and scalar terms displayed separately. -/
def IdealColourFiniteDefect (S : Sectors H) (A : Op H) (h κ : ℝ)
    (X g : Amp) (v : H.E) (r Q E : ℝ) : Prop :=
  ∀ {z₁ y : H.E}, Graph ((S.fock h).energy.power 1) v z₁ →
    (∃ B : Spectrum H, Stone B (fun s => S.displacement (s • g)) ∧ Graph B.operator v y) →
    ∃ q e : H.E,
      A (S.displacement X v) - S.displacement X (A v) - S.displacement X (κ⁻¹ • y + r • v) =
        S.displacement X (q+e) ∧ ‖κ • q‖ ≤ Q * ‖z₁‖ ∧ ‖κ • e‖ ≤ E

theorem idealColourFinite_reference_bound (S : Sectors H) {h κ : ℝ} (hh : 0 < h) (hκ : κ ≠ 0)
    {A : Op H} (hA : IsSelfAdjoint A) {U : ℝ → Unitary H H}
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    (v : H.E) {t : ℝ} (X : IdealColourFinitePath κ t)
    {M₁ Q E : ℝ} (hQ : 0 ≤ Q)
    (hFirst : ∀ s ∈ uIcc 0 t, (S.fock h).energy.graphBound 1 (U s v) M₁)
    (hDefect : ∀ s ∈ uIcc 0 t,
      IdealColourFiniteDefect S A h κ (X.centre s) (X.velocity s) (U s v) (X.scalar s) Q E) :
    let F := fun s => cis (X.action s) • S.displacement (X.centre s) (U s v)
    ‖F t - U t (F 0)‖ ≤ (Q * M₁ + E) * |t| := by
  obtain ⟨K, hK, hWave⟩ := boundedSelfAdjointSpectrum A hA
  have hU' (s : ℝ) (a : H.E) : U s a = K.bounded (wave (κ*s)) a := by
    rw [hU, ← hWave]
    rfl
  have hBase : Graph K.operator v (A v) := by
    rw [hK, everywhereGraph]
  apply idealColour_reference_bound S hh hκ hU' hBase t X.amplitude X.weighted X.velocity_amplitude
    X.centre_derivative X.weighted_derivative X.action_derivative hQ hFirst
  intro s hs z₁ y hz₁ hy
  obtain ⟨q, e, hIdentity, hq, he⟩ := hDefect s hs hz₁ hy
  have hCommuting : A (U s v) = U s (A v) := by
    have h := (idealColour_orbit hκ hU' hBase s).1
    rwa [hK, everywhereGraph] at h
  refine ⟨q, e, ?_, hq, he⟩
  rw [hK, everywhereGraph, ← hCommuting]
  let D := S.displacement (X.centre s)
  calc
    A (D (U s v)) = (A (D (U s v)) - D (A (U s v)) - D (κ⁻¹ • y + X.scalar s • U s v)) +
        D (A (U s v)) + D (κ⁻¹ • y + X.scalar s • U s v) := by abel
    _ = _ := by
      change _ = D (A (U s v) + κ⁻¹ • y + X.scalar s • U s v + q + e)
      rw [show A (D (U s v)) - D (A (U s v)) - D (κ⁻¹ • y + X.scalar s • U s v) = D (q+e)
        from hIdentity]
      simp only [map_add]
      abel

/-- The fixed endpoint displacement and phase pass through the two strong
limits on the incident column and its displaced initial value. -/
theorem idealColourFinite_limit_bound {F : ℕ → ℕ → H.E → H.E} {W : ℕ → H.E → H.E}
    {V : H.E → H.E} (hF : ∀ M a, Tendsto (fun k => F M k a) atTop (𝓝 (W M a)))
    (hW : ∀ a, Tendsto (fun M => W M a) atTop (𝓝 (V a)))
    (D : H.E →L[ℂ] H.E) (a v : H.E) {C : ℝ}
    (hBound : ∀ᶠ M in atTop, ∀ᶠ k in atTop, ‖D (F M k v) - F M k a‖ ≤ C) :
    ‖D (V v) - V a‖ ≤ C := by
  apply le_of_tendsto ((((D.continuous.tendsto (V v)).comp (hW v)).sub (hW a)).norm)
  filter_upwards [hBound] with M hM
  exact le_of_tendsto ((((D.continuous.tendsto (W M v)).comp (hF M v)).sub (hF M a)).norm) hM

/-- A signed old-colour letter on incident energy graphs through order
three, using only the bounded commutator on the literal compressed rows.
The energy-compression limit is taken first on each fixed colour prefix. -/
theorem innerPulseColour_finite_prices {N : ℕ} (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (U : Fin 2 → ℕ → ℕ → Op x.H) (W : Fin 2 → ℕ → ℝ → Unitary x.H x.H)
    (V : Fin 2 → ℝ → Unitary x.H x.H)
    (hRows : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R₀ ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v)
    (hWindow : ∀ i M (s : ℝ) (u : x.H.E), Tendsto
      (fun k => exp (((s : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) u)
      atTop (𝓝 (W i M s u)))
    (hColour : ∀ i (u : x.H.E), TendstoUniformly
      (fun M s => W i M (-s/c.hbar) u) (fun s => V i s u) atTop) :
    ∃ C ≥ (1 : ℝ), ∀ (T : ℝ) (f : Amp) {L : ℝ}, 1 ≤ L → ∀ (b : ℝ)
      (labels : ℕ → Amp) (angle : ℕ → ℝ) {j : ℕ}, j < 11 → ∀ {i : Fin 2} {t : ℝ},
      innerPulseColourSlot j = some (i,t) → ∀ (X : IdealColourFinitePath (-1/c.hbar) t),
      Amplitude (labels j) → Amplitude (labels (j+1)) →
      X.centre 0 = dilate L (labels j) → X.centre t = dilate L (labels (j+1)) →
      X.action 0 = 0 → angle j = -X.action t →
      ∀ {G R D : ℝ}, 0 ≤ G → ∀ {u : x.H.E},
      (∀ m : ℕ, m ≤ 3 → x.F.energy.graphBound m u (R ^ m * D)) →
      (∀ᶠ M in atTop, ∀ᶠ k in atTop, ∀ s ∈ uIcc 0 t,
        IdealColourFiniteDefect S (idealColourFinitePrefix w S U i M k) (L*c.hbar) (-1/c.hbar)
          (X.centre s) (X.velocity s) (idealColourFiniteGroup w S U i M k s (S.scaling L u))
          (X.scalar s) (G * |b|) (G * L^(-(2 : ℝ)) * (C * (R^3*D)))) →
      ‖idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle j u -
        innerPulseLetter x A S B V T f L 0 j u‖ ≤
          (C*G) * (|b| * R + L^(-(2 : ℝ))*R^3) * D := by
  obtain ⟨C, hC, hFlow⟩ := idealColourFinite_scaledFlows P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows
  refine ⟨C, hC, ?_⟩
  intro T f L hL b labels angle j hj i t hSlot X ha hb hIn hOut hθ hAngle G R D hG u hIncident hDefect
  have hL₀ := zero_lt_one.trans_le hL
  let v := S.scaling L u
  have hTime := innerPulseColour_time hj hSlot
  have hκ : -1 / c.hbar ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hInv (a : Fin 2) : (V a 1).symm = V a (-1) :=
    splitting_timeOne_inverse P R₀ hρ hρ₀ hρ₁ w hd S a
      (U a) (W a) (V a) (hRows a) (hWindow a) (hColour a)
  have hZero (z : x.H.E) : V i 0 z = z := by
    have hW₀ (M : ℕ) : W i M 0 z = z := by
      have h₀ : Tendsto (fun k => exp (((0 : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) z)
          atTop (𝓝 z) := by simp
      exact (tendsto_nhds_unique h₀ (hWindow i M 0 z)).symm
    have h := (hColour i z).tendsto_at (0 : ℝ)
    simp only [neg_zero, zero_div, hW₀] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  let Dₜ : x.H.E →L[ℂ] x.H.E := cis (X.action t) •
    (S.displacement (X.centre t)).toLinearIsometry.toContinuousLinearMap
  let a := cis (X.action 0) • S.displacement (X.centre 0) (V i 0 v)
  let price := (C*G) * (|b| * R + L^(-(2 : ℝ))*R^3) * D
  have hTrans (M k m : ℕ) (hm : m ≤ 3) (s : ℝ) (hs : s ∈ uIcc 0 t) :
      (S.fock (L*c.hbar)).energy.graphBound m (idealColourFiniteGroup w S U i M k s v)
        (C * (R ^ m * D)) := by
    obtain ⟨z, hz, hn⟩ := hIncident m hm
    rw [hF] at hz
    have hScaled : Graph ((S.fock (L*c.hbar)).energy.power m) v (S.scaling L z) :=
      (rareReturn_ordered_scaledGraph S c hL₀ m _ _).mpr (by
        simpa only [v, LinearIsometryEquiv.symm_apply_apply] using hz)
    obtain ⟨y, hy, hyN⟩ := hFlow hL₀ i M k m hm s (ordered_signed_interval hTime.le hs) hScaled
    rw [LinearIsometryEquiv.norm_map] at hyN
    exact ⟨y, hy, hyN.trans (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hC))⟩
  have hPay : ‖Dₜ (V i t v) - V i t a‖ ≤ price := by
    have hWindow' (M : ℕ) (z : x.H.E) : Tendsto
        (fun k => idealColourFiniteGroup w S U i M k t z) atTop (𝓝 (W i M (-t/c.hbar) z)) := by
      simpa only [idealColourFiniteGroup_apply] using hWindow i M (-t/c.hbar) z
    refine idealColourFinite_limit_bound hWindow' (fun z => (hColour i z).tendsto_at t) Dₜ a v ?_
    filter_upwards [hDefect] with M hM
    filter_upwards [hM] with k hk
    let A₀ := idealColourFinitePrefix w S U i M k
    have hGroup (s : ℝ) (z : x.H.E) : idealColourFiniteGroup w S U i M k s z =
        exp (((((-1/c.hbar)*s : ℝ) : ℂ) * Complex.I) • A₀) z := by
      rw [idealColourFiniteGroup_apply, show (-1/c.hbar)*s = -s/c.hbar by ring]
    have h := idealColourFinite_reference_bound S (mul_pos hL₀ c.quantum) hκ
      (idealColourFinitePrefix_selfAdjoint w S U i M k) hGroup v X (mul_nonneg hG (abs_nonneg _))
      (by simpa only [Nat.cast_one] using hTrans M k 1 (by norm_num)) hk
    have h₀ : idealColourFiniteGroup w S U i M k 0 v = V i 0 v := by
      rw [hZero, idealColourFiniteGroup_apply]
      simp
    change ‖Dₜ (idealColourFiniteGroup w S U i M k t v) - idealColourFiniteGroup w S U i M k t a‖ ≤ price
    simp only [a, ← h₀]
    exact h.trans_eq (by simp only [price, hTime, mul_one, pow_one]; ring)
  have hLetter (β : ℝ) := innerPulseColour_letter A S B V hInv T f L β hj hSlot
  have hMoving : idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle j u =
      idealMovingLetter S (fun _ => innerPulseComoving x L (V i t)) labels angle j u := by
    simp only [idealMovingLetter, hLetter]
  rw [hMoving, hLetter 0, innerPulseColour_endpoint S hF hL₀ (V i) hZero
    labels angle j u ha hb hIn hOut hθ hAngle]
  simpa only [Dₜ, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, a, v, price] using hPay

end QG.Scalar.Dynamics.Radiation
