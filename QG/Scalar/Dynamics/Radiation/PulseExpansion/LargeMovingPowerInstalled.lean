import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerLow
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingCutComm
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingJoin
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerOrbit
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerPrefix
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingPrefixStone
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShift

/-! Signed graph transport on the installed colour after both strong limits. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false

variable {c : Constants} {N : ℕ}

set_option maxHeartbeats 2600000 in
/-- A translated installed colour preserves the prescribed scaled energy
graph on either signed interval. Both limits use the original installed rows. -/
theorem idealColourFinite_moving_installed_power_graph (x : Realized c) (S : Sectors x.H)
    (P : WickVertexCubeFamily N) (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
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
    (A : ℕ → ℝ) (p m : ℕ) (hm : 1 ≤ m) {F δ : ℝ} (hF : 1 ≤ F) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    ∃ K ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (i : Fin 2) {t : ℝ}, |t| ≤ 1 →
      ∀ {b : ℝ}, |b| ≤ L^(-δ) → ∀ X : IdealColourFinitePath (-1/c.hbar) t,
      (∀ s ∈ uIcc 0 t, ∃ y, MovingPowerCentre c L A δ y ∧ X.centre s = dilate L (L • toAmp c y)) →
      (∀ s ∈ uIcc 0 t, normAmp (X.centre s) ≤ F*L*|b| ∧
        ∀ k ∉ pulseRegion L p, X.centre s k = 0) →
      (∀ᶠ M : ℕ in atTop, ∀ s ∈ uIcc 0 t,
        let J := wickVertexDyadic_colourBlockPrefix w.d i M
        let Z := pulseContactBlock S B J
        PulseSymbolTest S c Z L (X.centre s) (X.velocity s) (X.scalar s) ∧
        (∀ᵐ k ∂volume, k ∉ pulseRegion L p →
          (idealColourVelocity S c Z (X.amplitude s) - X.velocity s) k = 0)) →
      ∀ {r : ℝ}, 1 ≤ r → r ≤ L^(901/1000 : ℝ) → ∀ {v : x.H.E} {H : ℝ}, ‖v‖ ≤ H →
      (∀ j : ℕ, j ≤ 2000*m → (S.fock (L*c.hbar)).energy.graphBound j v (H*r^j)) →
      (S.fock (L*c.hbar)).energy.graphBound (m : ℝ)
        ((S.displacement (X.centre t)).symm (V i t (S.displacement (X.centre 0) v)))
        (K*H*r^m) := by
  let q := 2000*m
  have hq : 1 ≤ q := by dsimp only [q]; omega
  have hcap (n : ℕ) :
      w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ := (hw.cap n).le
  obtain ⟨V₀, T, hRef, hLimit, hApprox⟩ := pulseColour_approx_power P R₀ hρ hρ₀ hρ₁ w hw S U hRows
  obtain ⟨Ccut, hCcut, hACut⟩ :=
    idealColourFinite_moving_cut_commutator P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows q
  obtain ⟨Cflow, hCflow, hFlow⟩ :=
    idealColourFinite_scaledFlows_through P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows (max 253 (2*m))
  obtain ⟨_, _, hPrefix⟩ := pulse_prefix_price P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef
  let Cjoin := |-1/c.hbar| * (2*Ccut+8)+Ccut
  let C := max Cflow Cjoin
  have hC : 1 ≤ C := hCflow.trans (le_max_left _ _)
  obtain ⟨K, hK, hOrbit⟩ := idealColourFinite_moving_orbit_power_graph x S m hm A δ hC
  have hQ := idealColourFinite_moving_prefix_power_quadratic_commutator P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef
    q p hq hδ (zero_le_one.trans hF)
  have hStone := idealColourFinite_moving_prefix_stone_commutator S c q p hq
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), (hApprox hδ hδ').moving_low A q, hQ, hStone] with L hL hLow hQ hStone
  intro i t ht b hb X hCentre hPulse hTest r hr hRange v H hv hIn
  let E := (S.fock (L*c.hbar)).energy
  let a := S.displacement (X.centre 0) v
  let Dt := (S.displacement (X.centre t)).symm
  let d := L^(-96/1000 : ℝ)
  let Cw := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ : 0 < d := Real.rpow_pos_of_pos hL₀ _
  have hE : E.nonnegative := (S.energyScale (mul_pos hL₀ c.quantum)).nonnegative
  have hε : 0 ≤ (L⁻¹)^q := by positivity
  have hErr : d^q * (L⁻¹)^q ≤ (L⁻¹)^q := by
    exact mul_le_of_le_one_left hε
      (pow_le_one₀ hd₀.le (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)))
  have hDom := idealColourFinite_moving_cut_domain S c q hd₀.le
  have hFlows (M k j : ℕ) (hj : j ≤ max 253 (2*m)) :
      RareReturnOrderedPowerFlow (S.fock c.hbar).energy (idealColourFiniteGroup w S U i M k) j C := by
    have hLab : RareReturnOrderedPowerFlow (S.fock c.hbar).energy
        (idealColourFiniteGroup w S U i M k) j Cflow := by
      have hUnit := hFlow (L := 1) zero_lt_one i M k j hj
      rwa [show 1*c.hbar = c.hbar from one_mul _] at hUnit
    intro s hs v z hz
    obtain ⟨u, hu, huN⟩ := hLab s hs hz
    exact ⟨u, hu, huN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  change E.graphBound (m : ℝ) (Dt (V i t a)) (K*H*r^m)
  apply wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg m)
    ((Dt.continuous.tendsto (V i t a)).comp ((hColour i a).tendsto_at t))
  filter_upwards [hTest] with M hTest
  have hWindow' : Tendsto (fun k => idealColourFiniteGroup w S U i M k t a)
      atTop (𝓝 (W i M (-t/c.hbar) a)) := by
    simpa only [idealColourFiniteGroup_apply] using hWindow i M (-t/c.hbar) a
  apply wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg m)
    ((Dt.continuous.tendsto (W i M (-t/c.hbar) a)).comp hWindow')
  filter_upwards [hLow M] with k hk
  let A₀ := idealColourFinitePrefix w S U i M k
  have hGroup (s : ℝ) (u : x.H.E) : idealColourFiniteGroup w S U i M k s u =
      exp ((((-1/c.hbar*s : ℝ) : ℂ) * Complex.I) • A₀) u := by
    rw [idealColourFiniteGroup_apply, show -1/c.hbar*s = -s/c.hbar by ring]
  have hA₀ := idealColourFinitePrefix_selfAdjoint w S U i M k
  have hWeight (s : ℝ) (hs : s ∈ uIcc 0 t) :
      Amplitude (weightAmp (softConcentrationWeight c 255) (X.centre s)) :=
    (hTest s hs).1.choose_spec.1
  have h253 : RareReturnOrderedPowerFlow (S.fock c.hbar).energy
      (idealColourFiniteGroup w S U i M k) 253 C := by
    simpa only [Nat.cast_ofNat] using hFlows M k 253 (le_max_left _ _)
  refine hOrbit hL hr hRange ht X hCentre hWeight hA₀ hGroup h253
    (hFlows M k (2*m) (le_max_right _ _)) ?_ hv hIn
  intro s hs u hu Y hY y yw hy hyw
  obtain ⟨η, hη, hCentreEq⟩ := hCentre s hs
  obtain ⟨hNorm, hSupp⟩ := hPulse s hs
  obtain ⟨hTest, hδSupp⟩ := hTest s hs
  obtain ⟨hX, hXW, _, hδW, hδN⟩ := hTest
  let Z := pulseContactBlock S B (wickVertexDyadic_colourBlockPrefix w.d i M)
  let δ := idealColourVelocity S c Z hX - X.velocity s
  obtain ⟨hg, hgW⟩ := X.velocity_amplitude s hs
  have hδAmp : Amplitude δ := amplitude_sub (idealColourVelocity_amplitude S c Z hX) hg
  have hδGraph {Z' : Spectrum x.H} (hZ' : Stone Z' (fun s => S.displacement (s • δ))) :=
    hStone hδAmp hδW hδN hδSupp hd₀.le hZ'
  obtain ⟨hT, hZ, hSymbol, _⟩ := hPrefix i M (T M i) (hLimit M i)
  have hLow' := hk i hη
  rw [← hCentreEq] at hLow'
  obtain ⟨hQSym, hQComm⟩ := hQ i M (T M i) (hLimit M i) hb hX hXW hSupp hNorm
  have hPos (a : x.H.E) : 0 ≤ (L⁻¹)^q * ‖a‖ + ‖Cw a‖ := by positivity
  have hBound := idealColourFinite_moving_commutator_join S c hA₀ (T M i) hT hZ hSymbol
    hX hXW hg hgW hδW q hd₀.le hε (zero_le_one.trans hCcut) hε hErr
    hLow' hDom (fun v => hACut i M k hd₀ v) hQSym
    (fun v => (hQComm hd₀.le hDom v).trans (le_mul_of_one_le_left (hPos v) hCcut))
    (fun {_} hZ => by
      obtain ⟨hZDom, hZBound⟩ := hδGraph hZ
      exact ⟨hZDom, fun v {_ _} hz hzw =>
        (hZBound v hz hzw).trans (le_mul_of_one_le_left (hPos v) hCcut)⟩)
    ⟨u, hu⟩ hY hy hyw
  exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hPos u))

end QG.Scalar.Dynamics.Radiation
