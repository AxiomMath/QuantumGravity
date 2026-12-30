import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegion
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickPrefix
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBound

/-! The finite set of contacts that can enter a prescribed finite
annulus. All larger prefixes have identical scalar and velocity there. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private idealColourVelocity_pair idealColourVelocityBra
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz
open private idealColourVelocity_eq_of_pair
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws
open private idealColourAmp_ae_zero idealColourPower_norm_one
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

variable {c : Constants} {N : ℕ} {H : Hilbert}
    {P : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H} {L : ℝ}

private theorem pulseVelocity_insert (S : Sectors H) (c : Constants)
    (U V : Op H) {X : Amp} (hX : Amplitude X) :
    idealColourVelocity S c (U+V) hX =ᵐ[volume]
      idealColourVelocity S c U hX + idealColourVelocity S c V hX := by
  have ha := idealColourVelocity_amplitude S c U hX
  have hb := idealColourVelocity_amplitude S c V hX
  apply idealColourVelocity_eq_of_pair (idealColourVelocity_amplitude S c _ hX) (amplitude_add ha hb)
  intro a h
  rw [pair_add_right ha hb h, idealColourVelocity_pair S c _ hX h,
    idealColourVelocity_pair S c U hX h, idealColourVelocity_pair S c V hX h]
  simp only [idealColourVelocityBra, add_apply, inner_add_right, mul_add]
  abel

theorem pulseVelocity_sum (S : Sectors H) (c : Constants)
    (B : ℕ → Op H) (J : Finset ℕ) {X : Amp} (hX : Amplitude X) :
    idealColourVelocity S c (pulseContactBlock S B J) hX =ᵐ[volume]
      ∑ n ∈ J, idealColourVelocity S c (wickVertexDyadic_physicalSymmetry S (B n)) hX := by
  unfold pulseContactBlock
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    apply idealColourAmp_ae_zero (idealColourVelocity_amplitude S c _ hX)
    exact le_antisymm (by simpa using idealColourVelocity_norm S c 0 hX) (Real.sqrt_nonneg _)
  | insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (pulseVelocity_insert S c _ _ hX).trans (EventuallyEq.rfl.add ih)

theorem pulseRegion_unused {q n : ℕ} {X : Amp} (hX : ∀ k ∉ pulseRegion L q, X k = 0)
    (h : ¬ (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty) :
    idealColourLocalCenter w n X = 0 := by
  funext k
  by_cases hk : k ∈ idealColourLocalRegion w n
  · rw [idealColourLocalCenter,indicator_of_mem hk]
    exact hX k (fun h' => h ⟨k,hk,h'⟩)
  · exact indicator_of_notMem hk _

private theorem pulseRegion_unused_symbols (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (hB : PulseContacts P R ρ w S B)
    {q n : ℕ} {X : Amp} (hX : Amplitude X) (hs : ∀ k ∉ pulseRegion L q, X k = 0)
    (h : ¬ (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty) :
    let A := wickVertexDyadic_physicalSymmetry S (B n)
    idealColourSymbol S A X X = 0 ∧ idealColourVelocity S c A hX =ᵐ[volume] 0 := by
  intro A
  have hZ := pulseRegion_unused hs h
  have h0 : datedGapPower S 1 0 = 0 := norm_eq_zero.mp (by
    rw [idealColourPower_norm_one S zero_amplitude,normAmp_zero])
  constructor
  · have hEq := (idealColourLocal_symbols P R ρ hρ₀ hρ₁ w S n (B n) (hB n)
      hX zero_amplitude zero_amplitude).1
    rw [hZ] at hEq
    rw [← hEq, idealColourSymbol,h0,map_zero,inner_zero_right,inner_zero_left,add_zero]
  · apply idealColourAmp_ae_zero (idealColourVelocity_amplitude S c A hX)
    have hNorm := (idealColourVelocity_shell_local P R ρ hρ₀ hρ₁ w S n (B n) (hB n) hX).2.2
    exact le_antisymm (by simpa [hZ] using hNorm) (Real.sqrt_nonneg _)

/-- A prefix-independent propagation statement, also for the velocity
evaluated at an intermediate point on the polynomial path. -/
theorem pulseRegion_velocity (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : PulseContacts P R ρ w S B) {q : ℕ}
    (hL : 1 ≤ L) (hSize : 6 * pulseWidth L^q ≤ L) (J : Finset ℕ)
    {X : Amp} (hX : Amplitude X) (hs : ∀ k ∉ pulseRegion L q, X k = 0) :
    ∀ᵐ k ∂volume, k ∉ pulseRegion L (q+1) →
      idealColourVelocity S c (pulseContactBlock S B J) hX k = 0 := by
  let g n := idealColourVelocity S c (wickVertexDyadic_physicalSymmetry S (B n)) hX
  have hn (n : ℕ) : ∀ᵐ k ∂volume, k ∉ pulseRegion L (q+1) → g n k = 0 := by
    by_cases h : (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty
    · have hI := (pulseRegion_shell w hL hSize h).2.2.2.2
      filter_upwards [(idealColourVelocity_shell_local P R ρ hρ₀ hρ₁ w S n (B n) (hB n) hX).1]
        with k hk hk'
      exact hk (mt (@hI k) hk')
    · filter_upwards [(pulseRegion_unused_symbols hρ₀ hρ₁ hB hX hs h).2] with k hk _
      exact hk
  filter_upwards [pulseVelocity_sum S c B J hX,ae_all_iff.mpr hn] with k hk hv hk'
  rw [hk, Finset.sum_apply]
  exact Finset.sum_eq_zero fun n _ => hv n hk'

theorem pulseRegion_polar (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : PulseContacts P R ρ w S B) {q : ℕ}
    (hL : 1 ≤ L) (hSize : 6 * pulseWidth L^q ≤ L) (J : Finset ℕ)
    {X Y : Amp} (hX : Amplitude X) (hY : Amplitude Y)
    (hs : ∀ k ∉ pulseRegion L q, X k = 0) (ht : ∀ k ∉ pulseRegion L q, Y k = 0) :
    ∀ᵐ k ∂volume, k ∉ pulseRegion L (q+1) →
      idealColourVelocityPolar S c (pulseContactBlock S B J) hX hY k = 0 := by
  have hp := pulseRegion_velocity hρ₀ hρ₁ hB hL hSize J (amplitude_add hX hY)
    (fun k hk => by rw [Pi.add_apply,hs k hk,ht k hk,zero_add])
  have hm := pulseRegion_velocity hρ₀ hρ₁ hB hL hSize J (amplitude_sub hX hY)
    (fun k hk => by rw [Pi.sub_apply,hs k hk,ht k hk,sub_zero])
  filter_upwards [hp,hm] with k hp hm hk
  simp [idealColourVelocityPolar,hp hk,hm hk]

end QG.Scalar.Dynamics.Radiation
