import QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunTrack
import QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunPrice
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerInstalled
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCompare
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLetters

/-! The free references and the comoving graphs on the actual eight
signed colour slots and both impulse slots of a power-small run. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private innerPulseComoving innerPulseComoving_apply
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
open private innerPulseColour_letter innerPulseColour_time
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private innerPulse_cases from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

open private pulseMovingLetter_undilate from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLetters
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ} {L b : ℕ → ℝ}

set_option maxHeartbeats 2200000 in
theorem powerRun_letters (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (Z : Unitary x.H x.H) (hZ : w.Rotation P R₀ ρ S Z)
    (hL : Tendsto L atTop atTop) (T : ℝ) {a : Amp} (ha : Annular a)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀)
    {d : ℕ} (hd' : 64 ≤ d) (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16:ℝ)/d))
    {G : ℝ → ℝ} {q : ℕ} {Y v : ℕ → Amp} {X : ℕ → ℕ → Amp} {θ : ℕ → ℕ → ℝ}
    (hRun : ∀ᶠ n in atTop, PulsePowerRun w S B₀ A T a (L n) (b n) (G (L n)) q d 11
      (Y n) (v n) (X n) (θ n))
    {M : ℕ → ℝ} {F : ℝ} (h₁ : 1 ≤ F) {K : ℝ → ℝ} (hK : subpower atTop id K 0)
    (hTrack : ∀ᶠ n in atTop, PowerRunTrack w S B₀ M (8/(d:ℝ)) (q+d*11+1) F (L n) (b n)
      (K (L n)) (X n) (θ n)) :
    ∃ V : Fin 2 → ℝ → Unitary x.H x.H,
      Z = (V 0 1).trans (V 1 1) ∧
      ∀ j < 11, j ≠ 5 →
        PowerComparison x L b (fun n => pulseMovingLetter S (innerPulseLetter x A S B V T a (L n) (b n) j)
          (powerLabel (L n) (X n) j) (powerLabel (L n) (X n) (j+1)))
          (fun n => innerPulseLetter x A S B V T a (L n) 0 j) := by
  obtain ⟨U, V₀, V, hRows, hWindow, hColour, hProduct⟩ := hZ
  refine ⟨V, hProduct, ?_⟩
  intro j hj hj5
  rcases innerPulse_cases hj with hImp | hWait | ⟨i, t, hSlot⟩
  · exact powerComparison_impulse A S B hF V T ha hL d (by omega) hb hRun hImp
  · exact (hj5 hWait).elim
  obtain ⟨hδ,hδ'⟩ := powerCentre_exponent hd'
  obtain ⟨k,hk,C,hC,hNorm⟩ := powerMovingColour_prices P R₀ hρ hρ₀ hρ₁ w hw hd
    A S B hF U V₀ V hRows hWindow hColour hB M hδ hδ'
  have hAbs : subpower atTop id (fun l => |K l|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hK ε hε
  have hGrowth := radialSubpower_mul (radialSubpower_const C)
    (freePrice_add (radialSubpower_const 1) hAbs)
  refine powerComparison_of_letter S hL
    (U := fun n => innerPulseLetter x A S B V T a (L n) (b n))
    (V := fun n => innerPulseLetter x A S B V T a (L n) 0)
    (f := fun n => powerLabel (L n) (X n)) (θ := θ) j ?_ (k := k) (by omega) hGrowth ?_
  swap
  · filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hNorm,hRun,hTrack]
      with n hn hNorm hRun hTrack
    intro R D hR hRange hD u hu
    obtain ⟨Z,hIn,hOut,h₀,hθ,hPos,_,hTest⟩ := hTrack.colours hj hSlot
    have hValid := (hRun.powerFrames hn ha).1
    exact hNorm T a (b n) (powerLabel (L n) (X n)) (θ n) hj hSlot Z
      (hValid j hj.le) (hValid (j+1) hj) hIn hOut h₀ hθ hPos
      (G := K (L n)) (hTest.mono fun _ he s hs => ⟨(he s hs).1,(he s hs).2.2⟩)
      hR (by linarith) hD hu
  intro m hm ξ hξ
  obtain ⟨J,hJ,hInstalled⟩ :=
    idealColourFinite_moving_installed_power_graph x S P R₀ hρ hρ₀ hρ₁ w hw hd
      U V₀ V hRows hWindow hColour hB M (q+d*11+1) m hm h₁ hδ hδ'
  have hInv (i : Fin 2) : (V i 1).symm = V i (-1) :=
    splitting_timeOne_inverse P R₀ hρ hρ₀ hρ₁ w hd S i (U i) (V₀ i) (V i)
      (hRows i) (hWindow i) (hColour i)
  have hCost := ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop (2*J)
  refine ⟨2000*m, by omega, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually hInstalled, hTrack, hRun, hb, hCost]
    with n hn hInstalled hTrack hRun hb hCost
  intro R hR hRange v B₁ hNorm hv
  have hLp := zero_lt_one.trans_le hn
  obtain ⟨Y,hIn,hOut,_,_,hPos,hSupp,hY⟩ := hTrack.colours hj hSlot
  have hValid := (hRun.powerFrames hn ha).1
  have hTest : ∀ᶠ l : ℕ in atTop, ∀ s ∈ uIcc 0 t,
      let J := wickVertexDyadic_colourBlockPrefix w.d i l
      let Z := pulseContactBlock S B₀ J
      PulseSymbolTest S c Z (L n) (Y.centre s) (Y.velocity s) (Y.scalar s) ∧
        (∀ᵐ k ∂volume, k ∉ pulseRegion (L n) (q+d*11+1) →
          (idealColourVelocity S c Z (Y.amplitude s) - Y.velocity s) k = 0) :=
    hY.mono fun _ hZ s hs => ⟨(hZ s hs).1, (hZ s hs).2.1⟩
  have hRange' : R ≤ (L n)^(901/1000 : ℝ) :=
    hRange.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hNorm' : ‖S.scaling (L n) v‖ ≤ 2*B₁ := by
    rw [LinearIsometryEquiv.norm_map]
    linarith [(norm_nonneg v).trans hNorm]
  have hAll (p : ℕ) (hp : p ≤ 2000*m) :
      (S.fock (L n*c.hbar)).energy.graphBound p (S.scaling (L n) v) (2*B₁*R^p) := by
    have hLow := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive hR hNorm hv
      (p := (p : ℝ)) (Nat.cast_nonneg p) (by exact_mod_cast hp)
    rw [hF, Real.rpow_natCast] at hLow
    obtain ⟨z, hz, hzN⟩ := hLow
    refine ⟨S.scaling (L n) z, ?_, by simpa only [LinearIsometryEquiv.norm_map] using hzN⟩
    apply (rareReturn_ordered_scaledGraph S c hLp p _ _).mpr
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hz
  have hLab := hInstalled i (innerPulseColour_time hj hSlot).le
    (powerCentre_strength hn hb) Y hPos hSupp hTest hR hRange' hNorm' hAll
  have hComov := rareReturn_ordered_scaledPrice S c hLp hLab
  change (S.fock c.hbar).energy.graphBound m
    ((S.scaling (L n)).symm (pulseMovingLetter S (V i t) (Y.centre 0) (Y.centre t)
      (S.scaling (L n) v))) _ at hComov
  rw [hIn, hOut, pulseMovingLetter_undilate S hF hLp (V i t) (hValid j hj.le)
    (hValid (j+1) (by omega)) v, ← innerPulseColour_letter A S B V hInv T a (L n) (b n) hj hSlot]
    at hComov
  rw [hF]
  obtain ⟨z, hz, hzN⟩ := hComov
  refine ⟨z, hz, hzN.trans ?_⟩
  calc
    J * (2*B₁) * R^m = (2*J) * (B₁*R^m) := by ring
    _ ≤ (L n)^ξ * (B₁*R^m) := mul_le_mul_of_nonneg_right hCost
      (mul_nonneg ((norm_nonneg v).trans hNorm) (pow_nonneg (zero_le_one.trans hR) _))
    _ = (L n)^ξ * B₁ * R^m := by ring

end QG.Scalar.Dynamics.Radiation
