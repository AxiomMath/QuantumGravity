import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickBands
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickTransfer
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticTransferLocal
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocity

/-! The physical zero-spectator blocks determine all the translated
shells, independently of the auxiliary windows used to remove the cut. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

variable {H : Hilbert} {c : Constants} {N : ℕ}

/-- Original unsymmetrized-in-frame shell contacts, in both count
orientations. The two-particle waves and the projected block use the
same polarisation screens. -/
def PulseContacts (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H) : Prop :=
  ∀ n x y, ⟪x, B n y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
    (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))

theorem pulseContacts_exists (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) :
    ∃ B, PulseContacts P R ρ w S B := by
  obtain ⟨V,hV⟩ := idealColourCut_reference_rows P R hρ hρ₀ hρ₁ w S 0 le_rfl
  choose B hB _ using fun n =>
    idealColourCut_reference_plane P R hρ hρ₀ hρ₁ w S 0 n 0 (V n) (hV n)
  exact ⟨B,hB⟩

def pulseShellWidth (w : SplittingWindows N c) : ℝ := 1+2*w.C₁+6*c.hbar

theorem pulseShellWidth_one (w : SplittingWindows N c) : 1 ≤ pulseShellWidth w := by
  unfold pulseShellWidth
  linarith [w.energy,c.quantum]

/-- C is the cost per dimensionless energy unit. The extra unit in d
keeps the projections at the two edges strictly separated. -/
structure PulseQuadraticBand (S : Sectors H) (c : Constants)
    (Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) (r d C : ℝ) : Prop where
  radius : 0 < r
  width : 1 ≤ d
  nonneg : 0 ≤ C
  graph : IdealColourGraphBound S c Q
  symmetric : ∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ
  transfer : ∀ t : ℝ, ∀ v : (idealColourEnergyPower S c).domain,
    (S.fock c.hbar).energy.P (Iic t) v = (v : H.E) →
    (S.fock c.hbar).energy.P (Iic (t+(d-1)/r)) (Q v) = Q v
  cap : ∀ t : ℝ, 1 ≤ t → ∀ v : (idealColourEnergyPower S c).domain,
    (S.fock c.hbar).energy.P (Iic (t/r)) v = (v : H.E) → ‖Q v‖ ≤ C*t*‖(v : H.E)‖

theorem PulseQuadraticBand.first {S : Sectors H}
    {Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {r d C L : ℝ}
    (h : PulseQuadraticBand S c Q r d C) (hL : 0 < L)
    (v : (idealColourEnergyPower S c).domain) {z : H.E}
    (hv : Graph ((S.fock (L*c.hbar)).energy.power 1) (v:H.E) z) :
    ‖Q v‖ ≤ 3*(C*(d+r/L))*‖z‖ :=
  pulse_banded_graph Q h.graph h.radius h.width
    (div_lt_div_of_pos_right (sub_lt_self _ zero_lt_one) h.radius)
    h.nonneg hL h.symmetric h.transfer h.cap v hv

def pulseShellCost (w : SplittingWindows N c) (n : ℕ) (X : Amp) : ℝ :=
  wickVertexDyadicStageLength (w.J n)^122 * (idealColourCutRadius w n)⁻¹ *
    normAmp (idealColourLocalCenter w n X)

theorem pulseShellCost_nonnegative (w : SplittingWindows N c) (n : ℕ) (X : Amp) :
    0 ≤ pulseShellCost w n X := by
  unfold pulseShellCost normAmp
  positivity [zero_lt_one.trans_le (idealColourCut_radius_one w n)]

set_option maxHeartbeats 1200000 in
/-- Every representative of the reference windows gives the identical
physical blocks. Their graph limits have a simultaneous linear price
after one centre insertion and the exact enlarged energy transfer. -/
theorem pulse_contact_bands
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) {B : ℕ → Op H} (hB : PulseContacts P R ρ w S B)
    (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) :
    ∃ (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) (K : ℝ),
      0 ≤ K ∧ (∀ n (v : (idealColourEnergyPower S c).domain),
        Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T n v))) ∧
      ∀ n, IdealColourGraphBound S c (T n) ∧
        IsSelfAdjoint (wickVertexDyadic_physicalSymmetry S (B n)) ∧
        IdealColourCoherentSymbol S (T n) (wickVertexDyadic_physicalSymmetry S (B n)) ∧
        ∀ {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
          PulseQuadraticBand S c (idealColourQuadratic S c (T n) hX hW)
            (idealColourCutRadius w n) (pulseShellWidth w) (K * pulseShellCost w n X) := by
  obtain ⟨T,B',A,hA,hG,hT,hCap,hMatch⟩ := idealColourShell_actions P R hρ hρ₀ hρ₁ w S V hV
  have he : B' = B := by
    ext n v
    apply ext_inner_left ℂ
    intro u
    exact ((hMatch n).1 u v).trans (hB n u v).symm
  subst B'
  obtain ⟨K,hK,hLocal⟩ := pulse_quadratic_window S c
  refine ⟨T, K*A, by positivity, hT, fun n => ⟨hG n,(hMatch n).2.1,(hMatch n).2.2,?_⟩⟩
  intro X hX hW
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  obtain ⟨hs,ht⟩ := pulse_contact_transfer P R hρ hρ₀ hρ₁ w S V hV n _ (hT n)
  have hSymbol : IdealColourCoherentSymbol S (T n) (wickVertexDyadic_physicalSymmetry S (B n)) :=
    (hMatch n).2.2
  have hZ := idealColourLocalCenter_amplitude w n hX
  have hEq := idealColourQuadratic_eq_of_symbol S c (T n) hZ.1 hZ.2 (hG n) hSymbol hX hW
    (fun ha z _ => (idealColourLocal_symbols P R ρ hρ₀ hρ₁ w S n (B n) (hB n)
      hX ha (amplitude_valid c.quantum z)).2.2)
  have hSupp (k : Space3) (hk : idealColourLocalCenter w n X k ≠ 0) : ‖k‖ ≤ 6/r := by
    have h : k ∈ idealColourLocalRegion w n := by
      by_contra hn
      exact hk (indicator_of_notMem hn _)
    exact h.2
  have hWindow : PulseContactCap S c (T n) r (A*ℓ^122*r⁻¹) := fun h => hCap n _ h
  rw [← hEq]
  refine ⟨hr,pulseShellWidth_one w,mul_nonneg (by positivity) (pulseShellCost_nonnegative w n X),
    idealColourQuadratic_graphBound S c _ hZ.1 hZ.2 (hG n),
    idealColourQuadratic_symmetric hZ.1 hZ.2 hs,?_,?_⟩
  · intro t v hv
    rw [show t+(pulseShellWidth w-1)/idealColourCutRadius w n =
        t+2*w.C₁/r + c.hbar*(6/r) by unfold pulseShellWidth; dsimp only [r]; ring]
    exact idealColourQuadratic_localCenter_energy_transfer S w n (hG n) hSymbol hs ht hX v hv
  · intro t h₁ v hv
    refine (hLocal hr (by positivity : 0 ≤ A*ℓ^122*r⁻¹) hWindow (hG n)
      hSymbol hZ.1 hZ.2 hSupp h₁ v hv).trans_eq ?_
    unfold pulseShellCost
    dsimp only [r,ℓ]
    ring

end QG.Scalar.Dynamics.Radiation
