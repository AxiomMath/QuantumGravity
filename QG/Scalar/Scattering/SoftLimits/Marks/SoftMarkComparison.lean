import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkClosed
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDiagonal
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFirst
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPlacement
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkTrial

/-! The mixed comparison on actual finite prefixes. After the two first
pairings and the singleton residues have been removed, the three shifted
two-cubic readings have the same columns at the two dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting RadialRegistration
open DatedFlightColumns

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H}
    {P Q : Set (Shell 2)} {r R δ ρ : ℝ} {a : ℕ → ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {T : Op x.H} {j₀ : ℕ}
    {clock : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

/-- The words and cuts used to read the three placements of the raising.
The Cartesian spectator variables stay fixed through its active pair. -/
structure SoftMarkFlights (p : Packets x) (S : Sectors x.H) (G : RareGapCut)
    (a t s : ℕ → ℝ) (U : ℕ → Sector 2) (V : ℕ → Sector 3) (X Y : ℕ → ℕ → x.H.E) : Prop where
  left : ∀ k m, FastTreeWalk c G
    (fun l (_ : Unit) => labTimedSector (t l) (cartesian c (U l))) k
    (fun l _ => S.wave m (x.F.free (t l) (X l k)))
  right : ∀ k m, FastTreeWalk c G
    (fun l (_ : Unit) => labTimedSector (s l) (cartesian c (V l))) k
    (fun l _ => S.wave m (x.F.free (s l) (Y l k)))
  cuts : ∀ᶠ l in atTop, let E := datedBudget (a l)^5
    boundedEnergy x E (p.inject 2 (U l)) ∧
    DatedDegree S 2 1 (X l 1) ∧ boundedEnergy x E (X l 1) ∧
    finiteCount x 4 (Y l 1) ∧ boundedEnergy x E (Y l 1) ∧
    finiteCount x 5 (Y l 2) ∧ boundedEnergy x E (Y l 2)

set_option maxHeartbeats 1400000 in
theorem RadialRegistration.Calibrated.correction_mixed (h : Calibrated p A f W start)
    (ha : Assigned x f) (L : RadialProduct.Data p A f) (hp : LowerClockPrescription L.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hard : Hard P Q) (hr : 0 < r) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hP : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ha₀ : Tendsto a atTop (𝓝[>] 0)) (ha' : ∀ l, 0 < a l) (t s : ℕ → ℝ)
    (u : ℕ → Sector 2) (hu : ∀ l, supported P (u l)) {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ l, normSector (cartesian c (u l)) ≤ B)
    (V : ℕ → Sector 3) (hK : ∀ l, IsCompact (softMarkBand Q r R (a l)))
    (hband : ∀ l, ∀ q : Shell 3, c.hbar • q ∈ softMarkBand Q r R (a l) →
      (∀ b, ‖q b‖ ∈ Icc ((a l)^7) (a l*ρ)) ∧ ‖q 2‖ ≤ (a l)^5)
    (hv : ∀ l, supported (softMarkBand Q r R (a l)) (V l))
    (hc : ∀ l, supported {k | c.hbar • k ∈ softMarkBand Q r R (a l)} (cartesian c (V l)))
    (hn' : ∀ l, normSector (cartesian c (V l)) ≤ 2)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hU : ∀ l, windows.DatedWindow C (ramp c) (profile c) S (clock l))
    (hl : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    (hΓ : DatedRotation x S Z Γ)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (D' : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j) (i : EndKind 2) (j : EndKind 3)
    {price : ℕ → ℝ} (Y : ∀ l, DatedResidueFamily z 2 (a l*ρ)⁻¹ (price l))
    (Y' : ∀ l, DatedResidueFamily z 3 (a l*ρ)⁻¹ (price l)) :
    let U l := rescalePacket (a l) (u l)
    let X l := endCoefficient D Γ L M (Y l) i (t l) (U l)
    let X' l := endCoefficient D' Γ L M (Y' l) j (s l) (V l)
    let J := delayFreeConjugate x (hardShiftGatedRaising L.low.shifts.small.1 hp.half)
    ∃ H H' : ℕ → ℕ → x.H.E, SoftMarkFlights p S (datedGapCut c W j₀ windows.d) a t s U V H H' ∧
      let Z l d := softMarkShifted p (J d) (U l) (V l) (H l) (H' l)
      Tendsto (fun l => (DatedExpansion.correction 3 (X l) (X' l) -
        (Z l (t l) - Z l (s l))) / (a l : ℂ)^3) atTop (𝓝 0) := by
  intro U X X' J
  let b l := bareCoefficient D Γ (Y l) i (t l) (U l)
  let b' l := bareCoefficient D' Γ (Y' l) j (s l) (V l)
  have hU' (l) := softMark_annulus hard.1 hδ hP (ha' l) (hu l)
  have hV (l) : ∃ ε > (0:ℝ), ∀ᵐ q ∂volume, cartesian c (V l) q ≠ 0 →
      ∀ i, ‖q i‖ ∈ Icc ε (a l*ρ) :=
    ⟨_,pow_pos (ha' l) 7,(hc l).2.mono fun q hq hn => (hband l q (not_imp_comm.mp hq hn)).1⟩
  obtain ⟨hmiss,H,H',hX,hY,he⟩ := mixed_placement D D' i j hT white hF hs hd hΓ hU hl hρ
    ha₀ Y Y' L.low.shifts.small.1 hp.half hard hr t s U V
    (fun l => supported_rescale (hu l) (ha' l)) hv (fun l => (hU' l).1) (fun l => (hc l).1)
    (fun l => ⟨_,mul_pos (ha' l) hδ,(hU' l).2⟩) hV
  obtain ⟨K,hK₀,h₁⟩ := bare_ball D i hT white hF hΓ hU hl hard.1 hδ hρ hP
    (by decide : 2 ≤ 3) hB
  have hb : ∀ᶠ l in atTop, ∀ k ≤ 3, DatedHardLayer x S 2 k (a l) K (b l k) :=
    (ha₀.eventually h₁).mono fun l h => h (Y l) (t l) _ (hu l) (hn l)
  obtain ⟨K',hK₀',hb'⟩ := bare_mixed D' j hT white hF hs hd hΓ hU hl hρ ha₀ Y' s V
    hK hband hv hc hn'
  have hzero (l) : b l 0 = p.inject 2 (U l) := bare_zero D Γ (Y l) i (t l) hF (hU' l).1
  have hzero' (l) : b' l 0 = p.inject 3 (V l) := bare_zero D' Γ (Y' l) j (s l) hF (hc l).1
  refine ⟨H,H',⟨hX,hY,?_⟩,?_⟩
  · have h₂ := cubicEnd_mixed_cut D' j hF hard hr ha₀ Y' s V hv (fun l => (hc l).1)
      (hb'.mono fun _ h => h 2 (by decide))
    filter_upwards [hb,hb',he,h₂] with l h₃ h₄ h₅ h₆
    rw [h₅.1,h₅.2.1,h₅.2.2.1,← hzero l]
    exact ⟨(h₃ 0 (by decide)).energy,(h₃ 1 (by decide)).degree,(h₃ 1 (by decide)).energy,
      (field_count_iff S hF).mp (h₄ 1 (by decide)).degree.low,
      (h₄ 1 (by decide)).energy,h₆.2,h₆.1⟩
  · intro Z'
    have hlow := h.lower_mixed L hp gain hF ha₀ t s hK₀ hK₀' b b' hb hb'
    have hfirst := h.lower_mixed_first L hp gain hF ha₀ t s hK₀ hK₀' b b' hb hb'
      (softMark_diagonal L.low hp h.core hF ha₀) hmiss
    have hsum := hlow.add hfirst
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    have hsmall := datedBudget_energy ha₀
    filter_upwards [hb,hb',he,hsmall.eventually_le_const zero_lt_one,
      hsmall.eventually (gt_mem_nhds L.low.shifts.small.1)] with l h₃ h₄ h₅ hle hlt
    have he₀ : boundedEnergy x (datedBudget (a l)^5) (p.inject 2 (U l)) :=
      hzero l ▸ (h₃ 0 (by decide)).energy
    have he₀' : boundedEnergy x (datedBudget (a l)^5) (p.inject 3 (V l)) :=
      hzero' l ▸ (h₄ 0 (by decide)).energy
    dsimp only [X,X',Z']
    rw [end_lower D Γ (Y l) i (t l) _ M L h ha hle hlt he₀,
      end_lower D' Γ (Y' l) j (s l) _ M L h ha hle hlt he₀',
      ← h₅.2.2.2 (t l),← h₅.2.2.2 (s l),← add_div]
    congr 1
    dsimp only [b,b']
    abel

end QG.Scalar.Scattering
