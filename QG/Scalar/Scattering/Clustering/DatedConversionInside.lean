import QG.Scalar.Scattering.DatedPackets.DatedAnnularRows
import QG.Scalar.Scattering.DatedPackets.DatedScalarBranches
import QG.Scalar.Scattering.DatedPackets.DatedTensorBranches
import QG.Scalar.Scattering.Clustering.FastBranchConversion
import QG.Scalar.Scattering.DatedPackets.DatedSpectatorScale
import QG.Scalar.Scattering.DatedPackets.DatedCoefficientBudget

/-! Conversion after restricting the emitted tensor to the spectator annulus.
The limits use the physical sharp coefficients. The row identities are
only needed on a tail of the sequence. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H}
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    {δ ρ : ℝ} {a : ℕ → ℝ} {t : ℕ → Dates}
    {i : Fin 2 → MarkKind} {j : Fin 3 → MarkKind}

open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject

theorem datedDivided_spin (x : Realized c) {b L τ : ℝ} (hb : 0 < b)
    {cut : ShearCut} {D : RareGapCut} {g : Sector 2} {v : x.H.E}
    (hw : x.F.wave 3 (datedDivided x b v) =ᵐ[volume] datedScalarRow c cut D L τ i g) :
    datedSpectatorCut x (b*δ) (b*ρ) v =
      (b : ℂ) • x.F.scaling b⁻¹ (datedSpectatorCut x δ ρ (datedDivided x b v)) ∧
      (∀ᵐ k ∂volume, ∀ s, x.F.wave 3 v k s ≠ 0 → spinTensorCount s = 1) := by
  have hs : ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 (datedDivided x b v) k s ≠ 0 →
      spinTensorCount s = 1 := by
    filter_upwards [hw] with k hk
    rw [hk]
    exact datedScalarRow_spin c cut D L τ i g k
  simpa only [datedDivided_scale x hb] using
    datedSpectatorCut_physical x hb δ ρ (datedDivided x b v) hs

theorem RadialRegistration.Calibrated.conversion_inside (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hard : Hard P Q) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hP : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (hQ : ∀ k ∈ Q, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ht : fastDates a t) (ha' : ∀ l, 0 < a l) (out : Bool)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ l, u l ∈ F) (hv : ∀ l, v l ∈ G)
    {cut : ShearCut} {D : RareGapCut} (U V : ℕ → x.H.E)
    (hrow : ∀ᶠ l in atTop,
      x.F.wave 3 (datedDivided x (a l) (orderedCount S 3 (U l))) =ᵐ[volume]
        datedScalarRow c cut D (a l)⁻¹ (a l * (if out then (t l).outgoing else (t l).incoming))
          i (cartesian c (u l)) ∧
      x.F.wave 2 (datedDivided x (a l) (orderedCount S 2 (V l))) =ᵐ[volume]
        datedTensorRow c cut D (a l)⁻¹ (a l * (if out then (t l).incoming else (t l).outgoing))
          j (cartesian c (v l))) :
    let r := fun l => if out then (t l).outgoing else (t l).incoming
    let s := fun l => if out then (t l).incoming else (t l).outgoing
    let C := fun l => orderedCount S 3 (U l)
    let D' := fun l => orderedCount S 2 (V l)
    Tendsto (fun l => ⟪datedEnergyColumn M none (s l) (rescalePacket (a l) (v l)),
      datedLower R.low (r l) (datedSpectatorCut x (a l*δ) (a l*ρ) (C l))⟫_ℂ /
      (a l : ℂ)^3) atTop (𝓝 0) ∧
    Tendsto (fun l => ⟪datedLower R.low (s l) (D' l),
      datedEnergyColumn M none (r l) (rescalePacket (a l) (u l))⟫_ℂ /
      (a l : ℂ)^3) atTop (𝓝 0) := by
  intro r s C D'
  obtain ⟨N,hN⟩ := eventually_atTop.1 hrow
  let q (l : ℕ) := l + N
  have hq (l : ℕ) := hN (q l) (Nat.le_add_left N l)
  have ht' : fastDates (a ∘ q) (t ∘ q) :=
    ⟨ht.1.comp (tendsto_add_atTop_nat N),ht.2.comp (tendsto_add_atTop_nat N)⟩
  let X := fun l => datedDivided x (a l) (C l)
  let Y := fun l => datedDivided x (a l) (D' l)
  have hX : FastScalarOpening x cut D δ ρ (a ∘ q) (r ∘ q) (u ∘ q)
      (fun l => datedSpectatorCut x δ ρ (X (q l))) :=
    FastScalarOpening.of_row δ ρ (j := i) fun l => (hq l).1
  have hY : FastTensorJoin x cut D (a ∘ q) (s ∘ q) (v ∘ q) (Y ∘ q) :=
    FastTensorJoin.of_row (j := j) fun l => (hq l).2
  have hn (l : ℕ) :
      x.F.number.P {3} (datedSpectatorCut x δ ρ (X (q l))) = datedSpectatorCut x δ ρ (X (q l)) ∧
      x.F.number.P {2} (Y (q l)) = Y (q l) := by
    refine ⟨datedSpectatorCut_sharp x δ ρ _,?_⟩
    simpa only [Nat.cast_ofNat] using datedDivided_count hF (ha' (q l)) 2 (V (q l))
  obtain ⟨h₁,h₂⟩ := h.conversion_branches ha R hp gain S hF M hard hF' hG hsc hten ht' out
    (u ∘ q) (v ∘ q) (fun l => hu (q l)) (fun l => hv (q l)) hδ hρ hP hQ hn hX hY
  constructor
  · refine (tendsto_add_atTop_iff_nat N).mp (h₁.congr fun l => ?_)
    rw [(datedDivided_spin (δ := δ) (ρ := ρ) x (ha' (q l)) (hq l).1).1]
    rfl
  · refine (tendsto_add_atTop_iff_nat N).mp (h₂.congr fun l => ?_)
    dsimp only [Function.comp_apply, Y]
    rw [datedDivided_scale x (ha' (q l))]

end QG.Scalar.Scattering
