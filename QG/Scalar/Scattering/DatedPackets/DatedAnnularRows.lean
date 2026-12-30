import QG.Scalar.Scattering.DatedPackets.DatedRowExtension
import QG.Scalar.Scattering.DatedPackets.DatedRowsContinuous
import QG.Scalar.Scattering.DatedPackets.DatedFlightTrial

/-! Physical first coefficients on every ordered annular label, pulled
back to the fixed shell and divided by the incident scale. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {n m : ℕ} {Γ : Fin 2 → Spectrum x.H}
    {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L M ρ τ : ℝ}

variable {a : ℝ}

/-- The leg annulus is measured in Cartesian momenta. -/
theorem datedBand_smooth {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (h : SmoothPackets c F P) (hr : 0 < r)
    (hp : ∀ p ∈ P, ∀ i, ‖p i‖ ∈ Set.Icc (c.hbar*r) (c.hbar*R))
    {u : Sector n} (hu : u ∈ F) : DatedBand r R (cartesian c u) := by
  obtain ⟨_,_,hTrial⟩ := datedFlight_trial hP h hr hp
  have he : rescalePacket 1 u = u := by funext k i; simp [rescalePacket]
  refine ⟨(h.1 u hu).2.1.1,Eventually.of_forall ?_⟩
  simpa only [he, one_mul] using (hTrial 1 one_pos u hu).2.2

def datedDivided (x : Realized c) (a : ℝ) (v : x.H.E) : x.H.E :=
  ((a⁻¹ : ℝ) : ℂ) • (x.F.scaling a⁻¹).symm v

theorem datedDivided_scale (x : Realized c) (ha : 0 < a) (v : x.H.E) :
    (a : ℂ) • x.F.scaling a⁻¹ (datedDivided x a v) = v := by
  rw [datedDivided, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_smul]

theorem datedDivided_count (hF : x.F = S.fock c.hbar) (ha : 0 < a) (m : ℕ) (v : x.H.E) :
    x.F.number.P {(m:ℝ)} (datedDivided x a (orderedCount S m v)) =
      datedDivided x a (orderedCount S m v) := by
  unfold datedDivided
  rw [hF, map_smul]
  change _ • orderedCount S m ((S.scaling a⁻¹).symm (orderedCount S m v)) =
    _ • (S.scaling a⁻¹).symm (orderedCount S m v)
  rw [← datedCount_inverse S (inv_pos.mpr ha), orderedCount_count, ite_eq_left rfl]

private theorem divided_first (hB : DatedGapSum x S Γ b E B) (hF : x.F = S.fock c.hbar)
    {j : Fin n → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (hn : 1 ≤ n) (hb : n ≤ 2+b) (ha : 0 < a) (t : ℝ) (m : ℕ)
    {u : Sector n} (hu : Ordered (cartesian c u)) (he : boundedEnergy x E (p.trial a u)) :
    C.scaledFirst B P a⁻¹ t m u = datedDivided x a
      (orderedCount S m (C.coefficient Γ P t (rescalePacket a u) 1)) := by
  have h := hB.scaledFirst C P hF hn hb (inv_pos.mpr ha) t m hu (by rw [inv_inv]; exact he)
  rw [inv_inv] at h
  rw [h, datedDivided, hF]
  rfl

theorem DatedActive.scalar_packet (h : DatedActive p S T B cut D E r R a⁻¹)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {j : Fin 2 → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (t : ℝ) {u : Sector 2} (hu : Ordered (cartesian c u)) (hsc : ScalarPair u)
    (hp : DatedBand r R (cartesian c u)) (he : boundedEnergy x E (p.trial a u)) :
    x.F.wave 3 (datedDivided x a (orderedCount S 3
      (C.coefficient Γ P t (rescalePacket a u) 1))) =ᵐ[volume]
      datedScalarRow c cut D a⁻¹ (a*t) j (cartesian c u) := by
  have ha := inv_pos.mp h.pos
  rw [← divided_first hB hF C P (by decide) (by omega) ha t 3 hu he]
  refine C.scaledFirst_extend B P hF h.pos t false _ (datedScalarRow_continuous c cut D a⁻¹ (a*t) j)
    ?_ hu hp.band ?_
  · intro g hg hband hs
    simpa only [inv_inv] using h.scalarRow hB hb hF C P t g hg (by simpa using hs) hband
  · refine Eventually.of_forall fun k s hs => ?_
    have hAll : allScalar s := by
      by_contra hz
      exact hs (by simp only [cartesian, hsc _ _ hz, zero_div])
    exact fun i => hAll i

theorem DatedActive.tensor_packet (h : DatedActive p S T B cut D E r R a⁻¹)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {j : Fin 3 → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (t : ℝ) {v : Sector 3} (hv : Ordered (cartesian c v)) (ht : TensorTriple v)
    (hr : 0 < r) (hR : 0 < R) (hp : DatedBand r R (cartesian c v))
    (he : boundedEnergy x E (p.trial a v)) :
    x.F.wave 2 (datedDivided x a (orderedCount S 2
      (C.coefficient Γ P t (rescalePacket a v) 1))) =ᵐ[volume]
      datedTensorRow c cut D a⁻¹ (a*t) j (cartesian c v) := by
  have ha := inv_pos.mp h.pos
  rw [← divided_first hB hF C P (by decide) (by omega) ha t 2 hv he]
  refine C.scaledFirst_extend B P hF h.pos t true _
    (datedTensorRow_continuous c cut D a⁻¹ (a*t) j hr hR) ?_ hv hp.band ?_
  · intro g hg hband hs
    simpa only [inv_inv] using h.tensorRow hB hb hF C P t g hg (by simpa using hs) hband
  · refine Eventually.of_forall fun k s hs i => ?_
    simp only [ite_true]
    intro hi
    exact hs (by simp only [cartesian, ht _ _ ⟨i,hi⟩, zero_div])

end QG.Scalar.Scattering
