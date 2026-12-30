import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorData
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

/-! The canonical stationary descent and its exact laws persist on the
reached levels of the installed augmented walk. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)

/-- The installed exterior contact changes none of the reached
stationary transition weights. -/
theorem transition_on_used {m : ℕ} (hm : m ∈ stationaryUsed d) (ν : IdleLaw.Word) :
    transition (stationaryGatesWithExterior (F := F) G A E) m ν = transition (stationaryGates G A F) m ν := by
  have he : ¬ exteriorFallback d m := fun he => exteriorFallback_not_used he hm
  unfold IdleLaw.transition
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E he j]

variable {w : Field x} {f : Factors x} {J : ℝ} (B : QG.Canonical.BH.System w f J F)

/-- The exact entrance reaches only the original stationary levels in
the comparison gate and in the installed exterior gate. -/
theorem original_reached (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hentry : mass s (QG.Canonical.BH.IdleLaw.entry d B) ∈ Icc (d.x₀ * s.2.1) (2 * s.2.1))
    {m : ℕ} (hm : PartnerCode.Reached (stationaryGatesWithExterior (F := F) G A E)
      (QG.Canonical.BH.IdleLaw.entry d B) m) :
    PartnerCode.Reached (stationaryGates G A F) (QG.Canonical.BH.IdleLaw.entry d B) m := by
  induction hm with
  | refl => exact Relation.ReflTransGen.refl
  | @tail l m hpath hstep ih =>
    obtain ⟨ν,hν,hn⟩ := hstep
    have hl := (stationaryReached_used G.spacing_pos G.total_pos.le hsep (Or.inr (Or.inl hentry)) ih).2
    rw [transition_on_used G A E hl ν] at hν
    exact ih.tail ⟨ν,hν,hn⟩

variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x B.H F d D} (PD : StationaryPartnerDesign P)
variable (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)
variable (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
  ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- Every reached ordinary output is disjoint from the scalar partner
code in the same installed walk as the two physical exits. -/
theorem entry_partnerCode (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hentry : mass s (QG.Canonical.BH.IdleLaw.entry d B) ∈ Icc (d.x₀ * s.2.1) (2 * s.2.1))
    (hentryHigh : threshold s < mass s (QG.Canonical.BH.IdleLaw.entry d B))
    (hpacket : ∀ slot j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (P.packet slot j) k σ ≠ 0 →
      (∀ l, σ l = sc) ∧ PartnerCode.Profile d (P.layout.lineList j.2) (fun l => frequency c (k l))) :
    PartnerCode.Valid (data G A PD E hmargin decay) (QG.Canonical.BH.IdleLaw.entry d B) := by
  have hused (m : ℕ) (hm : PartnerCode.Reached (stationaryGatesWithExterior (F := F) G A E)
      (QG.Canonical.BH.IdleLaw.entry d B) m) : m ∈ stationaryUsed d :=
    (stationaryReached_used G.spacing_pos G.total_pos.le hsep (Or.inr (Or.inl hentry))
      (original_reached G A E B hsep hentry hm)).2
  refine ⟨hentryHigh, hused, ?_, stationaryPartnerBands_above_cutoff P PD.partnerLower, hpacket⟩
  intro m hm ν hν i hi
  have hu := hused m hm
  change 0 < transition (stationaryGatesWithExterior (F := F) G A E) m ν at hν
  rw [transition_on_used G A E hu ν] at hν
  exact stationaryUsed_ordinary_ports P G.total_pos PD.lengthPositive PD.ordinaryPorts PD.partnerLower hu hν hi

end QG.Scalar.Microscopic.StationaryExterior
