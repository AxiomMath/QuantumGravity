import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorOverride
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerColumns

/-! Install the two exterior outputs in the same charged partner frame
as all other stationary levels. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private exterior_sizes exteriorFinite exteriorAddress exteriorAddress_nonempty
  actualExterior_read actualExterior_mono_active ExteriorFinite.M ExteriorFinite.unitary
  ExteriorFinite.symmetric ExteriorFinite.extraActive
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorOverride
open private fallback_valid from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D}

/-- The names and occupied address coordinates agree when only the
certification of the raw vacuum coefficients changes. -/
def PartnerLevelGate.transfer {g g' : Gates F d} {m : ℕ} (L : PartnerLevelGate P g m)
    (h : ∀ (j : Fin (dimension d m)) (b : Address), g'.C b (m,j.val,0) = g.C b (m,j.val,0)) :
    PartnerLevelGate P g' m where
  Out := L.Out
  finite := L.finite
  output := L.output
  nonempty := L.nonempty
  active i := by
    obtain ⟨j,hj⟩ := L.active i
    exact ⟨j, h j _ ▸ hj⟩
  gate := L.gate
  unitary := L.unitary
  symmetric := L.symmetric

variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
variable (E : ExteriorFallbackMargins d)
variable (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)

private def exteriorPartnerLevel {m : ℕ} (h : exteriorFallback d m) :
    PartnerLevelGate P (stationaryGatesWithExterior (F := F) G A E) m := by
  have hs := exterior_sizes G E h
  have hm : threshold s < IdleLaw.mass s m := by
    have hp : 0 < threshold s := by unfold threshold r; positivity
    linarith only [h.2.2.2,hp]
  let e := exteriorAddress m hs.1
  let M := exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2
  have hv (i : Unit ⊕ Unit) : acceptable d m (e i) := by
    cases i with
    | inl i => exact fallback_valid d h.1
    | inr i => exact partnerFallbackWord_acceptable hs.1
  have he (i : Unit ⊕ Unit) : PartnerWalk.disjointLines P (e i).2.2 := by
    cases i with
    | inl i => exact stationaryPartnerFallback_disjoint P G.total_pos B.lengthPositive B.partnerUpper hm
    | inr i => exact partnerFallbackWord_disjoint P G.total_pos B.lengthPositive hmargin hm
  have ha (i : Unit ⊕ Unit) : ∃ j : Fin (dimension d m),
      (stationaryGatesWithExterior (F := F) G A E).C (e i) (m,j.val,0) ≠ 0 := by
    cases i with
    | inl i =>
      cases i
      exact actualExterior_mono_active (F := F) G A E m h
    | inr i =>
      cases i
      obtain ⟨j,hj⟩ := ExteriorFinite.extraActive M
      refine ⟨j,?_⟩
      have hread := actualExterior_read (F := F) G A E h (.inr (.inr ())) (.inl j)
      change (stationaryGatesWithExterior (F := F) G A E).C (e (.inr ())) (m,j.val,0) =
        (ExteriorFinite.M M) (.inr (.inr ())) (.inl j) at hread
      exact hread ▸ hj
  exact partnerGateOfAddress P e hv (fun i _ => he i) (ExteriorFinite.M M) (ExteriorFinite.unitary M) (ExteriorFinite.symmetric M)
    (exteriorAddress_nonempty hs.1) ha

/-- Start with the already installed gates at ordinary, terminal and
ground prices. In the exterior replacement use the two genuine
monopole words and their exact per-level finite unitary. -/
def stationaryExteriorPartnerLevels (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) (m : ℕ) :
    PartnerLevelGate P (stationaryGatesWithExterior (F := F) G A E) m :=
  if h : exteriorFallback d m then exteriorPartnerLevel G A B E hmargin h
  else (stationaryPartnerLevels P G A (stationaryPartnerCrossing_disjoint P G A B.lengthPositive
    B.ordinaryPorts B.partnerLower B.partnerUpper) τ hτ m).transfer
      (stationaryGatesWithExterior_vacuum_unchanged G A E h)

theorem stationaryExteriorPartnerLevels_crossing
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) {m : ℕ} (hm : PartnerPorts.crosses s m)
    (i j : PartnerLevelRows d D m) :
    (stationaryExteriorPartnerLevels G A B E hmargin τ hτ m).gate (.inl i) (.inl j) =
      if i.2.val = j.2.val then (stationaryPartnerReturn G A F).entry m (τ m) i.1 j.1 else 0 := by
  have h : ¬ exteriorFallback d m := fun he => he.2.2.2.not_ge hm.2
  have ho := partnerCrosses_ordinary B.crossingLow B.crossingHigh hm
  rw [stationaryExteriorPartnerLevels, dite_eq_right h]
  change (stationaryPartnerLevels P G A _ τ hτ m).gate (.inl i) (.inl j) = _
  rw [stationaryPartnerLevels_ordinary P G A _ τ hτ ho,
    stationaryPartnerOrdinaryLevel_vacuum P G A _ ho (hτ m)]
  simp only [Subtype.ext_iff]

theorem exteriorFallback_of_unused (B : StationaryPartnerDesign P) {m : ℕ}
    (hm : threshold s < IdleLaw.mass s m) (hu : m ∉ stationaryUsed d) :
    exteriorFallback d m := by
  have hn : 0 < m := Nat.pos_of_ne_zero fun h => hu (Or.inl h)
  have ho : ¬ (main d m ∨ lowRange d m) := fun h =>
    hu (h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))
  have hb : ¬ boundary d m := fun h => hu (Or.inr (Or.inr (Or.inr h)))
  refine ⟨hn,ho,hb,?_⟩
  by_contra! h
  exact ho (partnerCrosses_ordinary B.crossingLow B.crossingHigh ⟨hm,h⟩)

end QG.Scalar.Microscopic
