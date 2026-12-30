import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer

/-! The fixed finite logical basis suffices for a uniform residence
bound on its coherently placed entrance, with the exact loss summed
over the original basis and visit dates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private U Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private firstUpperZeroOp firstUpperZeroOp_apply from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer
open PhysicalStrictSectionGram (incidentSynthesis_le_of_sum_norm_sq)

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- Summing the actual loss over a fixed logical basis pays its
quadratic form on the whole logical unit ball. The sum is over
logical inputs and visits, with their original coherent placement. -/
theorem firstUpperZero_of_logical_trace {L : Hilbert} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℂ L.E) (J : Iso L (Body (x := x) (d := d) (D := D)))
    (N : ℕ) (u : L.E) :
    (∑ n ∈ Finset.range N, ‖firstUpperZero G A K E hmargin decay (J u) n‖ ^ 2) ≤
      ‖u‖ ^ 2 * ∑ i, ∑ n ∈ Finset.range N,
        ‖firstUpperZero G A K E hmargin decay (J (e i)) n‖ ^ 2 := by
  let v (i : ι) := e.repr u i
  have hnorm : ∑ i, ‖v i‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, e.repr.norm_map]
  have hs (n : ℕ) :
      firstUpperZero G A K E hmargin decay (J u) n =
        ∑ i, v i • firstUpperZero G A K E hmargin decay (J (e i)) n := by
    conv_lhs => rw [← e.sum_repr u]
    simp only [← firstUpperZeroOp_apply, map_sum, map_smul, v]
  calc
    _ ≤ ∑ n ∈ Finset.range N, (∑ i, ‖firstUpperZero G A K E hmargin decay (J (e i)) n‖ ^ 2) *
        (∑ i, ‖v i‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro n _
      rw [hs]
      exact incidentSynthesis_le_of_sum_norm_sq _ _ le_rfl
    _ = _ := by
      rw [hnorm, ← Finset.sum_mul, Finset.sum_comm]
      exact mul_comm _ _

/-- The trace allowance on the original logical basis and the
terminal reflection bound pay the installed residual uniformly
on the placed logical unit ball. -/
theorem residual_of_logical_trace {L : Hilbert} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℂ L.E) (J : Iso L (Body (x := x) (d := d) (D := D)))
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ l (hl : boundary d l) j, terminalRetention G F hl j ≤ ρ)
    (m k : ℕ) (hspan : ∀ u, J u ∈ PartnerComparison.initial (data G A K E hmargin decay) m)
    (htrace : (∑ i, ∑ n ∈ Finset.range (m+1),
      ‖firstUpperZero G A K E hmargin decay (J (e i)) n‖ ^ 2) ≤ ε^2 / ((m+1 : ℕ) : ℝ))
    (u : L.E) (hu : ‖u‖ ≤ 1) :
    let V := U G A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D)) (V^[m+1+k] (J u))‖ ≤ ε + ρ^k := by
  have hv : J u ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m :=
    ⟨hspan u, (J.norm_map u).trans_le hu⟩
  apply residual_of_firstUpperZero G A K E hmargin decay hρ hε hret m k hv
  exact (firstUpperZero_of_logical_trace G A K E hmargin decay e J (m+1) u).trans
    ((mul_le_mul_of_nonneg_left htrace (sq_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hu)))

end QG.Scalar.Microscopic.StationaryExterior
