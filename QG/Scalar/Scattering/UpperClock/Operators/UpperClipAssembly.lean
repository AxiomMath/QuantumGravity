import QG.Scalar.Scattering.UpperClock.Operators.UpperCellAssembly
import QG.Scalar.Scattering.Radial.RadialClipGraphAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenClip

/-! Global upper-group graph control from ordinary and frozen clipped estimates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock

variable {c : Constants} {x : Realized c}

private theorem upperCellClipEstimate_of_groups (M : UpperMesh)
    (U : Unitary x.H x.H) (G : ℕ → Unitary x.H x.H)
    (hagree : ∀ j (v : x.H.E), U (cellProjection x M j v) = G j (cellProjection x M j v))
    (hcomm : ∀ j (v : x.H.E), cellProjection x M j (G j v) = G j (cellProjection x M j v))
    (hsmall : ∀ (j r : ℕ), ∃ C ≥ (0 : ℝ), ∀ (L : ℕ) (v : x.H.E),
      let W := radialClip (radialNumber x) 0 L r
      ‖W (G j v)‖ ≤ C * ‖W v‖)
    (hlarge : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ (L : ℕ) (v : x.H.E),
      let u := M.edge (j+1)
      let W := radialClip (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ L r
      ‖W (G j v)‖ ≤ C * ‖W v‖) :
    UpperCellClipEstimate M U := by
  intro r
  obtain ⟨C, hC, hlarge_r⟩ := hlarge r
  have hhigh : ∀ᶠ j in atTop, (1 : ℝ) ≤ M.edge j := tendsto_atTop.mp M.unbounded 1
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hhigh.and hlarge_r)
  choose Csmall _ hsmall_r using fun j => hsmall j r
  let Bsmall := (Finset.range (J+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩ Csmall
  let B := max 1 (max ((6 : ℝ)^r * C) Bsmall)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro j L v hv
  let u := M.edge (j+1)
  let W := radialClip (radialNumber x) 0 L r
  let w := G j v
  have hUv : U v = w := by simpa only [hv] using hagree j v
  rw [hUv]
  change ‖W w‖ ≤ B * (‖W v‖ + (1+u)^(66*r) * ‖v‖)
  have hu₀ : 0 < u := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
  have hcost : 0 ≤ (1+u)^(66*r) * ‖v‖ := by positivity
  by_cases hj : J ≤ j
  · have hj' := hJ j hj
    have hu : 1 ≤ u := hj'.1.trans (M.ordered.monotone (Nat.le_succ j))
    have hw : cellProjection x M j w = w := by simpa only [hv] using hcomm j v
    have hEv : boundedEnergy x (c.mass * u) v := by
      simpa only [hv] using cellProjection_boundedEnergy x M j v
    have hEw : boundedEnergy x (c.mass * u) w := by
      simpa only [hw] using cellProjection_boundedEnergy x M j w
    have hprop := upperFrozenClip_propagate hu L r hC hEv hEw (hj'.2 L v)
    have htail : (6 : ℝ)^r * C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    exact hprop.trans (mul_le_mul_of_nonneg_right htail (add_nonneg (norm_nonneg _) hcost))
  · have hmem : j ∈ Finset.range (J+1) := Finset.mem_range.mpr (by omega)
    have hsmallB : Csmall j ≤ B :=
      (Finset.le_sup' Csmall hmem).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (hsmall_r j L v).trans
      ((mul_le_mul_of_nonneg_right hsmallB (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcost) hB.le))

variable {p : Packets x} {A : CollisionData} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {width : ℕ → Option ℝ}
variable (h : FullCollisionCoreBounds p A)

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

variable {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}

theorem upperFullGroup_graphs_of_clips
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width)
    (s : ℝ)
    (hsmall : ∀ (j r : ℕ), ∃ C ≥ (0 : ℝ), ∀ (L : ℕ) (v : h.fullSignedRealization.H.E),
      let W := radialClip (radialNumber h.fullSignedRealization) 0 L r
      ‖W ((upperFullCellGroup (d := d) h (V := V) F hc T j).U s v)‖ ≤ C * ‖W v‖)
    (hlarge : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ (L : ℕ) (v : h.fullSignedRealization.H.E),
      let u := M.edge (j+1)
      let W := radialClip (upperFrozenSpectral h.fullSignedRealization u) ⌈(1+u)^66⌉₊ L r
      ‖W ((upperFullCellGroup (d := d) h (V := V) F hc T j).U s v)‖ ≤ C * ‖W v‖) :
    GraphControl h.fullSignedRealization.F.energy
      ((upperFullGroup (d := d) h (V := V) F hc T).U s) ∧
    Canonical.DS.jointPowers h.fullSignedRealization.F
      ((upperFullGroup (d := d) h (V := V) F hc T).U s) := by
  let U := (upperFullGroup (d := d) h (V := V) F hc T).U s
  let G (j : ℕ) := (upperFullCellGroup (d := d) h (V := V) F hc T j).U s
  have hagree (j : ℕ) (v : h.fullSignedRealization.H.E) :
      U (cellProjection h.fullSignedRealization M j v) = G j (cellProjection h.fullSignedRealization M j v) :=
    upperFullGroup_on_cell (d := d) h (V := V) F hc T j s v
  have hcomm (j : ℕ) (v : h.fullSignedRealization.H.E) :
      cellProjection h.fullSignedRealization M j (G j v) = G j (cellProjection h.fullSignedRealization M j v) :=
    upperFullCellGroup_commutes_cell (d := d) h (V := V) F hc T j s v
  have hcell (j : ℕ) : Commute (unitaryOp U) (cellProjection h.fullSignedRealization M j) := by
    apply ContinuousLinearMap.ext
    intro v
    change U (cellProjection h.fullSignedRealization M j v) =
      cellProjection h.fullSignedRealization M j (U v)
    exact (hagree j v).trans (upperFullGroup_projection (d := d) h (V := V) F hc T j s v).symm
  exact upper_graphs_of_cell_clip (x := h.fullSignedRealization) (M := M) U hcell
    (upperFullGroup_fixes_below (d := d) h (V := V) F hc T s)
    (upperCellClipEstimate_of_groups (x := h.fullSignedRealization) M U G
      hagree hcomm hsmall hlarge)

end QG.Scalar.Scattering
