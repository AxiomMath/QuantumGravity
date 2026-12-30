import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingGraph
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! Graph prices in the common dilated coordinates for incident
radii below the laboratory scale. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_add bound_smul)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L R M N : ℝ} {m k : ℕ} {u v : x.H.E}

theorem ComovingGraph.lower (h : ComovingGraph x L R k M u) (hk : m ≤ k) :
    ComovingGraph x L R m M u := ⟨h.1, fun j hj => h.2 j (hj.trans hk)⟩

theorem ComovingGraph.enlarge (h : ComovingGraph x L R m M u) (hR : 1 ≤ R) (hM : M ≤ N) :
    ComovingGraph x L R m N u :=
  ⟨h.1.trans hM, fun j hj => bound_enlarge (h.2 j hj)
    (mul_le_mul_of_nonneg_left hM (pow_nonneg (zero_le_one.trans hR) _))⟩

theorem ComovingGraph.add (h : ComovingGraph x L R m M u) (g : ComovingGraph x L R m N v) :
    ComovingGraph x L R m (M + N) (u + v) := by
  refine ⟨add_nonneg h.1 g.1, fun j hj => ?_⟩
  rw [map_add, mul_add]
  exact bound_add (h.2 j hj) (g.2 j hj)

theorem ComovingGraph.smul (h : ComovingGraph x L R m M u) (t : ℂ) :
    ComovingGraph x L R m (‖t‖ * M) (t • u) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun j hj => ?_⟩
  rw [map_smul, mul_left_comm (R^j)]
  exact bound_smul t (h.2 j hj)

theorem ComovingGraph.zero (hR : 1 ≤ R) (hM : 0 ≤ M) : ComovingGraph x L R m M 0 := by
  refine ⟨hM, fun j _ => ?_⟩
  rw [map_zero]
  exact ⟨0, QG.Recognition.graphMem.mpr (x.F.energy.power j).graph.zero_mem,
    by rw [norm_zero]; exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) j) hM⟩

/-- A physical factor in ordinary coordinates. Higher input orders
are allowed, each divided by its own incident power of R. -/
def ComovingPrice (x : Realized c) (U : Unitary x.H x.H) : Prop :=
  ∀ m : ℕ, ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L R M : ℝ}, 1 ≤ R → R ≤ L → 0 ≤ M →
    ∀ {v : x.H.E}, (∀ j : ℕ, j ≤ k → x.F.energy.graphBound j v (R^j * M)) →
    let V := x.F.scaling L
    x.F.energy.graphBound m (V.symm (U (V v))) (R^m * (C*M))

/-- The same normalized powers on the installed cut during free
propagation in the energy representation. -/
def ComovingWaits (x : Realized c) : Prop :=
  ∀ m : ℕ, ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L R M : ℝ}, 1 ≤ R → R ≤ L →
    ∀ t : ℝ, ∀ {u : x.H.E}, ComovingGraph x L R k M u →
      ComovingGraph x L R m (C*M) (x.wait t u)

end QG.Scalar.Fields
