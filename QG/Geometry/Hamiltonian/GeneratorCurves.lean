import QG.Geometry.Hamiltonian.HamiltonianVariation
import QG.Geometry.Hamiltonian.GeneratorBoundary
import QG.Geometry.Hamiltonian.UnderIntegral

/-! The weighted spaces supply all differentiability needed to
differentiate the integral with the multipliers fixed. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}
  {z w : E → Fields} {p q m : E → Potentials}
  (H : FieldBounds s z p) (G : FieldBounds s w q) (c : Constants)

include H

theorem curves :
    ∀ᶠ y in 𝓝 0, ∀ a : ℝ → E, a 0 = y → DifferentiableAt ℝ a 0 →
      ∀ V x, CurveAt c (z ∘ a) (p ∘ a) V x := by
  have hm := H.metric c
  filter_upwards [H.phi.decay.pointwise, H.pi.decay.pointwise,
    eventually_all.mpr fun i => (H.phi.diff i).decay.pointwise,
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hm.entry i j).decay.pointwise,
    eventually_all.mpr fun i => eventually_all.mpr fun j => (H.momentum c i j).decay.pointwise,
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hm.connection k i j).decay.pointwise,
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((hm.entry i j).diff k).decay.pointwise] with y hf hw hb hh hp hC hD a h0 ha V x
  subst y
  refine ⟨fun i j => ((hh i j x).comp 0 ha).hasDerivAt,
    fun i j => ((hp i j x).comp 0 ha).hasDerivAt, ((hf x).comp 0 ha).hasDerivAt,
    ((hw x).comp 0 ha).hasDerivAt, fun i => (hb i x).comp 0 ha,
    fun k i j => (hC k i j x).comp 0 ha, fun i j => ?_⟩
  exact DifferentiableAt.fun_sum (u := Finset.univ) fun k _ =>
    ((((hD k i j x).comp 0 ha).const_mul (V k x)).add
      (((hh k j x).comp 0 ha).mul_const (partialD (V k) i x))).add
        (((hh i k x).comp 0 ha).mul_const (partialD (V k) j x))

def Symmetric (c : Constants) (z : Fields) (p : Potentials) : Prop :=
  (∀ x, (z.metric c p x).IsSymm) ∧ (∀ x, (z.momentum c p x).IsSymm)

omit H in
theorem symmetric_tt {z : Fields} (ht : z.IsTT) (p : Potentials) :
    Symmetric c z p := by
  refine ⟨ht.1.metric_symm c p, fun x => Matrix.IsSymm.ext fun i j => ?_⟩
  have he : kr i j = kr j i := by simp [kr, eq_comm]
  simp only [Fields.momentum, Matrix.of_apply, ht.2.symm i j, he]
  ring

def potential (c : Constants) (z : Fields) (p m : Potentials) :=
  ∫ x, z.hamiltonianDensity c p m x

variable (hu : SobGerm (s+2) 0 false (fun y => (m y).u))
  (hv : ∀ i, SobGerm (s+2) 0 false (fun y => (m y).Y i))
  (hs : ∀ᶠ y in 𝓝 0, Symmetric c (z y) (p y))
  (gs : ∀ᶠ y in 𝓝 0, Symmetric c (w y) (q y))

include G hu hv hs gs

theorem surface_terms :
    SurfaceDecay (fun y => boundary c (z y) (w y) (p y) (q y) (1+(m y).u) (m y).Y) := by
  apply boundary_decay H G c ((WithConstant.const _ 1).add hu.adjoin) hv _ (hs.mono fun _ h => h.1)
    (gs.mono fun _ g => g.1)
  intro x
  exact add_eq_left.mpr (congrFun hu.at_zero x)

set_option maxHeartbeats 400000 in
theorem integral_change :
    ∀ᶠ y in 𝓝 0, potential c (z y) (p y) (m y) - potential c (w y) (q y) (m y) =
      ∫ x, difference c (z y) (w y) (p y) (q y) (1+(m y).u) (m y).Y x := by
  have hn : WithConstant (s+2) (fun y => 1 + (m y).u) := (WithConstant.const _ 1).add hu.adjoin
  have hd := difference_decay H G c hn hv
  have hb := surface_terms H G c hu hv hs gs
  have h₁ := H.hamiltonian_decay c (m := m) hu.decay (fun i => (hv i).decay)
  have h₂ := G.hamiltonian_decay c (m := m) hu.decay (fun i => (hv i).decay)
  filter_upwards [state_regular H c, state_regular G c, hs, gs, hn.smooth,
    eventually_all.mpr fun i => (hv i).smooth, (h₁.integral (by decide)).1,
    (h₂.integral (by decide)).1, (hd.integral (by decide)).1,
    eventually_all.mpr (fun i => (hb i).eventually_falls)] with y hy gy hsy gsy hny hvy hA hB hD hF
  have hN : ContDiff ℝ 2 (1 + (m y).u) := hny.of_le (by simp)
  have hV : Current (m y).Y := fun i =>
    (hvy i).of_le (le_trans (b := 2) (by norm_num) (by simp))
  have H' := hy hsy.1 hsy.2
  have G' := gy gsy.1 gsy.2
  refine integral_sub_of_div hA hB hD (boundary_smooth H' G' hN hV) hF (fun x => ?_)
  rw [← density_eq, ← density_eq, density_sub H' G' hN hV]

end QG.Geometry.Hamiltonian
