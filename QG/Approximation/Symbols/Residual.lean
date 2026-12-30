import QG.Approximation.Symbols.Affordable
import QG.Approximation.Symbols.Simultaneous

/-! From one open dense approximation at a time to all the targets in its closed linear span, using only separability of the finite coefficient space. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
  {v : Y → Contraction n → X} (hv : ∀ ν, Continuous fun y => v y ν)
  (w : Contraction n → ℝ) (m : ℕ)

include hv

theorem continuous_evaluation (l : Correction n) :
    Continuous (fun y => evaluation (v y) l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih => exact (continuous_const.smul (hv p.2)).add ih

theorem open_feasible (x : X) (ε : ℝ) :
    IsOpen {y | Feasible w m (v y) x ε} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨l,hl,hp,he⟩
  have h := ((continuous_evaluation hv l).dist (continuous_const (y := x))).continuousAt (x := y)
  exact mem_of_superset (h (gt_mem_nhds he)) fun z hz => ⟨l,hl,hp,hz⟩

theorem residual_test (x : X) (hd : ∀ ε : ℝ, 0 < ε → Dense {y | Feasible w m (v y) x ε}) :
    ∀ᶠ y in residual Y, x ∈ affordable w m (v y) := by
  have h : ∀ᶠ y in residual Y, ∀ i : ℕ, Feasible w m (v y) x (1 / (↑i + 1)) :=
    eventually_countable_forall.mpr fun i =>
      residual_of_dense_open (open_feasible hv w m x _) (hd _ (by positivity))
  filter_upwards [h] with y hy
  rw [affordable_iff]
  intro ε he
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt he
  obtain ⟨l,hl,hp,hv'⟩ := hy i
  exact ⟨l,hl,hp.trans hi,hv'.trans hi⟩

theorem residual_targets [SecondCountableTopology X] (s : Set X)
    (hd : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → Dense {y | Feasible w m (v y) x ε}) :
    ∀ᶠ y in residual Y, s ⊆ (affordable w m (v y) : Set X) := by
  obtain ⟨t,hc,ht,hs⟩ := exists_countable_dense_subset s
  have h : ∀ᶠ y in residual Y, ∀ x ∈ t, x ∈ affordable w m (v y) :=
    (eventually_countable_ball hc).mpr fun x hx => residual_test hv w m x (hd x (ht hx))
  exact h.mono fun y hy => hs.trans (closure_minimal (fun x hx => hy x hx) (affordable_closed _ _ _))

omit hv in
theorem generic_axes {a : Modes} (ha : Localized a) (D : Direction)
    {P : Variations a → Prop} (h : ∀ᶠ b in residual (Variations a), P b) :
    ∃ (b : Variations a) (p : Modes) (B : WeightedAxes),
      P b ∧ p.tensor = b.1.val ∧ p.scalar = b.2.val ∧
      B.direction = D ∧ ∀ g s, B.modes.span g s = p.span g s := by
  obtain ⟨S,ho,hd,hc,hs⟩ := mem_residual_iff.mp h
  have : Countable S := hc
  obtain ⟨b,p,B,hb,h'⟩ := simultaneous ha D (fun i : S => i.val)
    (fun i => ho _ i.property) (fun i => hd _ i.property)
  exact ⟨b,p,B,hs (mem_sInter.mpr fun i hi => hb ⟨i,hi⟩),h'⟩

end QG.Approximation
