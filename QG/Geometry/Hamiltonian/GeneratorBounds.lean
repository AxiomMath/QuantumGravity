import QG.Geometry.Constraints.HamiltonianChange

/-! Weights for the Lie terms, the scalar current and the first
variation of the unit-end Hamiltonian. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}
  {z w : E → Fields} {p q : E → Potentials} {N : E → Function3} {V : E → Vector3}
  (H : FieldBounds s z p) (G : FieldBounds s w q) (c : Constants)
  (hn : WithConstant (s+2) N) (hv : ∀ i, SobGerm (s+2) 0 false (fun y => V y i))

include H in
theorem state_regular :
    ∀ᶠ y in 𝓝 0, (∀ x, ((z y).metric c (p y) x).IsSymm) →
      (∀ x, ((z y).momentum c (p y) x).IsSymm) → RegularState c (z y) (p y) := by
  filter_upwards [(H.metric c).regular, H.phi.smooth, H.pi.smooth,
    eventually_all.mpr fun i => eventually_all.mpr fun j => (H.momentum c i j).smooth]
    with y hh hf hb hp hs ht
  exact ⟨hh hs, ht, fun i j => (hp i j).of_le (by simp), hf.of_le (by simp), hb.of_le (by simp)⟩

include H hv

theorem metricLie_germ (i j : Axis) :
    SobGerm (s+1) 1 false (fun y x => metricLie ((z y).metric c (p y)) (V y) x i j) := by
  have h (a b : Axis) := (H.metric c).entry a b
  exact SobGerm.sum Finset.univ fun k _ => ((((hv k).down.mul ((h i j).diff k)).of_quadratic).add
    ((h k j).down.mul_left ((hv k).diff i))).add ((h i k).down.mul_left ((hv k).diff j))

theorem momentumLie_germ (i j : Axis) :
    SobGerm s 2 true (fun y x => momentumLie ((z y).momentum c (p y)) (V y) x i j) := by
  have h (a b : Axis) := H.momentum c a b
  have h₁ (k : Axis) := (hv k).down.down.mul ((h i j).diff k)
  have h₂ (k : Axis) := ((hv k).diff k).down.mul (h i j).down
  have h₃ (k : Axis) := (h k j).down.mul ((hv i).diff k).down
  have h₄ (k : Axis) := (h i k).down.mul ((hv j).diff k).down
  exact SobGerm.sum Finset.univ fun k _ => (((h₁ k).add (h₂ k)).sub (h₃ k)).sub (h₄ k)

include hn in
theorem scalarFlow_germ (i : Axis) :
    SobGerm (s+1) 1 false
      (fun y => scalarFlow ((z y).metric c (p y)) (z y) (N y) (V y) i) :=
  (hn.down.mul_left (SobGerm.sum _ fun j _ =>
    ((H.metric c).densInv_entry i j).down.mul_left (H.phi.diff j))).add
    ((hv i).down.mul H.pi).of_quadratic

theorem scalarTerm_decay {U : E → Vector3}
    (hu : ∀ i, SobGerm (s+1) 1 false (fun y => U y i)) :
    Decay 14 (fun y => scalarTerm (V y) (U y) (z y)) := by
  have h₁ (i : Axis) := ((hv i).down.mul (H.pi.mul (H.phi.diff i))).improved
  have h₂ (i : Axis) := ((hu i).mul (H.phi.diff i)).improved
  have h₃ := ((SobGerm.sum Finset.univ fun i _ => (hu i).diff i).mul H.phi.down.down).improved
  unfold scalarTerm advection
  apply Decay.sub
  · exact Decay.sum _ fun i _ => h₁ i
  · exact (Decay.sum _ fun i _ => h₂ i).add h₃

include G hn

set_option maxHeartbeats 500000 in
theorem difference_decay :
    Decay 14 (fun y x => difference c (z y) (w y) (p y) (q y) (N y) (V y) x) := by
  have hk := hn.decay.mul ((H.kinetic c).sub (G.kinetic c)).improved
  have hr := CurvatureChange.difference_decay (H.metric c) (G.metric c) hn
  have hR : Decay 14 (fun y x => CurvatureChange.difference
      ((z y).metric c (p y)) ((w y).metric c (q y)) (N y) x / c.gamma) := by
    simp only [div_eq_mul_inv]
    exact Decay.mul (d := 14) (e := 0) hr (Decay.const c.gamma⁻¹)
  have hP (i j : Axis) := ((metricLie_germ H c hv i j).mul
    ((H.momentum c i j).sub (G.momentum c i j))).improved
  have hg (i j : Axis) := ((momentumLie_germ G c hv i j).mul
    ((H.perturbation c i j).sub (G.perturbation c i j)).down.down).improved
  have hU := scalarFlow_germ G c hn hv
  have hT := (scalarTerm_decay H hv hU).sub (scalarTerm_decay G hv hU)
  simp only [difference]
  refine Decay.add ?_ hT
  apply Decay.sub
  · apply Decay.add (hk.sub hR)
    unfold dot3
    exact Decay.sum Finset.univ fun i _ => Decay.sum Finset.univ fun j _ => hP i j
  · unfold dot3
    apply Decay.sum
    intro i _
    apply Decay.sum
    intro j _
    apply (hg i j).congr
    exact .of_forall fun y => funext fun x => by
      simp only [Matrix.sub_apply, sub_sub_sub_cancel_right]

end QG.Geometry.Hamiltonian
