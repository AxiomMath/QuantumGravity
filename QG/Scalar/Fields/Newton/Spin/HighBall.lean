import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! Finite free graph orders for one displaced column. The size and
radius are those used in BroadInputs throughout a product of readings. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {H : Hilbert}

/-- At most m additional graph orders are tested on the incident ball. -/
structure HighBall (G : Spectrum H) (m : ℕ) (R D : ℝ) (v : H.E) : Prop where
  norm : ‖v‖ ≤ D
  graph : ∀ i ≤ m, G.graphBound i v (2*D*R^i)

namespace HighBall

variable {G : Spectrum H} {m k : ℕ} {R D A : ℝ} {v w : H.E}

theorem lower (h : HighBall G m R D v) (hk : k ≤ m) : HighBall G k R D v :=
  ⟨h.norm,fun i hi => h.graph i (hi.trans hk)⟩

theorem mono (h : HighBall G m R D v) (hR : 0 ≤ R) (hD : D ≤ A) :
    HighBall G m R A v := by
  refine ⟨h.norm.trans hD,?_⟩
  intro i hi
  obtain ⟨z,hz,hzN⟩ := h.graph i hi
  exact ⟨z,hz,hzN.trans (by gcongr)⟩

theorem zero (G : Spectrum H) (m : ℕ) (R : ℝ) : HighBall G m R 0 0 := by
  refine ⟨le_of_eq (norm_zero),?_⟩
  intro i _
  exact ⟨0,⟨_,map_zero (G.power i).toFun⟩,by simp⟩

theorem add (h : HighBall G m R D v) (g : HighBall G m R A w) :
    HighBall G m R (D+A) (v+w) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.norm g.norm),?_⟩
  intro i hi
  obtain ⟨z,hz,hzN⟩ := h.graph i hi
  obtain ⟨y,hy,hyN⟩ := g.graph i hi
  exact ⟨z+y,graphMem.mpr ((G.power i).graph.add_mem (graphMem.mp hz) (graphMem.mp hy)),
    (norm_add_le _ _).trans ((add_le_add hzN hyN).trans_eq (by ring))⟩

theorem smul (h : HighBall G m R D v) (a : ℂ) : HighBall G m R (‖a‖*D) (a • v) := by
  refine ⟨(norm_smul a v).trans_le (mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)),?_⟩
  intro i hi
  obtain ⟨z,hz,hzN⟩ := h.graph i hi
  exact ⟨a • z,graphMem.mpr ((G.power i).graph.smul_mem a (graphMem.mp hz)),
    (norm_smul a z).trans_le
      ((mul_le_mul_of_nonneg_left hzN (norm_nonneg a)).trans_eq (by ring))⟩

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ} {v : ι → H.E}
    (h : ∀ i ∈ s, HighBall G m R (D i) (v i)) :
    HighBall G m R (∑ i ∈ s, D i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero G m R
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HighBall

theorem high_inputs_ball {c : Constants} {x : Realized c} {L R D : ℕ → ℝ}
    {v : ℕ → x.H.E} (hv : BroadInputs x L R D v) (m : ℕ) :
    ∀ᶠ n in atTop, HighBall x.F.energy m (R n) (D n) (v n) := by
  have h := (eventually_all_finset (Finset.range (m+1))).mpr
    (fun i _ => hv.2 i)
  filter_upwards [hv.1,h] with n hn hg
  exact ⟨hn.2.2,fun i hi => hg i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

end QG.Scalar.Fields
