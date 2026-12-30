import QG.Approximation.FiniteNets.Variation

/-! Bounds on one equal-time letter, with a common price for changing the label. Use a second price for the intermediate displacement in a half step. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {x : H.E}
    {p q r l : ℕ} {R C : ℝ} {z w : Label}

def Pulse.relabel (f : Label → Label) : Pulse → Pulse
  | .move z => .move (f z)
  | .field z => .field (f z)

theorem push_regular (hs : Preserved (current D) (regularSet D.energy))
    (hx : x ∈ regularSet D.energy) (z : Label) : pushLabel D z x ∈ regularSet D.energy := by
  rw [← now_move]
  exact hs.act hx [.move z]

structure Variation (D : Dynamics H hbar) (q l : ℕ) (R C : ℝ) : Prop where
  positive : 0 < C
  read : ∀ x ∈ regularSet D.energy, ∀ z w,
    dist (readLabel D z x) (readLabel D w x) ≤
      C * dist (gauge l z) (gauge l w) * grade D.energy q x
  move : ∀ x ∈ regularSet D.energy, ∀ z w, ‖gauge l w‖ ≤ R →
    dist (pushLabel D z x) (pushLabel D w x) ≤
      C * dist (gauge l z) (gauge l w) * grade D.energy q x

theorem variation_of_prices (hs : Preserved (current D) (regularSet D.energy))
    (hw : Cutoffs.HalfStep D) (h₁ : Price D p q l R C) (h₂ : Price D q r l R C) (hr : q ≤ r) :
    Variation D r l R (C + C*C) := by
  have hc := zero_lt_one.trans_le h₁.one
  have hb {x : H.E} (hx : x ∈ regularSet D.energy) (z w : Label) :
      ‖readLabel D (z-w) x‖ ≤ C * dist (gauge l z) (gauge l w) * grade D.energy q x := by
    rw [dist_eq_norm,← map_sub]
    exact h₁.norm hs hx _
  refine ⟨by positivity,fun x hx z w => ?_,fun x hx z w ht => ?_⟩
  · rw [dist_eq_norm,read_sub hs hw hx]
    refine (hb hx z w).trans (mul_le_mul ?_ (grade_mono D.positive hx hr)
      (grade_nonneg ..) (by positivity))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg
  have hu := push_regular hs hx w
  refine (push_distance (z := z) (w := w) hw (read_graph hs hx _) (read_graph hs hu _)).trans ?_
  refine (add_le_add ((hb hx z w).trans (mul_le_mul_of_nonneg_left
    (grade_mono D.positive hx hr) (by positivity))) ((hb hu z w).trans
      (mul_le_mul_of_nonneg_left (h₂.move w ht x hx) (by positivity)))).trans_eq ?_
  ring

theorem Priced.letter (a : Priced D) (hw : Cutoffs.HalfStep D) (p : ℕ) :
    ∃ q l, p+1 ≤ q ∧ ∀ l' ≥ l, ∀ R : ℝ, 1 ≤ R → ∃ C K,
      Price D p q l' R C ∧ Variation D q l' R K := by
  obtain ⟨u,l,hu⟩ := a.costs p
  let v := max (p+1) u
  obtain ⟨r,l₁,hr⟩ := a.costs v
  refine ⟨max v r,max l l₁,(le_max_left ..).trans (le_max_left ..),fun l' hl R hR => ?_⟩
  obtain ⟨B,hB⟩ := hu R hR
  obtain ⟨C,hC⟩ := hr R hR
  have h₁ : Price D p v l' R (max B C) :=
    hB.enlarge (le_max_right ..) (le_of_max_le_left hl) (le_max_left ..)
  have h₂ : Price D v (max v r) l' R (max B C) :=
    hC.enlarge (le_max_right ..) (le_of_max_le_right hl) (le_max_right ..)
  exact ⟨_,_,h₁.enlarge (le_max_left ..) le_rfl le_rfl,
    variation_of_prices a.stable hw h₁ h₂ (le_max_left ..)⟩

end QG.Approximation
