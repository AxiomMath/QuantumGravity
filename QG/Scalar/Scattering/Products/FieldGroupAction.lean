import QG.Scalar.Scattering.Products.FieldGroupUniform

/-! Simultaneous approximation of a tuple and its product. The
one-label and collective errors propagate by separate isometries. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
  {out : Bool} {n : ℕ} {U V : Unitary x.H x.H}

/-- Finite nonvacuum representatives for both the one-label vectors
and their full creation product, with the same representatives used
for the two estimates. -/
def FieldProductApprox (S : Sectors x.H) (out : Bool)
    (a : Fin n → x.H.E) (b : ℝ → x.H.E) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (r : ℕ) (v : Fin n → x.H.E),
    (∀ i, v i ∈ orderedLow S r) ∧ (∀ i, orderedCount S 0 (v i) = 0) ∧
    (∀ i, ‖v i - a i‖ ≤ ε) ∧
    ∀ᶠ t in times out, ‖fieldGroup (x := x) S r v t - b t‖ ≤ ε

/-- A colour acts separately on spatially dated finite factors in
the limiting norm of the product. -/
def FieldGroupAction (S : Sectors x.H) (n : ℕ) (out : Bool) (U : Unitary x.H x.H) : Prop :=
  ∀ (r : ℕ) (v : Fin n → x.H.E),
    (∀ i, v i ∈ orderedLow S r) → (∀ i, orderedCount S 0 (v i) = 0) →
    FieldProductApprox (x := x) S out (fun i => U (v i))
      (fun t => U (fieldGroup (x := x) S r v t))

variable {a : Fin n → x.H.E} {b : ℝ → x.H.E}

theorem FieldProductApprox.close
    (h : ∀ ε > (0 : ℝ), ∃ (d : Fin n → x.H.E) (e : ℝ → x.H.E),
      FieldProductApprox (x := x) S out d e ∧ (∀ i, ‖d i - a i‖ ≤ ε) ∧
      ∀ᶠ t in times out, ‖e t - b t‖ ≤ ε) : FieldProductApprox (x := x) S out a b := by
  intro ε hε
  obtain ⟨d, e, hde, hd, he⟩ := h (ε/2) (half_pos hε)
  obtain ⟨r, v, hv, h₀, h₁, h₂⟩ := hde (ε/2) (half_pos hε)
  refine ⟨r, v, hv, h₀, fun i => (norm_sub_le_norm_sub_add_norm_sub _ (d i) _).trans
    ((add_le_add (h₁ i) (hd i)).trans_eq (add_halves _)), ?_⟩
  filter_upwards [h₂, he] with t ht ht'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (e t) _).trans
    ((add_le_add ht ht').trans_eq (add_halves _))

theorem FieldProductApprox.finite (S : Sectors x.H) (out : Bool)
    {r : ℕ} (ha : ∀ i, a i ∈ orderedLow S r) (h₀ : ∀ i, orderedCount S 0 (a i) = 0) :
    FieldProductApprox (x := x) S out a (fieldGroup (x := x) S r a) := by
  intro ε hε
  exact ⟨r, a, ha, h₀, fun _ => by simpa using hε.le,
    .of_forall fun _ => by simpa using hε.le⟩

theorem FieldProductApprox.map (h : FieldProductApprox (x := x) S out a b)
    (hU : FieldGroupAction (x := x) S n out U) :
    FieldProductApprox (x := x) S out (fun i => U (a i)) (fun t => U (b t)) := by
  refine .close ?_
  intro ε hε
  obtain ⟨r, v, hv, h₀, h₁, h₂⟩ := h ε hε
  refine ⟨_, _, hU r v hv h₀, fun i => ?_, ?_⟩
  · rw [← map_sub, U.norm_map]
    exact h₁ i
  · filter_upwards [h₂] with t ht
    rw [← map_sub, U.norm_map]
    exact ht

theorem FieldGroupAction.trans (hU : FieldGroupAction (x := x) S n out U)
    (hV : FieldGroupAction (x := x) S n out V) :
    FieldGroupAction (x := x) S n out (U.trans V) :=
  fun r v hv h₀ => (hU r v hv h₀).map hV

/-- A common short time interval suffices even when the required
occupation cutoffs grow from one step to the next. -/
theorem fieldGroupAction_of_local (S : Sectors x.H) (n : ℕ) (out : Bool)
    (W : ℝ → Unitary x.H x.H)
    (hadd : ∀ s t v, W s (W t v) = W (s+t) v)
    {d : ℝ} (hd : 0 < d)
    (hlocal : ∀ t : ℝ, |t| ≤ d → FieldGroupAction (x := x) S n out (W t))
    (t : ℝ) : FieldGroupAction (x := x) S n out (W t) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|t|/d)
  have hk₀ : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  let s := t / (k : ℝ)
  have hs : |s| ≤ d := by
    rw [show s = t / (k : ℝ) from rfl, abs_div, abs_of_pos hk₀, div_le_iff₀ hk₀, mul_comm d]
    exact ((div_lt_iff₀ hd).mp hk).le
  have hmul (m : ℕ) : FieldGroupAction (x := x) S n out (W (m*s)) := by
    induction m with
    | zero => simpa using hlocal 0 (by simpa using hd.le)
    | succ m ih =>
      have he : W ((m.succ : ℝ)*s) = (W (m*s)).trans (W s) := by
        ext v
        rw [LinearIsometryEquiv.trans_apply, hadd, Nat.cast_succ, add_mul, one_mul, add_comm s]
      rw [he]
      exact ih.trans (hlocal s hs)
  simpa only [s, mul_div_cancel₀ _ hk₀.ne'] using hmul k

end QG.Scalar.Scattering
