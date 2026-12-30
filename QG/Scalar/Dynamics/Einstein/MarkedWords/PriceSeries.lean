import QG.Scalar.Dynamics.Einstein.MarkedWords.UncoveredPrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedBudget
import QG.Scalar.Dynamics.Einstein.Response.GroupSchur
import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedRatio

/-! `sp:II:price-conditions`, extraction. Weighted synthesis at the original prices is
stable under the disjoint resolution of the spin tests, even when several ordinary dyads
occur at a single price. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Spectral Recognition

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {C R₀ : ℝ}
    {patch : SpinShellObservable (ResponseRetainedRow → Prop)}

/-- The ordinary part is priced with its own shifted-energy graph.
On an increase the weight refers to the price *before* the increase. -/
def ResponsePriceSeries (S : Sectors x.H) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (v : x.H.E) (P : ℝ) : Prop :=
  ∃ (w : x.H.E) (z : ℕ → x.H.E), x.F.energy.graphBound (23/15) w P ∧
    HasSum z (v - w) ∧ (∀ j, ResponseRetainedInput (x := x) S C R₀ patch j (z j)) ∧
    ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖z j‖)^2 ≤ P^2

private theorem retained_raised_budget (S : Sectors x.H) (hC : 1 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ {patch : SpinShellObservable (ResponseRetainedRow → Prop)}
        (A : ℝ) (order : ResponseRetainedRow ≃ ℕ) {z : ℕ → x.H.E} {u : x.H.E} {P : ℝ},
        HasSum z u → (∀ j, ResponseRetainedInput (x := x) S C R₀ patch j (z j)) →
        (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖z j‖)^2 ≤ P^2) →
        ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) *
          ‖responseRetainedGroup S C R₀ patch A order u j‖)^2 ≤ (D*P)^2 := by
  obtain ⟨B,hB,ratio⟩ := response_retained_ratio hC
  obtain ⟨D,hD,schur⟩ := response_group_schur (H := x.H) hB
  refine ⟨D,hD,?_⟩
  intro R₀ hR₀ patch A order z u P hSum hs hz I
  let O := responseRetainedObservable c C R₀ patch
  let E (j : ℕ) := ⋃ i : Fin 3 × ℤ, responseRetainedEvent A order (i.1, j, i.2)
  have hE (j : ℕ) : MeasurableSet (E j) :=
    MeasurableSet.iUnion fun _ => responseRetainedEvent_measurable A order _
  let T (j : ℕ) := (O.spectral S).P (E j)
  have hCut (k j : ℕ) (hjk : B * r j < r k) : T k (z j) = 0 := by
    apply (O.event_zero_iff S (hE k) (z j)).mpr
    intro n
    filter_upwards [hs j n] with y hy σ hσ
    by_contra hne
    obtain ⟨i,l,hi⟩ := hy σ hne
    obtain ⟨a,ha⟩ := mem_iUnion.mp hσ
    have hTest := (responseRetainedEvent_test A order (a.1,k,a.2) ha).2
    exact hjk.not_ge (ratio hR₀ patch hi (show responseRetainedTest c C R₀ patch
      (a.1,k,a.2) y σ from hTest))
  simp only [response_retained_group_eq_projection]
  exact schur T z hSum hz (fun j v => O.contract S (hE j) v) hCut I

private theorem square_add_price {a b d : ℝ} (ha : 0 ≤ a) (h : a ≤ b + d) :
    a^2 ≤ 2 * (b^2 + d^2) :=
  (pow_le_pow_left₀ ha h 2).trans (by nlinarith only [sq_nonneg (b-d)])

/-- Simultaneous bounds on the uncovered component and the actual
disjoint groups. The constant is uniform in the cut, the enumeration,
the patch and the column. -/
theorem response_price_resolution (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hC : 1 ≤ C) :
    ∃ M ≥ (1 : ℝ), ∀ {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ {patch : SpinShellObservable (ResponseRetainedRow → Prop)}
        {v : x.H.E} {P : ℝ}, ResponsePriceSeries (x := x) S C R₀ patch v P →
        ∀ (A : ℝ) (order : ResponseRetainedRow ≃ ℕ),
          x.F.energy.graphBound (23/15) (responseUncoveredVector S C R₀ patch A v) P ∧
          ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) *
            ‖responseRetainedGroup S C R₀ patch A order v j‖)^2 ≤ (M*P)^2 := by
  obtain ⟨B,hB,ordinary⟩ := response_retained_ordinary_budget S hF hC
  obtain ⟨D,hD,raised⟩ := retained_raised_budget (x := x) S hC
  let M := 1 + 2 * (B + D)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M,hM,?_⟩
  intro R₀ hR₀ patch v P hPrice A order
  obtain ⟨w,z,hw,hz,hs,hSquare⟩ := hPrice
  refine ⟨response_uncovered_of_retained S hF hw hz hs A,?_⟩
  obtain ⟨y,hy,hyN⟩ := hw
  obtain ⟨y',hy',hy'N⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (by norm_num : (46/45 : ℝ) ≤ 23/15) hy
  intro I
  let weight (j : ℕ) := r j ^ (23/15 : ℝ)
  let g := responseRetainedGroup S C R₀ patch A order
  have hSplit (j : ℕ) : g v j = g w j + g (v-w) j := by
    simp only [g,response_retained_group_eq_projection,map_sub,add_sub_cancel]
  have hTerm (j : ℕ) : (weight j * ‖g v j‖)^2 ≤
      2 * ((weight j * ‖g w j‖)^2 + (weight j * ‖g (v-w) j‖)^2) := by
    have hj : 0 ≤ weight j := by unfold weight r; positivity
    apply square_add_price (mul_nonneg hj (norm_nonneg _))
    rw [hSplit, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hj
  have hOrd := (ordinary R₀ patch A order w y' hy' I).trans
    (pow_le_pow_left₀ (mul_nonneg hB (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hy'N.trans hyN) hB) 2)
  have hRaised := raised hR₀ A order hz hs hSquare I
  calc
    _ ≤ ∑ j ∈ I, 2 * ((weight j * ‖g w j‖)^2 + (weight j * ‖g (v-w) j‖)^2) :=
      Finset.sum_le_sum fun j _ => hTerm j
    _ ≤ 2 * ((B*P)^2 + (D*P)^2) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hOrd hRaised) (by norm_num)
    _ ≤ (M*P)^2 := by
      rw [mul_pow,mul_pow,mul_pow,← add_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg P)
      dsimp only [M]
      nlinarith only [hB,hD,mul_nonneg hB hD,sq_nonneg B,sq_nonneg D]

end QG.Scalar.Fields
