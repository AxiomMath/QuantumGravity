import QG.Scalar.Scattering.Products.FieldGroupAction

/-! Only the count-one projections enter the leading product. This
allows the approximating factors to have increasing occupation cutoffs. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar) {r n : ℕ} {v : Fin n → x.H.E}

include hF in
theorem fieldGroup_count_singletons (hv : ∀ i, v i ∈ orderedLow S r)
    (h₀ : ∀ i, orderedCount S 0 (v i) = 0) (t : ℝ) :
    orderedCount S n (fieldGroup (x := x) S r v t) =
      fieldGroup (x := x) S 1 (fun i => orderedCount S 1 (v i)) t := by
  have hl (i) := fieldFlight_low S hF t (hv i)
  have hz (i) : ⟪S.vac, fieldFlight x t (v i)⟫_ℂ = 0 := by
    rw [← field_vacuum_zero, fieldFlight_count S hF, h₀, map_zero]
  have hp (i) := fieldFlight_low S hF t
    (orderedLow_of_count S (le_refl 1)
      (show orderedCount S 1 (orderedCount S 1 (v i)) = _ from
        (orderedCount_count S 1 1 (v i)).trans (ite_eq_left rfl)))
  apply eqByTotal (config_total S)
  intro u
  rw [field_count_test, fieldGroup, fieldProduct_leading S r hl hz _ _ (by simp),
    Finset.card_univ, Fintype.card_fin, ite_eq_left rfl, fieldGroup,
    fieldProduct_pair S 1 hp]
  exact Finset.prod_congr rfl fun i _ => by rw [← field_count_test, fieldFlight_count S hF]

include hF in
theorem fieldGroup_singletons {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) (t : ℝ) :
    fieldGroup (x := x) S 1 (fun i => p.single (g i)) t =
      Real.sqrt (n.factorial : ℝ) • x.F.free t (p.inject n (invariant c (productLabel g))) := by
  let u (i : Fin n) := p.single (g i)
  have h₁ (i) : orderedCount S 1 (u i) = u i := by
    have h := (single_range p _).mpr ⟨_, hg i, rfl⟩
    rw [hF] at h
    simpa only [orderedCount, Nat.cast_one, Sectors.fock] using h
  have hu (i) := orderedLow_of_count S (le_refl 1) (h₁ i)
  have h₀ (i) : orderedCount S 0 (u i) = 0 := by
    rw [← h₁ i, orderedCount_count, ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
  have he := fieldGroup_count_singletons S hF hu h₀ t
  rw [show (fun i => orderedCount S 1 (u i)) = u from funext h₁] at he
  exact he.symm.trans (fieldGroup_leading p S hF hu h₀ hg h₁ t)

include hF in
theorem fieldGroup_excess (hv : ∀ i, v i ∈ orderedLow S r)
    (h₀ : ∀ i, orderedCount S 0 (v i) = 0) (a : ℝ) :
    FieldExcess x n (fun t => a • (fieldGroup (x := x) S r v t -
      fieldGroup (x := x) S 1 (fun i => orderedCount S 1 (v i)) t)) := by
  simp_rw [← fieldGroup_count_singletons S hF hv h₀]
  apply fieldPhase_excess S hF (N := r*n) _ (fun k hk t => fieldGroup_low S hF r hv h₀ t k hk)
  · intro k _
    simpa only [fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_phase S hF hv (fun i => (field_count_wave S hF 0).mp (h₀ i)) Finset.univ k
  · intro t
    simpa only [fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_low S r (fun i => fieldFlight x t (v i)) Finset.univ

include hF in
theorem FieldProductApprox.excess {u : Fin n → x.H.E} {b : ℝ → x.H.E} {out : Bool}
    (h : FieldProductApprox (x := x) S out u b)
    {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i))
    (hm : ∀ i, orderedCount S 1 (u i) = p.single (g i)) :
    FieldApproximation x (FieldExcess x n) out (fun t =>
      (Real.sqrt (n.factorial : ℝ))⁻¹ • b t - x.F.free t (p.inject n (invariant c (productLabel g)))) := by
  intro ε hε
  let a := Real.sqrt (n.factorial : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  let η := a*ε/2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hclose⟩ := fieldGroup_uniform S 1 (fun i => p.single (g i)) hη
  obtain ⟨r, v, hv, h₀, h₁, h₂⟩ := h (min δ η) (lt_min hδ hη)
  have hsingle (i) : ‖orderedCount S 1 (v i) - p.single (g i)‖ ≤ δ := by
    rw [← hm i, ← map_sub]
    have hcontract : ‖orderedCount S 1 (v i - u i)‖ ≤ ‖v i - u i‖ :=
      (fromSpectral (ShellObservable.number.spectral S)).toEvents.contract
        (measurableSet_singleton _) _
    exact hcontract.trans ((h₁ i).trans (min_le_left _ _))
  refine ⟨_, fieldGroup_excess S hF hv h₀ a⁻¹, ?_⟩
  filter_upwards [h₂] with t ht
  let F := x.F.free t (p.inject n (invariant c (productLabel g)))
  let W := fieldGroup (x := x) S r v t
  let L := fieldGroup (x := x) S 1 (fun i => orderedCount S 1 (v i)) t
  have hL : ‖L - a • F‖ ≤ η := by
    have hc := hclose _ hsingle t
    rw [fieldGroup_singletons p S hF hg] at hc
    exact hc
  have hW : ‖b t - W‖ ≤ η := (norm_sub_rev _ _).le.trans (ht.trans (min_le_right _ _))
  change ‖a⁻¹ • b t - F - a⁻¹ • (W-L)‖ ≤ ε
  rw [show a⁻¹ • b t - F - a⁻¹ • (W-L) =
    a⁻¹ • ((b t-W)+(L-a • F)) by
      simp only [smul_add, smul_sub, inv_smul_smul₀ ha.ne']; abel,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_le_iff₀ ha]
  exact (norm_add_le _ _).trans ((add_le_add hW hL).trans_eq (add_halves _))

end QG.Scalar.Scattering
