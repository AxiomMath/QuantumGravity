import QG.Scalar.Laboratory.Newton.Probes.NewtonHitExpansion

/-! The ordered occupation cut removes the terms of degree at least sixteen. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.Scalar.Integration.RegisteredNearby

set_option autoImplicit false

/-- Along a direction in the selected mode span, the pure hit product has
coefficients independent of the complex parameter through degree fifteen
modulo the ordered occupation cut. -/
theorem newton_hit_power_mod_occupied {n d : ℕ} {e : Fin d → HitLeg} (he : Orthonormal ℂ e)
    (p q : HitLeg) (hp : p ∈ Submodule.span ℂ (Set.range e)) :
    ∃ f : Fin 16 → HitTuple n, ∀ z : ℂ,
      hitProduct (fun _ : Fin n => z • p + q) - ∑ j, z ^ j.val • f j ∈ hitOccupied e n := by
  let U := (Finset.univ : Finset (Fin n)).powerset
  let mixed (S : Finset (Fin n)) := hitProduct (fun i : Fin n => if i ∈ S then p else q)
  let coefficient (k : ℕ) := ∑ S ∈ U.filter (fun S => S.card = k), mixed S
  refine ⟨fun j => coefficient j.val, fun z => ?_⟩
  let term (S : Finset (Fin n)) := z ^ S.card • mixed S
  have hLow : (∑ j : Fin 16, z ^ j.val • coefficient j.val) =
      ∑ S ∈ U.filter (fun S => S.card < 16), term S := by
    calc
      _ = ∑ k ∈ Finset.range 16, z ^ k • coefficient k :=
        Fin.sum_univ_eq_sum_range (fun k => z ^ k • coefficient k) 16
      _ = ∑ k ∈ Finset.range 16, ∑ S ∈ U.filter (fun S => S.card = k), term S := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [coefficient]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        dsimp only [term]
        rw [(Finset.mem_filter.mp hS).2]
      _ = _ := by
        simpa only [Finset.mem_range] using
          Finset.sum_fiberwise_eq_sum_filter U (Finset.range 16) Finset.card term
  rw [newton_hit_product_expansion, hLow]
  change (∑ S ∈ U, term S) - (∑ S ∈ U.filter (fun S => S.card < 16), term S) ∈
    hitOccupied e n
  rw [← Finset.sum_filter_add_sum_filter_not U (fun S => S.card < 16) term, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
  obtain ⟨A, hAS, hA⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt (Finset.mem_filter.mp hS).2)
  apply hitOccupied_product he _ A hA
  intro i hi
  simpa only [ite_eq_left (hAS hi)] using hp

end QG.Scalar.Laboratory
