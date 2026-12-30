import QG.Scalar.Measurements.Stations.Writing.StationNumberLocal
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor

/-! Identify an embedded number observer inside a larger selected receiver list. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false

private theorem stationPortRest_eq {N : ℕ} {k : Scale N} {ρ : Type} {A : Layout k}
    (e : ρ ↪ A.Ports) (a b : A.Ports → ℕ) (z w : A.Keys → Bool) :
    (stationPortIndex A e (a,z)).2 = (stationPortIndex A e (b,w)).2 ↔
      z = w ∧ ∀ j, j ∉ Set.range e → a j = b j := by
  change ((fun j : {j : A.Ports // j ∉ Set.range e} => a j.val), z) =
      ((fun j : {j : A.Ports // j ∉ Set.range e} => b j.val), w) ↔ _
  rw [Prod.ext_iff]
  exact ⟨fun ⟨h, hz⟩ => ⟨hz, fun j hj => congrFun h ⟨j, hj⟩⟩,
    fun ⟨hz, h⟩ => ⟨funext fun j => h j.val j.property, hz⟩⟩

private theorem stationPortRest_trans {N : ℕ} {k : Scale N} {ρ σ : Type} {A : Layout k}
    (e : ρ ↪ A.Ports) (g : σ ↪ ρ) (a b : A.Ports → ℕ) (z w : A.Keys → Bool) :
    ((stationPortIndex A e (a,z)).2 = (stationPortIndex A e (b,w)).2 ∧
      (∀ j, j ∉ Set.range g → a (e j) = b (e j))) ↔
      (stationPortIndex A (g.trans e) (a,z)).2 = (stationPortIndex A (g.trans e) (b,w)).2 := by
  rw [stationPortRest_eq, stationPortRest_eq]
  constructor
  · rintro ⟨⟨hz, he⟩, hg⟩
    refine ⟨hz, fun j hj => ?_⟩
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      exact hg i (fun ⟨s, hs⟩ => hj ⟨s, congrArg e hs⟩)
    · exact he j h
  · rintro ⟨hz, h⟩
    refine ⟨⟨hz, fun j hj => h j ?_⟩, fun i hi => h (e i) ?_⟩
    · rintro ⟨s, hs⟩
      exact hj ⟨g s, hs⟩
    · rintro ⟨s, hs⟩
      exact hi ⟨s, e.injective hs⟩

private theorem stationPortFactor_entry {H : Hilbert} {α σ τ : Type}
    [Countable α] [Countable σ] [Countable τ]
    (T : Columns H α) {E : α ≃ σ × τ} (F : StationColumnFactor T E)
    (Y : Op (StationCountRegister σ)) (a b : α) (u v : T.rem.E) :
    ⟪T.V a u, F.split.left.pull Y (T.V b v)⟫_ℂ =
      ⟪stationCountBasis _ (E a).1, Y (stationCountBasis _ (E b).1)⟫_ℂ *
        ((if (E a).2 = (E b).2 then 1 else 0) * ⟪u,v⟫_ℂ) := by
  rw [← F.column a u, ← F.column b v, F.split.first, F.split.inner, F.restSplit.inner,
    stationBasis_inner]

private theorem stationPortInside_entry_mul (p q : Prop) (x z : ℂ)
    (dp : Decidable p) (dq : Decidable q) (dpq : Decidable (p ∧ q)) :
    (@ite ℂ q dq x 0) * ((@ite ℂ p dp 1 0) * z) =
      x * ((@ite ℂ (p ∧ q) dpq 1 0) * z) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem stationPortInside {N : ℕ} {k : Scale N} {ρ σ : Type} [Fintype ρ] [Fintype σ]
    {A : Layout k} {H : Hilbert} (T : Columns H (RegisterIndex A))
    (e : ρ ↪ A.Ports) (g : σ ↪ ρ)
    (F : StationColumnFactor T (stationPortIndex A e))
    (G : StationColumnFactor T (stationPortIndex A (g.trans e)))
    (Y : Op (StationCountRegister (ρ → ℕ)))
    (X : Op (StationCountRegister (σ → ℕ)))
    (hJ : ∀ a b : ρ → ℕ, ⟪stationCountBasis _ a, Y (stationCountBasis _ b)⟫_ℂ =
      if (∀ j, j ∉ Set.range g → a j = b j) then
        ⟪stationCountBasis _ (a ∘ g), X (stationCountBasis _ (b ∘ g))⟫_ℂ else 0) :
    F.split.left.pull Y = G.split.left.pull X := by
  apply onTotal (stationColumns_total T)
  rintro ⟨⟨b,w⟩,v⟩
  apply eqByTotal (stationColumns_total T)
  rintro ⟨⟨a,z⟩,u⟩
  change ⟪T.V (a,z) u, F.split.left.pull Y (T.V (b,w) v)⟫_ℂ =
    ⟪T.V (a,z) u, G.split.left.pull X (T.V (b,w) v)⟫_ℂ
  rw [stationPortFactor_entry T F, stationPortFactor_entry T G]
  have hSelected (d : A.Ports → ℕ) (t : A.Keys → Bool) :
      (stationPortIndex A e (d,t)).1 = d ∘ e := rfl
  have hSelectedInside (d : A.Ports → ℕ) (t : A.Keys → Bool) :
      (stationPortIndex A (g.trans e) (d,t)).1 = (d ∘ e) ∘ g := rfl
  rw [hSelected a z, hSelected b w, hSelectedInside a z, hSelectedInside b w,
    hJ (a ∘ e) (b ∘ e), ← stationPortRest_trans e g a b z w]
  exact stationPortInside_entry_mul _ _ _ _ _ _ _

end QG.Scalar.Measurements.Stations
