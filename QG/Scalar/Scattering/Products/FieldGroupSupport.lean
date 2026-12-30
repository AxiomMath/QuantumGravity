import QG.Scalar.Scattering.DatedPackets.FieldJoinSupport
import QG.Scalar.Scattering.Products.FieldGroupAction

/-! The energy and colour-tail cutoffs of a finite group can be imposed
on its factors and removed by approximation at a fixed occupation bound. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields

open private fieldProductList from QG.Scalar.Scattering.Products.FieldProduct
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower
open private fieldJoinSupport_fixed_iff fieldJoinSupport_energy_wave
  fieldJoinSupport_colourClear fieldJoinSupport_colour_wave from QG.Scalar.Scattering.DatedPackets.FieldJoinSupport

variable {c : Constants} {x : Realized c} (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar) {n : ℕ}

private theorem fieldGroupSupport_vac (P : Op x.H) (A : ∀ q, Shell q → Prop)
    (hP : ∀ q v, ∀ᵐ k ∂volume, S.wave q (P v) k = if A q k then S.wave q v k else 0)
    (hA : ∀ k : Shell 0, A 0 k) : P S.vac = S.vac := by
  apply (fieldJoinSupport_fixed_iff S P A hP S.vac).mpr
  intro q
  by_cases hq : q = 0
  · subst q
    exact .of_forall fun k hk => (hk (hA k)).elim
  · exact (vacuum_positive (S.fock c.hbar) hq).mono fun _ hk _ => hk

include hF in
/-- Spatially dating and joining the factors adds their free-energy ceilings. -/
theorem fieldGroup_energy_fixed (r : ℕ) (v : Fin n → x.H.E) (t : ℝ) {D : ℝ}
    (hv : ∀ i, x.F.energy.P (Iic D) (v i) = v i) :
    x.F.energy.P (Iic ((n : ℝ)*D)) (fieldGroup (x := x) S r v t) =
      fieldGroup (x := x) S r v t := by
  let w : Fin n → x.H.E := fun i => fieldFlight x t (v i)
  have hList (L : List (Fin n)) :
      x.F.energy.P (Iic ((L.length : ℝ)*D)) (fieldProductList S r w L) =
        fieldProductList S r w L := by
    induction L with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, zero_mul, fieldProductList]
      refine fieldGroupSupport_vac S _ (fun _ k => (freeTotal c.hbar k).1 ≤ 0)
        (fieldJoinSupport_energy_wave S hF 0) fun k => ?_
      simp only [freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty, le_refl]
    | cons i L ih =>
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, fieldProductList]
      exact fieldJoin_energy_fixed S hF _ _ ih (fieldFlight_energy_fixed S hF t (hv i))
  simpa only [fieldGroup, fieldProduct, Finset.length_sort, Finset.card_univ, Fintype.card_fin, w]
    using hList ((Finset.univ : Finset (Fin n)).sort (· ≤ ·))

include hF in
/-- A common colour-tail vacuum on the factors survives dating and joining
at every spatial flight date. -/
theorem fieldGroup_colourTailVacuum_fixed (d : ℕ) (J : ℕ → ℝ) (colour M r : ℕ)
    (v : Fin n → x.H.E) (t : ℝ)
    (hv : ∀ i, wickVertexDyadic_colourTailVacuum S d J colour M (v i) = v i) :
    wickVertexDyadic_colourTailVacuum S d J colour M (fieldGroup (x := x) S r v t) =
      fieldGroup (x := x) S r v t := by
  let w : Fin n → x.H.E := fun i => fieldFlight x t (v i)
  have hList (L : List (Fin n)) :
      wickVertexDyadic_colourTailVacuum S d J colour M (fieldProductList S r w L) =
        fieldProductList S r w L := by
    induction L with
    | nil =>
      exact fieldGroupSupport_vac S _ (fieldJoinSupport_colourClear d J colour M)
        (fieldJoinSupport_colour_wave S d J colour M) fun _ i => Fin.elim0 i
    | cons i L ih =>
      exact fieldJoin_colourTailVacuum_fixed S d J colour M _ _ ih
        (fieldFlight_colourTailVacuum_fixed S hF d J colour M t (hv i))
  exact hList ((Finset.univ : Finset (Fin n)).sort (· ≤ ·))

private theorem fieldGroupSupport_count_comm (P : Op x.H) (A : ∀ q, Shell q → Prop)
    (hP : ∀ q v, ∀ᵐ k ∂volume, S.wave q (P v) k = if A q k then S.wave q v k else 0)
    (m : ℕ) (v : x.H.E) : orderedCount S m (P v) = P (orderedCount S m v) := by
  apply S.ext
  intro q
  filter_upwards [orderedCount_wave S m q (P v), orderedCount_wave S m q v,
    hP q (orderedCount S m v), hP q v] with k hq hq' hp hp'
  rw [hq, hp, hp', hq']
  split_ifs <;> rfl

private theorem fieldGroupSupport_of_clips (out : Bool) (V : Unitary x.H x.H)
    (P : ℕ → Op x.H)
    (hIdem : ∀ j u, P j (P j u) = P j u)
    (hComm : ∀ j k u, orderedCount S k (P j u) = P j (orderedCount S k u))
    (hConv : ∀ u, Tendsto (fun j => P j u) atTop (𝓝 u))
    (hClip : ∀ j r (w : Fin n → x.H.E),
      (∀ i, w i ∈ orderedLow S r) → (∀ i, orderedCount S 0 (w i) = 0) →
      (∀ i, P j (w i) = w i) →
      FieldProductApprox (x := x) S out (fun i => V (w i))
        (fun t => V (fieldGroup (x := x) S r w t))) :
    FieldGroupAction (x := x) S n out V := by
  intro r v hv hZero
  apply FieldProductApprox.close
  intro ε hε
  obtain ⟨δ, hδ, hUniform⟩ := fieldGroup_uniform (x := x) S r v hε
  have hNear : ∀ᶠ j in atTop, ∀ i : Fin n, ‖P j (v i) - v i‖ < min δ ε := by
    apply eventually_all.mpr
    intro i
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hConv (v i))) (min δ ε)
      (lt_min hδ hε)
  obtain ⟨j, hj⟩ := hNear.exists
  let w : Fin n → x.H.E := fun i => P j (v i)
  have hw (i : Fin n) : w i ∈ orderedLow S r := by
    intro k hk
    change orderedCount S k (P j (v i)) = 0
    rw [hComm, hv i k hk, map_zero]
  have hZeroW (i : Fin n) : orderedCount S 0 (w i) = 0 := by
    change orderedCount S 0 (P j (v i)) = 0
    rw [hComm, hZero, map_zero]
  refine ⟨_, _, hClip j r w hw hZeroW (fun i => hIdem j (v i)), fun i => ?_, ?_⟩
  · rw [← map_sub, V.norm_map]
    exact (hj i).le.trans (min_le_right _ _)
  · refine .of_forall fun t => ?_
    rw [← map_sub, V.norm_map]
    exact hUniform w (fun i => (hj i).le.trans (min_le_left _ _)) t

include hF in
/-- If each colour prefix acts on finite groups and agrees with the full
unitary on its colour-tail vacuum, the full unitary acts on finite groups. -/
theorem fieldGroupAction_of_colourTailVacuum (n : ℕ) (out : Bool)
    (d : ℕ) (J : ℕ → ℝ) (colour : ℕ)
    (V : Unitary x.H x.H) (W : ℕ → Unitary x.H x.H)
    (hAgree : ∀ M u, wickVertexDyadic_colourTailVacuum S d J colour M u = u →
      V u = W M u)
    (hW : ∀ M, FieldGroupAction (x := x) S n out (W M)) :
    FieldGroupAction (x := x) S n out V := by
  let P := wickVertexDyadic_colourTailVacuum S d J colour
  refine fieldGroupSupport_of_clips S out V P ?_ ?_
    (wickVertexDyadic_colourTailVacuum_tendsto S d J colour) ?_
  · intro M u
    exact DFunLike.congr_fun
      (wickVertexDyadic_colourTailVacuum_absorb S d J colour (le_refl M)).1 u
  · intro M k u
    exact fieldGroupSupport_count_comm S (P M) (fieldJoinSupport_colourClear d J colour M)
      (fieldJoinSupport_colour_wave S d J colour M) k u
  · intro M r w hw hz hFixed
    have h₁ : (fun i => V (w i)) = fun i => W M (w i) :=
      funext fun i => hAgree M (w i) (hFixed i)
    have h₂ : (fun t => V (fieldGroup (x := x) S r w t)) =
        fun t => W M (fieldGroup (x := x) S r w t) :=
      funext fun t => hAgree M _ (fieldGroup_colourTailVacuum_fixed S hF d J colour M r w t hFixed)
    rw [h₁, h₂]
    exact hW M r w hw hz

include hF in
/-- Exhausting energy clips extend a single unitary's action from clipped
finite tuples to all finite tuples at the same physical count bound. -/
theorem fieldGroupAction_of_energyClips (n : ℕ) (out : Bool)
    (V : Unitary x.H x.H) (D : ℕ → ℝ)
    (hConv : ∀ u : x.H.E, Tendsto (fun j => x.F.energy.P (Iic (D j)) u) atTop (𝓝 u))
    (hClip : ∀ j r (w : Fin n → x.H.E),
      (∀ i, w i ∈ orderedLow S r) → (∀ i, orderedCount S 0 (w i) = 0) →
      (∀ i, x.F.energy.P (Iic (D j)) (w i) = w i) →
      FieldProductApprox (x := x) S out (fun i => V (w i))
        (fun t => V (fieldGroup (x := x) S r w t))) :
    FieldGroupAction (x := x) S n out V := by
  let P (j : ℕ) := x.F.energy.P (Iic (D j))
  refine fieldGroupSupport_of_clips S out V P ?_ ?_ hConv hClip
  · intro j u
    change (x.F.energy.P (Iic (D j)) * x.F.energy.P (Iic (D j))) u = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  · intro j k u
    exact fieldGroupSupport_count_comm S (P j) (fun _ k => (freeTotal c.hbar k).1 ≤ D j)
      (fieldJoinSupport_energy_wave S hF (D j)) k u

end QG.Scalar.Scattering
