import QG.Scalar.Measurements.Stations.Readout.StationSharpMean

/-! Bounded slices and number shifts on the original equipment columns. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {H : Hilbert} {α β : Type}

private def stationColumnSynthesis (R : Columns H α) (s : β → α)
    (hs : Function.Injective s) : lp (fun _ : β => R.rem.E) 2 →ₗᵢ[ℂ] H.E :=
  (show OrthogonalFamily ℂ (fun _ : β => R.rem.E) (fun i => R.V (s i)) from
    fun _ _ h v u => R.orthogonal _ _ (fun e => h (hs e)) v u).linearIsometry

private theorem stationColumnSynthesis_single (R : Columns H α) (s : β → α)
    (hs : Function.Injective s) (i : β) (v : R.rem.E) :
    stationColumnSynthesis R s hs (@lp.single _ _ _ (Classical.decEq _) 2 i v) = R.V (s i) v := by
  simp only [stationColumnSynthesis, OrthogonalFamily.linearIsometry_apply_single]

set_option linter.style.haveILetI false in
private theorem stationColumnAnalysis_single (R : Columns H α) (p : α → Prop)
    (i : α) (v : R.rem.E) :
    (stationColumnSynthesis R (Subtype.val : Subtype p → α)
      Subtype.val_injective).toContinuousLinearMap.adjoint (R.V i v) =
        if h : p i then @lp.single _ _ _ (Classical.decEq _) 2 (⟨i,h⟩ : Subtype p) v else 0 := by
  letI : DecidableEq (Subtype p) := Classical.decEq _
  let A := (stationColumnSynthesis R (Subtype.val : Subtype p → α)
    Subtype.val_injective).toContinuousLinearMap
  let B : lp (fun _ : Subtype p => R.rem.E) 2 :=
    if h : p i then @lp.single _ _ _ (Classical.decEq _) 2 (⟨i,h⟩ : Subtype p) v else 0
  change A.adjoint (R.V i v) = B
  apply lp.ext
  funext j
  apply ext_inner_left ℂ
  intro u
  let G := fun _ : Subtype p => R.rem.E
  calc
    _ = ⟪@lp.single _ _ _ (Classical.decEq _) 2 j u, A.adjoint (R.V i v)⟫_ℂ := (lp.inner_single_left (G := G) j u (A.adjoint (R.V i v))).symm
    _ = ⟪R.V j.val u, R.V i v⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪stationColumnSynthesis R Subtype.val Subtype.val_injective
        (@lp.single _ _ _ (Classical.decEq _) 2 j u), R.V i v⟫_ℂ = _
      exact congrArg (fun z : H.E => ⟪z, R.V i v⟫_ℂ)
        (stationColumnSynthesis_single R Subtype.val Subtype.val_injective j u)
    _ = ⟪u, B j⟫_ℂ := by
      by_cases h : p i
      · dsimp only [B]
        rw [dite_eq_left h]
        by_cases hj : j = ⟨i,h⟩
        · subst j
          simp only [lp.single_apply_self, LinearIsometry.inner_map_map]
        · have hz : (@lp.single _ (fun _ : Subtype p => R.rem.E) _
              (Classical.decEq _) 2 ⟨i,h⟩ v) j = 0 :=
            @lp.single_apply_ne _ (fun _ : Subtype p => R.rem.E) _ (Classical.decEq _) 2 ⟨i,h⟩ v j hj
          rw [hz, inner_zero_right]
          exact R.orthogonal _ _ (fun e => hj (Subtype.ext e)) u v
      · dsimp only [B]
        rw [dite_eq_right h]
        change ⟪R.V j.val u, R.V i v⟫_ℂ = ⟪u, (0 : R.rem.E)⟫_ℂ
        rw [inner_zero_right]
        exact R.orthogonal j.val i (fun e => h (show p i from e ▸ j.property)) u v

private def stationColumnMove (R : Columns H α) (p : α → Prop)
    (s : Subtype p → α) (hs : Function.Injective s) : Op H :=
  (stationColumnSynthesis R s hs).toContinuousLinearMap.comp
    (stationColumnSynthesis R Subtype.val Subtype.val_injective).toContinuousLinearMap.adjoint

private theorem stationColumnMove_apply (R : Columns H α) (p : α → Prop)
    (s : Subtype p → α) (hs : Function.Injective s) (i : α) (v : R.rem.E) :
    stationColumnMove R p s hs (R.V i v) =
      if h : p i then R.V (s ⟨i,h⟩) v else 0 := by
  unfold stationColumnMove
  rw [ContinuousLinearMap.comp_apply, stationColumnAnalysis_single]
  split_ifs with h
  · change stationColumnSynthesis R s hs (@lp.single _ _ _ (Classical.decEq _) 2 ⟨i,h⟩ v) = _
    exact stationColumnSynthesis_single R s hs _ _
  · exact map_zero _

variable {ι Key : Type}

abbrev StationNumberLabel (ι Key : Type) := (ι → ℕ) × (Key → Bool)

private theorem stationChange_injective (i : ι) (n m : ℕ) :
    Function.Injective (fun a : {a : StationNumberLabel ι Key // a.1 i = n} =>
      (changeNumber a.val.1 i m, a.val.2)) := by
  intro a b h
  have h' : (changeNumber a.val.1 i m,a.val.2) = (changeNumber b.val.1 i m,b.val.2) := h
  have hy := @congrArg (StationNumberLabel ι Key) (Key → Bool) _ _ Prod.snd h'
  apply Subtype.ext
  refine Prod.ext (funext fun j => ?_) hy
  by_cases hj : j = i
  · subst j
    exact a.property.trans b.property.symm
  · simpa [changeNumber, Function.update_of_ne hj] using
      congrArg (fun z : StationNumberLabel ι Key => z.1 j) h'

/-- Replace a single selected coordinate from `n` by `m`, killing the other
source occupations and preserving all flags and all other numbers. -/
def stationNumberMove (R : Columns H (StationNumberLabel ι Key)) (i : ι) (n m : ℕ) : Op H :=
  stationColumnMove R (fun a => a.1 i = n) (fun a => (changeNumber a.val.1 i m,a.val.2))
    (stationChange_injective i n m)

theorem stationNumberMove_apply (R : Columns H (StationNumberLabel ι Key))
    (i : ι) (n m : ℕ) (a : ι → ℕ) (y : Key → Bool) (v : R.rem.E) :
    stationNumberMove R i n m (R.V (a,y) v) =
      if a i = n then R.V (changeNumber a i m,y) v else 0 := by
  rw [stationNumberMove, stationColumnMove_apply]
  split_ifs <;> rfl

/-- The two signed quadratures on the input occupations at most `cap`.
The raised output can lie at occupation `cap + 1`. -/
def stationBoundedQuadrature (R : Columns H (StationNumberLabel ι Key))
    (cap : ℕ) (j : AxisIndex ι) : Op H :=
  ∑ n ∈ Finset.range (cap+1),
    let up := Real.sqrt ((n : ℝ)+1) • stationNumberMove R j.1 n (n+1)
    let down := Real.sqrt (n : ℝ) • stationNumberMove R j.1 n (n-1)
    if j.2 then Complex.I • (up - down) else up + down

theorem stationBoundedQuadrature_apply (R : Columns H (StationNumberLabel ι Key))
    (cap : ℕ) (j : AxisIndex ι) (a : ι → ℕ) (y : Key → Bool) (v : R.rem.E) :
    stationBoundedQuadrature R cap j (R.V (a,y) v) =
      if a j.1 ≤ cap then
        let up := Real.sqrt ((a j.1 : ℝ)+1) • R.V (changeNumber a j.1 (a j.1+1),y) v
        let down := Real.sqrt (a j.1 : ℝ) • R.V (changeNumber a j.1 (a j.1-1),y) v
        if j.2 then Complex.I • (up-down) else up+down
      else 0 := by
  have h (n : ℕ) :
      (if j.2 then
        Complex.I • (Real.sqrt ((n : ℝ)+1) • stationNumberMove R j.1 n (n+1) -
          Real.sqrt (n : ℝ) • stationNumberMove R j.1 n (n-1))
      else Real.sqrt ((n : ℝ)+1) • stationNumberMove R j.1 n (n+1) +
          Real.sqrt (n : ℝ) • stationNumberMove R j.1 n (n-1)) (R.V (a,y) v) =
      if a j.1 = n then
        let up := Real.sqrt ((n : ℝ)+1) • R.V (changeNumber a j.1 (n+1),y) v
        let down := Real.sqrt (n : ℝ) • R.V (changeNumber a j.1 (n-1),y) v
        if j.2 then Complex.I • (up-down) else up+down
      else 0 := by
    by_cases hn : a j.1 = n <;> cases j.2 <;>
      simp [hn, smul_apply, stationNumberMove_apply]
  simp only [stationBoundedQuadrature, sum_apply, h, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

end QG.Scalar.Measurements.Stations
