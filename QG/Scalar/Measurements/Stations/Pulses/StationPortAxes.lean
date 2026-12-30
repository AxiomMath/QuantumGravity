import QG.Scalar.Measurements.Stations.Pulses.StationPulseCounts
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns
import QG.Scalar.Measurements.Stations.Pulses.StationMomentActions

/-! Strong finite-slice port actions and their weak number-column tests. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false

variable {H K Y Z : Hilbert} {ι κ Key : Type} [Fintype ι]

/-- The port action agrees on all sufficiently large input slices of each vector. -/
def StationPortAxes (T : Columns H (StationNumberLabel κ Key)) (J : Split H K Y) (I : Finset κ)
    (E : Submodule ℂ Z.E) (R : AxisIndex ι → Module.End ℂ Z.E)
    (V : Unitary Z Y) (P : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ) : Prop :=
  ∀ u ∈ E, ∀ j : AxisIndex ↥I, ∃ m, ∀ n ≥ m,
    J.left.pull (stationColumnProjection T {l | l.1 j.1.val ≤ n}) (V u) = V u ∧
    J.left.pull (stationBoundedQuadrature T n (j.1.val,j.2)) (V u) =
      V (stationMomentAxis R (P.col j) u)

private def stationPortAxes_ladder (T : Columns H (StationNumberLabel κ Key))
    (i : κ) (s : Bool) (n : κ → ℕ) (y : Key → Bool) (a : T.rem.E) : H.E :=
  stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1),y) a +
    stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1),y) a

private theorem stationPortAxes_bounded_apply (T : Columns H (StationNumberLabel κ Key))
    (i : κ) (s : Bool) (n : κ → ℕ) (y : Key → Bool) (a : T.rem.E)
    {cap : ℕ} (hcap : n i ≤ cap) :
    stationBoundedQuadrature T cap (i,s) (T.V (n,y) a) = stationPortAxes_ladder T i s n y a := by
  rw [stationBoundedQuadrature_apply, ite_eq_left hcap]
  cases s <;> simp [stationPortAxes_ladder, stationMomentStep, ← Complex.coe_smul,
    smul_smul, sub_eq_add_neg]

private theorem stationPortAxes_ladder_pair (T : Columns H (StationNumberLabel κ Key))
    (i : κ) (s : Bool) (n m : κ → ℕ) (y z : Key → Bool) (a b : T.rem.E) :
    ⟪stationPortAxes_ladder T i s n y a,T.V (m,z) b⟫_ℂ =
      ⟪T.V (n,y) a,stationPortAxes_ladder T i s m z b⟫_ℂ := by
  by_cases hy : y = z
  · subst z
    let C (q : κ → ℕ) := T.V (q,y)
    have hOrth (p q : κ → ℕ) (hpq : p ≠ q) (v w : T.rem.E) : ⟪C p v,C q w⟫_ℂ = 0 :=
      T.orthogonal _ _ (fun h => hpq (congrArg Prod.fst h)) _ _
    obtain ⟨S,hS,hSym⟩ := stationMomentActions C hOrth
    have hMem (q : κ → ℕ) (v : T.rem.E) : C q v ∈ stationMomentCore (fun k => C k) :=
      Submodule.subset_span ⟨(q,v),rfl⟩
    have hp := (hSym (i,s) (C n a) (hMem n a)).2 (C m b) (hMem m b)
    rw [hS i s n a, hS i s m b] at hp
    exact hp
  · have hOrth (p q : κ → ℕ) : ⟪T.V (p,y) a,T.V (q,z) b⟫_ℂ = 0 :=
      T.orthogonal _ _ (fun h => hy (congrArg Prod.snd h)) _ _
    simp only [stationPortAxes_ladder, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hOrth, mul_zero, add_zero]

/-- The bounded quadrature can be moved across a pairing when both input
columns lie in the occupation slice. -/
private theorem stationPortAxes_cut_adjoint (T : Columns H (StationNumberLabel κ Key))
    (i : κ) (s : Bool) (n : κ → ℕ) (y : Key → Bool) (a : T.rem.E)
    {cap : ℕ} (hcap : n i ≤ cap) :
    let A := stationColumnProjection T {l | l.1 i ≤ cap}
    let B := stationBoundedQuadrature T cap (i,s)
    A.adjoint (B.adjoint (T.V (n,y) a)) = A.adjoint (B (T.V (n,y) a)) := by
  intro A B
  apply eqByTotal (stationColumns_total T)
  rintro ⟨⟨m,z⟩,b⟩
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hA : A (T.V (m,z) b) = if m i ≤ cap then T.V (m,z) b else 0 := by
    dsimp only [A]
    rw [stationColumnProjection_apply]
    by_cases hm : m i ≤ cap <;> simp [hm]
  rw [hA]
  split_ifs with hm
  · change ⟪stationBoundedQuadrature T cap (i,s) (T.V (m,z) b),T.V (n,y) a⟫_ℂ =
      ⟪T.V (m,z) b,stationBoundedQuadrature T cap (i,s) (T.V (n,y) a)⟫_ℂ
    rw [stationPortAxes_bounded_apply T i s m z b hm, stationPortAxes_bounded_apply T i s n y a hcap]
    exact stationPortAxes_ladder_pair T i s m n z y b a
  · rw [map_zero, inner_zero_left, inner_zero_left]

variable {T : Columns H (StationNumberLabel κ Key)} {J : Split H K Y} {I : Finset κ}
  {E : Submodule ℂ Z.E} {R : AxisIndex ι → Module.End ℂ Z.E}
  {V : Unitary Z Y} {P : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ}

theorem StationPortAxes.move (h : StationPortAxes T J I E R V P) (U : Unitary Y Y)
    (hA : ∀ n i, i ∈ I → Commute (unitaryOp U)
      (J.left.pull (stationColumnProjection T {l | l.1 i ≤ n})))
    (hB : ∀ n (j : AxisIndex κ), j.1 ∈ I → Commute (unitaryOp U)
      (J.left.pull (stationBoundedQuadrature T n j))) :
    StationPortAxes T J I E R (V.trans U) P := by
  intro u hu j
  obtain ⟨m,hm⟩ := h u hu j
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨ha,hb⟩ := hm n hn
  exact ⟨(DFunLike.congr_fun (hA n j.1.val j.1.property).eq (V u)).symm.trans (congrArg U ha),
    (DFunLike.congr_fun (hB n (j.1.val,j.2) j.1.property).eq (V u)).symm.trans (congrArg U hb)⟩

theorem StationPortAxes.weak (h : StationPortAxes T J I E R V P) :
    StationCountAxes T J I E R V P := by
  intro u hu j s n y a b
  obtain ⟨m,hm⟩ := h u hu (j,s)
  let cap := max m (n j.val)
  have hn : n j.val ≤ cap := le_max_right _ _
  obtain ⟨hFixed,hAct⟩ := hm cap (le_max_left _ _)
  let z := J.pair (T.V (n,y) a) b
  let A := J.left.pull (stationColumnProjection T {l | l.1 j.val ≤ cap})
  let B := J.left.pull (stationBoundedQuadrature T cap (j.val,s))
  have hLeft : A.adjoint (B.adjoint z) = A.adjoint (B z) := by
    simp only [A, B, z, ← pullAdjoint, J.first]
    exact congrArg (fun v => J.pair v b) (stationPortAxes_cut_adjoint T j.val s n y a hn)
  have hLadder : B z =
      stationMomentStep s (n j.val) true • J.pair (T.V (changeNumber n j.val (n j.val+1),y) a) b +
      stationMomentStep s (n j.val) false • J.pair (T.V (changeNumber n j.val (n j.val-1),y) a) b := by
    dsimp only [B,z]
    rw [J.first, stationPortAxes_bounded_apply T j.val s n y a hn]
    change pairWith J b _ = _
    rw [stationPortAxes_ladder, map_add, map_smul, map_smul]
    rfl
  change A (V u) = V u at hFixed
  change B (V u) = V (stationMomentAxis R (P.col (j,s)) u) at hAct
  calc
    _ = ⟪B z,V u⟫_ℂ := by rw [hLadder]
    _ = ⟪A.adjoint (B z),V u⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left, hFixed]
    _ = ⟪A.adjoint (B.adjoint z),V u⟫_ℂ := by rw [hLeft]
    _ = _ := by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hFixed, hAct]

end QG.Scalar.Measurements.Stations
