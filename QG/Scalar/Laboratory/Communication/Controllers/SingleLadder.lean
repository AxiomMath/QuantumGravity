import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! One axis of a complete occupation decomposition determines a
single-mode ladder with a common multiplicity vector at every level. -/

noncomputable section
open Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Canonical.InstalledSupply

open private graph_inner from QG.Boson.Propagation
open private dialColumns_range_of_orthogonal from QG.Scalar.Laboratory.Dials.DialPacketAllocation
open private labGraph_unique labQuadratureQ labQuadratureP labQuadrature_raise
  labQuadrature_annihilate labQuadrature_factor_ne_zero from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator

variable {c : Constants} {x : Realized c} {ι : Type} {Q P : Spectrum x.H}

private theorem singleLadder_graphs (D : Columns x.H (ι → ℕ)) {i : ι}
    (hD : ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) Q P i)
    (b : ι → ℕ) (v : D.rem.E) (n : ℕ) :
    let f := fun k => D.V (changeNumber b i k) v
    let up := Real.sqrt ((n : ℝ) + 1) • f (n + 1)
    let down := Real.sqrt (n : ℝ) • f (n - 1)
    Graph Q.operator (f n) (labQuadratureQ up down) ∧
      Graph P.operator (f n) (labQuadratureP up down) := by
  simpa only [changeNumber, Function.update_self, Function.update_idem,
    labQuadratureQ, labQuadratureP, LinearIsometryEquiv.coe_refl, id_eq]
    using hD (changeNumber b i n) v

private theorem singleOccupation_eq_const (a : Fin 1 → ℕ) : (fun _ => a 0) = a :=
  funext fun j => congrArg a (Subsingleton.elim 0 j)

private theorem singleOccupation_change (b : Fin 1 → ℕ) (n : ℕ) :
    changeNumber b 0 n = fun _ => n := by
  rw [← singleOccupation_eq_const (changeNumber b 0 n)]
  simp only [changeNumber, Function.update_self]

/-- Matching both quadratures at one axis identifies each strand of the
original columns with the one-mode columns, with one vector for all levels. -/
theorem singleLadder_intertwine (D : Columns x.H (ι → ℕ)) (T : Columns x.H (Fin 1 → ℕ))
    {i : ι} (hD : ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) Q P i)
    (hT : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) Q P 0)
    (b : ι → ℕ) (v : D.rem.E) :
    ∃ u : T.rem.E, ∀ n : ℕ, D.V (changeNumber b i n) v = T.V (fun _ => n) u := by
  let f := fun n => D.V (changeNumber b i n) v
  let g := fun (u : T.rem.E) (n : ℕ) => T.V (fun _ => n) u
  have hF (n : ℕ) :
      let up := Real.sqrt ((n : ℝ) + 1) • f (n + 1)
      let down := Real.sqrt (n : ℝ) • f (n - 1)
      Graph Q.operator (f n) (labQuadratureQ up down) ∧
        Graph P.operator (f n) (labQuadratureP up down) :=
    singleLadder_graphs D hD b v n
  have hG (u : T.rem.E) (n : ℕ) :
      let up := Real.sqrt ((n : ℝ) + 1) • g u (n + 1)
      let down := Real.sqrt (n : ℝ) • g u (n - 1)
      Graph Q.operator (g u n) (labQuadratureQ up down) ∧
        Graph P.operator (g u n) (labQuadratureP up down) := by
    simpa only [g, singleOccupation_change] using singleLadder_graphs T hT 0 u n
  have hZero : f 0 ∈ range (T.V 0) := by
    apply dialColumns_range_of_orthogonal T
    intro a ha z
    have hpos : 0 < a 0 := Nat.pos_of_ne_zero (fun he => ha (by
      rw [← singleOccupation_eq_const a, he]
      rfl))
    let m := a 0 - 1
    let up := Real.sqrt ((m : ℝ) + 1) • g z (m + 1)
    let down := Real.sqrt (m : ℝ) • g z (m - 1)
    have hq : Graph Q.operator (g z m) (labQuadratureQ up down) := (hG z m).1
    have hp : Graph P.operator (g z m) (labQuadratureP up down) := (hG z m).2
    have hq₀ : Graph Q.operator (f 0) (labQuadratureQ (f 1) 0) := by
      simpa only [Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero, zero_smul]
        using (hF 0).1
    have hp₀ : Graph P.operator (f 0) (labQuadratureP (f 1) 0) := by
      simpa only [Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero, zero_smul]
        using (hF 0).2
    have he :
        ⟪labQuadratureQ up down - Complex.I • labQuadratureP up down, f 0⟫_ℂ =
          ⟪g z m, labQuadratureQ (f 1) 0 + Complex.I • labQuadratureP (f 1) 0⟫_ℂ := by
      rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
        inner_add_right, inner_smul_right, graph_inner Q hq hq₀, graph_inner P hp hp₀]
    rw [labQuadrature_annihilate, inner_zero_right, labQuadrature_raise,
      inner_smul_left, mul_eq_zero] at he
    have hUp := he.resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr labQuadrature_factor_ne_zero)
    change ⟪Real.sqrt ((m : ℝ) + 1) • g z (m + 1), f 0⟫_ℂ = 0 at hUp
    have hm : m + 1 = a 0 := Nat.sub_add_cancel hpos
    rw [hm, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, mul_eq_zero] at hUp
    simpa only [g, singleOccupation_eq_const a] using
      hUp.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  obtain ⟨u, hu⟩ := hZero
  refine ⟨u, fun n => ?_⟩
  change f n = g u n
  induction n with
  | zero => exact hu.symm
  | succ n ih =>
    have h := hF n
    dsimp only at h
    rw [ih] at h
    have he := congrArg₂ (fun y z : x.H.E => y - Complex.I • z)
      (labGraph_unique h.1 (hG u n).1) (labGraph_unique h.2 (hG u n).2)
    rw [labQuadrature_raise, labQuadrature_raise] at he
    have hUp := smul_right_injective x.H.E labQuadrature_factor_ne_zero he
    exact smul_right_injective x.H.E (show Real.sqrt ((n : ℝ) + 1) ≠ 0 by positivity) hUp

end QG.Scalar.Measurements.Laboratory
