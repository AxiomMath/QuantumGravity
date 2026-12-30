import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedPlacement
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer

/-! The surviving strict history on the literal angular input is
the ordinary body Born mass at the same visit. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace (UpperLevel upperTree)
open private Y from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixStep
open private partnerLoad from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixLoad
open private prefixCoefficient from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private State prefixState loadState strictPrefixColumn from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixTree
open private separatedPrefix prefixCoefficient_eq_zero_of_overlap separatedPrefix_inner_ne
    same_label_prefix_gram diff_label_prefix_gram partnerLoad_orthogonal partnerLoad_inner_same
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixGram
open private strictUpperOp strictUpperOp_apply jointInitial vacuumState vacuumState_load
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer
open private rootRecord rootRecord_norm_sq from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private norm_sum_sq_of_orthogonal from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
  {initial : ℕ} (root : UpperLevel (d := d) initial)

include K in
private theorem strictPrefixColumn_eq_zero_of_overlap
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n)
    (hp : ¬ separatedPrefix A (P := P) root n p) :
    strictPrefixColumn G A (P := P) E decay root u z n p = 0 := by
  unfold strictPrefixColumn
  rw [prefixCoefficient_eq_zero_of_overlap G A K E root z n p hp]
  simp [partnerLoad]

include K in
private theorem strictPrefixColumn_inner_ne
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z t : Fin (dimension d root.val) → ℂ) (n : ℕ) (p q : (upperTree A root).Node n)
    (hpq : p ≠ q ∨ u.label ≠ v.label) :
    ⟪strictPrefixColumn G A (P := P) E decay root u z n p,
      strictPrefixColumn G A (P := P) E decay root v t n q⟫_ℂ = 0 := by
  by_cases hp : separatedPrefix A (P := P) root n p
  · by_cases hq : separatedPrefix A (P := P) root n q
    · unfold strictPrefixColumn
      apply partnerLoad_orthogonal
      rcases hpq with hpq | huv
      · right
        rw [((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map]
        exact separatedPrefix_inner_ne G A E decay root u v n p q hpq hp hq
      · by_cases he : p = q
        · subst q
          apply (diff_label_prefix_gram G A E decay root u v huv n p hp).imp id
          intro h
          rw [((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map]
          exact h
        · right
          rw [((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map]
          exact separatedPrefix_inner_ne G A E decay root u v n p q he hp hq
    · rw [strictPrefixColumn_eq_zero_of_overlap G A K E decay root v t n q hq, inner_zero_right]
  · rw [strictPrefixColumn_eq_zero_of_overlap G A K E decay root u z n p hp, inner_zero_left]

include K in
private theorem strictPrefixColumn_inner_same
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val) (huv : u.label = v.label)
    (z t : Fin (dimension d root.val) → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    ⟪strictPrefixColumn G A (P := P) E decay root u z n p,
      strictPrefixColumn G A (P := P) E decay root v t n p⟫_ℂ =
      (∑ i, conj (prefixCoefficient A root (F := F) G E z n p i) *
        prefixCoefficient A root (F := F) G E t n p i) * ⟪u.remainder,v.remainder⟫_ℂ := by
  by_cases hp : separatedPrefix A (P := P) root n p
  · let r := prefixState G A (P := P) E decay root u n p
    let w := prefixState G A (P := P) E decay root v n p
    have h := same_label_prefix_gram G A E decay root u v huv n p hp
    change r.label = w.label ∧ ⟪r.remainder,w.remainder⟫_ℂ = _ at h
    change ⟪partnerLoad _ r.label _ ((Y G A E decay).slot.V PartnerWalk.vacuumWord r.remainder),
      partnerLoad _ w.label _ ((Y G A E decay).slot.V PartnerWalk.vacuumWord w.remainder)⟫_ℂ = _
    rw [← h.1, partnerLoad_inner_same _ _ r.legal,
      ((Y G A E decay).slot.V PartnerWalk.vacuumWord).inner_map_map, h.2]
  · rw [strictPrefixColumn_eq_zero_of_overlap G A K E decay root u z n p hp, inner_zero_left]
    simp [prefixCoefficient_eq_zero_of_overlap G A K E root z n p hp]

/-- The same surviving strict prefixes give the full augmented Gram,
including the partner carried across the first threshold crossing. -/
theorem strictUpper_prefix_gram
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u v : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z t : Fin (dimension d root.val) → ℂ) (n : ℕ) :
    ⟪strictUpper G A K E hmargin decay (loadState G A E decay z u) n,
      strictUpper G A K E hmargin decay (loadState G A E decay t v) n⟫_ℂ =
      if u.label = v.label then
        ∑ p : (upperTree A root).Node n,
          (∑ i, conj (prefixCoefficient A root (F := F) G E z n p i) *
            prefixCoefficient A root (F := F) G E t n p i) * ⟪u.remainder,v.remainder⟫_ℂ
      else 0 := by
  rw [strictUpper_prefix_sum G A K E hmargin decay root hsep u z n,
    strictUpper_prefix_sum G A K E hmargin decay root hsep v t n, inner_sum]
  simp only [sum_inner]
  by_cases h : u.label = v.label
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single q]
    · exact strictPrefixColumn_inner_same G A K E decay root u v h z t n q
    · intro p _ hpq
      exact strictPrefixColumn_inner_ne G A K E decay root u v z t n p q (Or.inl hpq)
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun p _ => strictPrefixColumn_inner_ne G A K E decay root u v z t n p q (Or.inr h)

/-- On the original coherent entrance the remaining strict mass is
the sum of the ordinary prefix Born weights, with its exact partner
coefficients. Every branch uses the same visit `n`. -/
theorem jointInitial_strictUpper_norm_sq
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    (z : D.Index → Fin (dimension d root.val) → ℂ) (n : ℕ) :
    ‖strictUpper G A K E hmargin decay (jointInitial (x := x) root z) n‖ ^ 2 =
      ∑ a : D.Index, ∑ p : (upperTree A root).Node n,
        ∑ i, ‖prefixCoefficient A root (F := F) G E (z a) n p i‖ ^ 2 := by
  rw [← strictUpperOp_apply, jointInitial, map_sum]
  let L := strictUpperOp G A K E hmargin decay n
  change ‖∑ a : D.Index, L (partnerLoad root.val (some a) (z a) x.o)‖ ^ 2 = _
  rw [norm_sum_sq_of_orthogonal]
  · apply Finset.sum_congr rfl
    intro a _
    rw [← vacuumState_load G A E decay root hroot (z a) a]
    let v := vacuumState (x := x) (H := H) G A E decay root hroot a
    change ‖strictUpperOp G A K E hmargin decay n (loadState G A E decay (z a) v)‖ ^ 2 = _
    rw [strictUpperOp_apply]
    have h := congrArg Complex.re (strictUpper_prefix_gram G A K E hmargin decay root hsep v v (z a) (z a) n)
    have hv : ‖v.remainder‖ ^ 2 = 1 := rootRecord_norm_sq x H G
    have hv' := (sq_eq_sq₀ (norm_nonneg v.remainder) zero_le_one).mp (by simpa using hv)
    have hself : ⟪v.remainder,v.remainder⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv']
      norm_num
    rw [ite_eq_left rfl, hself] at h
    refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (h.trans ?_)
    simp only [mul_one, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro a b hab
    change ⟪strictUpperOp G A K E hmargin decay n (partnerLoad root.val (some a) (z a) x.o),
      strictUpperOp G A K E hmargin decay n (partnerLoad root.val (some b) (z b) x.o)⟫_ℂ = 0
    rw [← vacuumState_load G A E decay root hroot (z a) a,
      ← vacuumState_load G A E decay root hroot (z b) b, strictUpperOp_apply, strictUpperOp_apply,
      strictUpper_prefix_gram G A K E hmargin decay root hsep]
    exact ite_eq_right (fun he => hab (Option.some.inj he))

end QG.Scalar.Microscopic.StationaryExterior
