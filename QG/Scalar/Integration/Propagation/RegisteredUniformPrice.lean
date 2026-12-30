import QG.Scalar.Laboratory.Communication.Controllers.JointComposition

/-! Choose the two laboratory prices once for all radial extensions
of a fixed fit. The late word and the laboratory exchange are allowed
to change their sublevel constants after the prices have been fixed. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Witness Boson QG.Scalar.Measurements.Laboratory
open Fields (rareReturn_incident_joint_of_marginal_graphs)
open private registered_jointWord from QG.Scalar.Laboratory.Communication.Controllers.JointComposition

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {ι : Type*} {c : Constants}

local notation "π₀" => completedSectors.fock c.hbar
local notation "E" => completedSectors.jointEnergy c.hbar 1

/-- Uniform marginal estimates suffice at the natural graph orders
used in the laboratory price. The family index can carry the entire
upper frame, including the projection and the boost annuli. -/
theorem uniform_joint_price (U : ι → Unitary completedHilbert completedHilbert)
    (k : ℕ) (bounds : ∀ r : ℕ, ∃ B > (0:ℝ), ∀ i : ι, ∀ v n e : completedHilbert.E,
      Graph ((π₀).number.power ((k*r:ℕ):ℝ)) v n →
      Graph ((π₀).energy.power ((k*r:ℕ):ℝ)) v e →
      ∃ a b, Graph ((π₀).number.power r) (U i v) a ∧ Graph ((π₀).energy.power r) (U i v) b ∧
        ‖a‖ + ‖b‖ ≤ B * (‖n‖ + ‖e‖)) :
    ∃ P : JointPrice, ∀ i : ι, P.Controls c (U i) := by
  choose B hB bound using bounds
  refine ⟨⟨fun m => k*m, fun m => (2:ℝ)^m * (B m * 2), fun m => by
    have := hB m
    positivity⟩, ?_⟩
  intro i m v w hw
  obtain ⟨⟨n, hn, hnb⟩, e, he, heb⟩ :=
    JointOrders.marginals (S := completedSectors) c.quantum (Nat.cast_nonneg (k*m)) hw
  obtain ⟨a, b, ha, hb, hab⟩ := bound m i v n e hn he
  obtain ⟨y, hy, hyb⟩ := rareReturn_incident_joint_of_marginal_graphs completedSectors c.quantum m hb ha
  refine ⟨y, hy, hyb.trans ?_⟩
  change (2:ℝ)^m * (‖b‖ + ‖a‖) ≤ (2:ℝ)^m * (B m * 2) * ‖w‖
  rw [add_comm ‖b‖, mul_assoc, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (hab.trans
    (mul_le_mul_of_nonneg_left (add_le_add hnb heb) (hB m).le)) (by positivity)

/-- The fixed part of the placement and the uniform two-way prices
of regular followed by radial determine a single pair of sequences.
The calendar can therefore precede the choice of the extension. -/
theorem uniform_composition_prices (V₀ : Unitary completedHilbert completedHilbert)
    (hV₀ : JointOrders π₀ V₀) (W : ι → Unitary completedHilbert completedHilbert)
    {PW QW : JointPrice} (fwd : ∀ i, PW.Controls c (W i))
    (rev : ∀ i, QW.Controls c (W i).symm) :
    ∃ P Q : ℕ → JointPrice, ∀ i : ι, ∀ (r : Registration c)
      (U : Unitary completedHilbert completedHilbert),
      r.F.placement.map = V₀.trans U → r.F.regular.map.trans r.F.radial.map = W i →
      CutGrowth E (unitaryOp U) 1000 → CutGrowth E (unitaryOp U.symm) 1000 →
      CutGrowth E (unitaryOp (finalLateMap r.F)) 5 →
      CutGrowth E (unitaryOp (finalLateMap r.F).symm) (5/3 * 5) →
      ∀ᶠ k in atTop, (P k).Controls c (r.x.J.trans r.x.energyMap) ∧
        (Q k).Controls c (r.x.J.trans r.x.energyMap).symm := by
  obtain ⟨PV, QV, hPV, hQV⟩ := JointPrice.exists_of_jointOrders hV₀
  let P (k : ℕ) := ((JointPrice.polynomial k).trans (PV.trans (JointPrice.polynomial k))).trans PW
  let Q (k : ℕ) := QW.trans (((JointPrice.polynomial k).trans QV).trans (JointPrice.polynomial k))
  refine ⟨P, Q, ?_⟩
  intro i r U hPlace hRegular hU hUinv hLate hLateInv
  have word : r.x.J.trans r.x.energyMap = ((finalLateMap r.F).trans (V₀.trans U)).trans (W i) :=
    (registered_jointWord r).trans
      (congrArg₂ (fun V T => ((finalLateMap r.F).trans V).trans T) hPlace hRegular)
  have inverse := congrArg (fun T : Unitary completedHilbert completedHilbert => T.symm) word
  filter_upwards [JointPrice.eventually_polynomial (by norm_num) hU,
    JointPrice.eventually_polynomial (by norm_num) hUinv,
    JointPrice.eventually_polynomial (by norm_num) hLate,
    JointPrice.eventually_polynomial (by norm_num) hLateInv] with k hu hv hf hg
  exact ⟨(congrArg ((P k).Controls c) word).mpr ((hf.trans (hPV.trans hu)).trans (fwd i)),
    (congrArg ((Q k).Controls c) inverse).mpr ((rev i).trans ((hv.trans hQV).trans hg))⟩

end QG.Scalar.Integration.RegisteredContinuation
