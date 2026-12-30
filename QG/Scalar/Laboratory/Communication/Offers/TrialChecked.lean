import QG.Scalar.Laboratory.Communication.Offers.TrialIdealSupply
import QG.Scalar.Laboratory.Communication.Offers.TrialVacantRead

/-! Dated comparison for the original fresh checks, with both field residuals
measured at the terminal date and the complete input flag retained. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Canonical.Timing

variable {β : Type} [Fintype β]

private theorem trialFlag_sub_normSq {H K : Hilbert} (J : Split H (Register (Option β)) K)
    (i : β) (u v u' v' : H.E) :
    ‖(J.pair u (ket none) + J.pair v (ket (some i))) -
      (J.pair u' (ket none) + J.pair v' (ket (some i)))‖ ^ 2 =
        ‖u - u'‖ ^ 2 + ‖v - v'‖ ^ 2 := by
  have hSub : (J.pair u (ket none) + J.pair v (ket (some i))) -
      (J.pair u' (ket none) + J.pair v' (ket (some i))) =
      J.pair (u - u') (ket none) + J.pair (v - v') (ket (some i)) := by
    change (_ + _) - (_ + _) =
      pairWith J (ket none) (u - u') + pairWith J (ket (some i)) (v - v')
    rw [map_sub, map_sub]
    change _ = (J.pair u (ket none) - J.pair u' (ket none)) +
      (J.pair v (ket (some i)) - J.pair v' (ket (some i)))
    abel
  have hOrth : ⟪J.pair (u - u') (ket none), J.pair (v - v') (ket (some i))⟫_ℂ = 0 := by
    rw [J.inner, QG.Scalar.Records.ket_inner (none : Option β) (some i), ite_eq_right
      (show (none : Option β) ≠ some i from fun h => by cases h), mul_zero]
  rw [hSub]
  simpa only [pow_two, pairNorm, show ‖ket (none : Option β)‖ = 1
    from (EuclideanSpace.basisFun (Option β) ℂ).norm_eq_one _,
    show ‖ket (some i)‖ = 1 from (EuclideanSpace.basisFun (Option β) ℂ).norm_eq_one _, mul_one]
    using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
  {press : β → (ι → ℕ) → ι → ℕ}

/-- The squared residual of the two retained flag branches at the dated read.
Each term compares the actual stock to the common stock of the calibration supply. -/
def trialDatedResidual (o : Fresh A press) (accepted : Bool) (zero : β)
    (T : β → Iso x.H x.H) (σ : State x.H) (dt : ℝ) : ℝ :=
  ∑ i : β, ∑' n : ℕ,
    (‖x.wait (c.length * dt) (o.write i (o.accept (o.supply.stock.vec n))) -
      (if accepted then T i (σ.vec n) else 0)‖ ^ 2 +
    ‖x.wait (c.length * dt) (o.reject (o.supply.stock.vec n)) -
      (if accepted then 0 else T zero (σ.vec n))‖ ^ 2)

/-- A dated comparison read on the calibration stock implies the original
fresh check on the given input promise, including the entire nested flag. -/
theorem freshTrial_checked_of_read (o : Fresh A press) (accepted : Bool) (zero : β)
    (T : β → Iso x.H x.H) (hT : ∀ i j, i ≠ j → ∀ u v, ⟪T i u, T j v⟫_ℂ = 0)
    (σ : State x.H) (read : Channel x.H (Register Report))
    (ideal : Pull (Register β) (Register Report)) (dt δ : ℝ) (inputs : Set (State (Register β)))
    (hRead : ∀ i j n B, ⟪T i (σ.vec n), read.pull B (T j (σ.vec n))⟫_ℂ =
      ⟪ket i, ideal B (ket j)⟫_ℂ * ⟪σ.vec n, σ.vec n⟫_ℂ)
    (hδ : 2 * Real.sqrt (trialDatedResidual o accepted zero T σ dt) ≤ δ) :
    o.checked accepted zero read ideal dt δ inputs := by
  let U := trialIdealSupply o.split T hT accepted zero σ
  obtain ⟨V, hV⟩ := QG.Scalar.Laboratory.labFlagWait_exists o.split (x.wait (c.length * dt))
  refine QG.Scalar.Laboratory.labFresh_checked_of_dated_columns o accepted zero read ideal dt δ inputs U
    (trialIdealSupply_read o.split T hT accepted zero σ read ideal hRead) V hV ?_
  convert hδ using 3
  unfold trialDatedResidual
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun n => ?_
  have hIdeal : U.enter i (σ.vec n) =
      o.split.pair (if accepted then T i (σ.vec n) else 0) (ket none) +
      o.split.pair (if accepted then 0 else T zero (σ.vec n)) (ket (some i)) := by
    change (trialIdealSupply o.split T hT accepted zero σ).enter i (σ.vec n) = _
    rw [trialIdealSupply_enter]
    cases accepted
    · simp only [Bool.false_eq_true, ite_false]
      change _ = pairWith o.split (ket none) 0 + _
      rw [map_zero, zero_add]
    · simp only [ite_true]
      change _ = _ + pairWith o.split (ket (some i)) 0
      rw [map_zero, add_zero]
  change ‖V (o.supply.enter i (o.supply.stock.vec n)) - U.enter i (σ.vec n)‖ ^ 2 = _
  rw [o.offer, map_add, hV, hV, hIdeal]
  exact trialFlag_sub_normSq o.split i _ _ _ _

/-- It suffices to check the dated ideal read against all ordinary columns
of the selected vacant occupations. The original comparison stock must be
fixed by the corresponding occupation check. -/
theorem freshTrial_checked_of_vacant {γ : Type} (D : Columns x.H γ) (vacant : Set γ)
    (P : Op x.H) (hP : ∀ a u, P (D.V a u) = if a ∈ vacant then D.V a u else 0)
    (o : Fresh A press) (accepted : Bool) (zero : β)
    (T : β → Iso x.H x.H) (hT : ∀ i j, i ≠ j → ∀ u v, ⟪T i u, T j v⟫_ℂ = 0)
    (σ : State x.H) (hStock : ∀ n, P (σ.vec n) = σ.vec n)
    (read : Channel x.H (Register Report)) (ideal : Pull (Register β) (Register Report))
    (dt δ : ℝ) (inputs : Set (State (Register β)))
    (hRead : ∀ i j a b, a ∈ vacant → b ∈ vacant → ∀ u v B,
      ⟪T i (D.V a u), read.pull B (T j (D.V b v))⟫_ℂ =
        ⟪ket i, ideal B (ket j)⟫_ℂ * ⟪D.V a u, D.V b v⟫_ℂ)
    (hδ : 2 * Real.sqrt (trialDatedResidual o accepted zero T σ dt) ≤ δ) :
    o.checked accepted zero read ideal dt δ inputs :=
  freshTrial_checked_of_read o accepted zero T hT σ read ideal dt δ inputs
    (fun i j n B => trialVacant_read D vacant P hP T read ideal hRead i j _ _
      (hStock n) (hStock n) B) hδ

end QG.Scalar.Measurements.Laboratory
