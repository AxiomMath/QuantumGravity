import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicWordBound

/-! Higher additive energy bounds on the same finite sections for either sign. -/

noncomputable section

open QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private ordinarySlots from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePositionRemoval

variable {n : ℕ}

private theorem removalPowerZero (as : List (Fin n → ℝ)) (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzRemovalWordsPowerSq 0 as f = oneDateSchwartzRemovalWordsSq as f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp only [oneDateSchwartzRemovalWordsPowerSq, oneDateSchwartzRemovalWordsSq, ih]

private theorem orderWords (r l : ℕ) (h : l ≤ r) :
    ∃ is : List (Fin r), is.Nodup ∧ is.length = l :=
  ⟨(List.finRange l).map (Fin.castLE h),
    (List.nodup_finRange l).map (Fin.castLE_injective h), by simp⟩

private theorem markHead {r : ℕ} (p : Fin r) (is : List (Fin r))
    (h : (p :: is).Nodup) (w : Fin n → ℝ) (m : ℕ) :
    (p :: is).map (oneDateSlotWeight (some p) w m) =
      (fun i => (w i)^m) :: List.replicate is.length (fun _ => 1) := by
  simp only [List.map_cons]
  rw [ordinarySlots is (some p) w m (fun k hk h' => by
    have he := Option.some.inj h'
    subst k
    exact (List.nodup_cons.mp h).1 hk)]
  congr 1
  funext i
  simp [oneDateSlotWeight]

/-- The finite count coefficient sum is independent of weights and dimension. -/
def oneDateStirlingPrice (m : ℕ) : ℝ≥0∞ :=
  let total := fun c => ∑ j ∈ Finset.range (2*m + 1), ∑ l ∈ Finset.range (j + 1),
    ENNReal.ofReal (oneDateRemovalCountCoeff c (2*m) j l)
  total 1 + total 2

/-- Squared norm price for either sign of the cubic phase. -/
def oneDateCubicEnergyPrice (m : ℕ) (t : ℝ) (K : ℝ≥0∞) : ℝ≥0∞ :=
  let r := 2*m+1
  oneDateStirlingPrice m * (((r+1).factorial : ℝ≥0∞)^2 * (oneDateJetBlockBound r t K)^r)

/-- One common input order, 3*m+1, pays for the full shifted graph on
every nonempty finite Schwartz section. The weight lower bound is one
and the only kernel input is the three-leg weighted coefficient mass. -/
theorem oneDateCubic_additiveMoment_le (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (m : ℕ) (hm : 0 < m) (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) (hn : 0 < n)
    (f : SchwartzMap (Coord n) ℂ) (K : ℝ≥0∞)
    (hK : oneDateCubicTensorSq B (fun i => ENNReal.ofReal (((w i)^m)^2)) ≤ K) :
    oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*m))
      (cubicPhaseSchwartz B t f) ≤
      oneDateCubicEnergyPrice m t K *
        oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*(3*m+1))) f := by
  let r := 2*m+1
  let a : Fin r → Fin n := fun _ => ⟨0, hn⟩
  let g := cubicPhaseSchwartz B t f
  let E := oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*(m+r))) f
  let U := ((r+1).factorial : ℝ≥0∞)^2 * ((oneDateJetBlockBound r t K)^r * E)
  have hPlain (l : ℕ) (hl : l ≤ r) :
      oneDateSchwartzRemovalWordsSq (List.replicate l (fun _ => 1)) g ≤ U := by
    obtain ⟨is, hi, hlen⟩ := orderWords r l hl
    have h := oneDateCubicWord_sum_le B hB t m hm w hw none is a hi (by omega) f K hK
    rw [removalPowerZero, ordinarySlots _ none w m (by simp), hlen] at h
    exact h
  have hMarked (l : ℕ) (hl : l+1 ≤ r) :
      oneDateSchwartzRemovalWordsSq ((fun i => (w i)^m) :: List.replicate l (fun _ => 1)) g ≤ U := by
    obtain ⟨ps, hp, hlen⟩ := orderWords r (l+1) hl
    cases ps with
    | nil => simp at hlen
    | cons p is =>
      have h := oneDateCubicWord_sum_le B hB t m hm w hw (some p) (p :: is) a hp (by omega) f K hK
      have hi : is.length = l := by simp only [List.length_cons] at hlen; omega
      rw [removalPowerZero, markHead p is hp w m, hi] at h
      exact h
  refine (oneDateSchwartzEnergyMoment_of_words m hm w (fun i => zero_le_one.trans (hw i)) g).trans ?_
  have hM (c : ℕ) (F : ℕ → ℝ≥0∞) (hF : ∀ l ≤ 2*m, F l ≤ U) :
      (∑ j ∈ Finset.range (2*m + 1), ∑ l ∈ Finset.range (j + 1),
        ENNReal.ofReal (oneDateRemovalCountCoeff c (2*m) j l) * F l) ≤
        (∑ j ∈ Finset.range (2*m + 1), ∑ l ∈ Finset.range (j + 1),
          ENNReal.ofReal (oneDateRemovalCountCoeff c (2*m) j l)) * U := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun l hl => by
      rw [Finset.mem_range] at hj hl
      exact mul_le_mul' le_rfl (hF l (by omega))))
  refine (add_le_add (hM 1 _ (fun l hl => hPlain l (by dsimp [r]; omega)))
    (hM 2 _ (fun l hl => hMarked l (by dsimp [r]; omega)))).trans_eq ?_
  rw [← add_mul]
  have he : m+r = 3*m+1 := by dsimp [r]; omega
  simp only [oneDateCubicEnergyPrice, oneDateStirlingPrice, ← mul_assoc, U, E, he, r]

end QG.Scalar.Laboratory
