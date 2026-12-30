import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightJointGuideOccupation

/-! Recover an active guide coefficient from one physical Weyl displacement. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {u : t.Port} {q : ℝ} {g : ℕ → U.guides.E}

/-- The displacement and the literal whole-port projection
select one active coefficient when the starting remainder has a fixed tail. -/
theorem guide_phase_countCoefficient (A : Guide U u q g) (v : A.rem.E) (l k : ℕ)
    (hv : A.remainder l v = v) (z : ℂ) :
    (U.number u).P {((k + l : ℕ) : ℝ)}
      (Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • detuned L u q 0) (A.V 0 v)) =
      (z ^ k / Real.sqrt k.factorial) • A.V k v := by
  let N := U.number u
  let C := fun j : ℕ => N.P {(j : ℝ)}
  have hfix (j : ℕ) : C (j + l) (A.V j v) = A.V j v := by
    dsimp only [C, N]
    rw [A.whole, hv]
  have hzero (j : ℕ) (hne : j ≠ k) : C (k + l) (A.V j v) = 0 := by
    have hdiff : k + l ≠ j + l := fun he => hne (Nat.add_right_cancel he).symm
    rw [← hfix j]
    change (C (k + l) * C (j + l)) (A.V j v) = 0
    rw [wholeCountSector_disjoint N hdiff, zero_apply]
  have hs := (A.phase v z).mapL (C (k + l))
  symm
  refine (hasSum_ite_eq k ((z ^ k / Real.sqrt k.factorial) • A.V k v)).unique ?_
  convert hs using 1
  funext j
  by_cases hj : j = k
  · subst j
    rw [map_smul, hfix, ite_eq_left rfl]
  · rw [map_smul, hzero j hj, smul_zero, ite_eq_right hj]

/-- To match an occupied family to an original guide chart, it suffices to
match the zero-active seed and one projected physical Weyl displacement
at each desired whole-port count. -/
def flightGuideFactor_of_phaseCoefficients (A : Guide U u q g)
    (vector : FlightGuideWord t → U.guides.E)
    (remainder : ℕ → FlightOffGuideWord u → A.rem.E)
    (seed : ∀ l (off : FlightOffGuideWord u), A.V 0 (remainder l off) = vector (off.fill (0, l)))
    (tail : ∀ (l : ℕ) (off : FlightOffGuideWord u), (U.number u).P {(l : ℝ)} (vector (off.fill (0, l))) =
      vector (off.fill (0, l)))
    (occupied : ∀ w : FlightGuideWord t,
      let k := (w u).1
      let l := (w u).2
      (U.number u).P {((k + l : ℕ) : ℝ)}
        (Real.exp (‖(1 : ℂ)‖ ^ 2 / 2) • U.modes u ((1 : ℂ) • detuned L u q 0)
          (vector ((w.off u).fill (0, l)))) =
        ((1 : ℂ) ^ k / Real.sqrt k.factorial) • vector w) :
    FlightGuideFactor vector A where
  remainder := remainder
  tail l off := by
    apply (A.V 0).injective
    have h := tail l off
    rw [← seed] at h
    rw [← A.whole l 0]
    simpa only [zero_add] using h
  factor w := by
    let l := (w u).2
    let k := (w u).1
    let off := w.off u
    have h := tail l off
    rw [← seed] at h
    have hv : A.remainder l (remainder l off) = remainder l off := by
      apply (A.V 0).injective
      rw [← A.whole l 0]
      simpa only [zero_add] using h
    have ha := guide_phase_countCoefficient A (remainder l off) l k hv 1
    rw [seed] at ha
    have hb := ha.symm.trans (occupied w)
    have hsqrt : (Real.sqrt k.factorial : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact smul_right_injective U.guides.E (div_ne_zero (pow_ne_zero _ one_ne_zero) hsqrt) hb

end QG.Scalar.Records
