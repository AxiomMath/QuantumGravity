import QG.Scalar.Measurements.Survey.Estimation.PilotConditionalMoment

/-! The normalized rim and grazing premises of the three refinement fits. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.PilotChordInverse (leftArm rightArm)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {S : History → Tangent} {T : PilotPlan w P N L C}

/-- On the two divided rim observations, a conditional bound at the
rim rate gives the exact (M=1) rim premise of the refinement theorem. -/
theorem pilot_conditional_rim_moment (W : PilotCyclicKernel T) (Q : PilotFitSecants S T)
    (β : P.box) (p : ℕ) (B : ℝ)
    (h : PilotStepChordBound W S β 0 p (fun _ => True)
      (fun _ => B * (pilotDecay N (23/8))^p)) :
    recordMoment T.records (pilotCyclicWeight W) (refinementNoise Q 0 β) p ≤
      (pilotPairMomentFactor Q 0 p * B) * (pilotDecay N (23/8))^p := by
  have hg := pilot_pair_conditional_moment W Q β 0 p (fun _ => True)
    (fun _ => B * (pilotDecay N (23/8))^p) (fun _ _ _ => ⟨Iff.rfl, rfl⟩) h
  simpa only [recordMomentOn_true, ite_true, ← Finset.sum_mul, pilot_cyclic_normalized W,
    one_mul, mul_assoc] using hg

/-- The full-record bound after conditioning on a successful earlier fit.
The later split uses its actual previous-fit error at both prefixes. -/
theorem pilot_conditional_grazing_moment (W : PilotCyclicKernel T) (Q : PilotFitSecants S T)
    (β : P.box) (hN : 0 < N) {l : Fin 3} (hl : 0 < l.val) (p : ℕ) (a B : ℝ) (hB : 0 ≤ B)
    (h : PilotStepChordBound W S β l p (refinementSuccess T β a l)
      (fun r => B * ((pilotDecay N 4)^p +
        (pilotDecay N (7/8))^p * (refinementError T (previousFit l) β r)^p))) :
    recordMomentOn T.records (pilotCyclicWeight W) (refinementSuccess T β a l)
        (refinementNoise Q l β) p ≤
      (pilotPairMomentFactor Q l p * B) * ((pilotDecay N 4)^p +
        (pilotDecay N (7/8))^p *
          recordMoment T.records (pilotCyclicWeight W) (refinementError T (previousFit l) β) p) := by
  let u := (pilotDecay N 4)^p
  let v := (pilotDecay N (7/8))^p
  let F := refinementError T (previousFit l) β
  let g (r : Record) := B * (u + v * (F r)^p)
  let event := refinementSuccess T β a l
  have hpre (i : Fin 6) (hi : i = leftArm l ∨ i = rightArm l) (r : Record) :
      (event (prefixRecord r i) ↔ event r) ∧ g (prefixRecord r i) = g r := by
    have hi' : leftArm l ≤ i := by
      rcases hi with rfl | rfl
      · exact le_rfl
      · change 2*l.val ≤ 2*l.val+1
        omega
    have he := pilot_previous_error_prefix T β r hl i hi'
    exact ⟨by dsimp only [event, refinementSuccess]; rw [he],
      by dsimp only [g, F]; rw [he]⟩
  refine (pilot_pair_conditional_moment W Q β l p event g hpre h).trans ?_
  have hn (r : Record) (hr : r ∈ T.records) : 0 ≤ pilotCyclicWeight W r * g r := by
    have hw := pilot_prefixWeight_nonneg W 6 r hr
    have hu : 0 ≤ u := pow_nonneg (pilotDecay_pos hN _).le _
    have hv : 0 ≤ v := pow_nonneg (pilotDecay_pos hN _).le _
    have hF : 0 ≤ F r := refinementError_nonneg T (previousFit l) β r
    dsimp only [g]
    exact mul_nonneg hw (mul_nonneg hB (add_nonneg hu (mul_nonneg hv (pow_nonneg hF _))))
  have hsum : (∑ r ∈ T.records, pilotCyclicWeight W r * g r) =
      B * (u + v * recordMoment T.records (pilotCyclicWeight W) F p) := by
    calc
      _ = ∑ r ∈ T.records, B * (pilotCyclicWeight W r * u +
          v * (pilotCyclicWeight W r * (F r)^p)) := by
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [g]
        ring
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          pilot_cyclic_normalized W, one_mul, recordMoment]
  rw [mul_assoc, ← hsum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_)
    (pilot_pairMomentFactor_nonneg Q l p)
  split
  · exact le_rfl
  · exact hn r hr

/-- The addition of the two physical grazing scales gives the separated
conditional moment bound used in the fit induction. -/
theorem pilot_grazing_step_split (W : PilotCyclicKernel T) (β : P.box)
    (hN : 0 < N) (l : Fin 3) (p : ℕ) (a B : ℝ) (hB : 0 ≤ B)
    (h : PilotStepChordBound W S β l p (refinementSuccess T β a l)
      (fun r => B * (pilotDecay N 4 +
        pilotDecay N (7/8) * refinementError T (previousFit l) β r)^p)) :
    PilotStepChordBound W S β l p (refinementSuccess T β a l)
      (fun r => (B * (2 : ℝ)^(p-1)) * ((pilotDecay N 4)^p +
        (pilotDecay N (7/8))^p * (refinementError T (previousFit l) β r)^p)) := by
  intro i hi r hr
  refine (h i hi r hr).trans ?_
  dsimp only
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (add_pow_le (pilotDecay_pos hN _).le
      (mul_nonneg (pilotDecay_pos hN _).le (refinementError_nonneg T (previousFit l) β r.val)) p) hB

/-- For the refinement theorem, the single-step constants immediately
supply the two aggregate hypotheses with normalized mass one. -/
theorem pilot_conditional_refinement_moments (W : PilotCyclicKernel T)
    (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε)
    (hN : 0 < N) (β : P.box) {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hMeshRoom : pilotDecay N 5 ≤ a * pilotDecay N (9/4))
    (hRadius : ∀ l : Fin 3, 0 < l.val → 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l)))
    (hMeshCap : ∀ l, (Q.upper l+1)/Q.lower l ≤ m)
    (R : ℕ → ℝ) (G : Fin 3 → ℕ → ℝ)
    (hR : ∀ p, 0 < p → 0 ≤ R p) (hG : ∀ l p, 0 < p → 0 ≤ G l p)
    (hRim : ∀ p, 0 < p → PilotStepChordBound W S β 0 p (fun _ => True)
      (fun _ => R p * (pilotDecay N (23/8))^p))
    (hGrazing : ∀ l : Fin 3, 0 < l.val → ∀ p, 0 < p →
      PilotStepChordBound W S β l p (refinementSuccess T β a l)
        (fun r => G l p * ((pilotDecay N 4)^p +
          (pilotDecay N (7/8))^p * (refinementError T (previousFit l) β r)^p))) :
    let R' p := pilotPairMomentFactor Q 0 p * R p
    let G' l p := pilotPairMomentFactor Q l p * G l p
    let B₀ := rimMomentConstant m 1 R'
    let B₁ := grazingMomentConstant m 1 (2*P.radius) a (G' 1) B₀
    let B₂ := grazingMomentConstant m 1 (2*P.radius) a (G' 2) B₁
    ∀ p, 0 < p →
      recordMoment T.records (pilotCyclicWeight W) (refinementError T 0 β) p ≤
        B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records (pilotCyclicWeight W) (refinementError T 1 β) p ≤
        B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records (pilotCyclicWeight W) (refinementError T 2 β) p ≤
        B₂ p * (pilotDecay N 4)^p := by
  exact pilot_refinement_moments Q cal W.enabled hN β (pilotCyclicWeight W)
    (pilot_prefixWeight_nonneg W 6) ha hm zero_le_one (pilot_cyclic_normalized W).le
    hMeshRoom hRadius hMeshCap _ _
    (fun p hp => mul_nonneg (pilot_pairMomentFactor_nonneg Q 0 p) (hR p hp))
    (fun l p hp => mul_nonneg (pilot_pairMomentFactor_nonneg Q l p) (hG l p hp))
    (fun p hp => pilot_conditional_rim_moment W Q β p (R p) (hRim p hp))
    (fun l hl p hp => by simpa only [one_mul] using
      pilot_conditional_grazing_moment W Q β hN hl p a (G l p) (hG l p hp) (hGrazing l hl p hp))

end QG.Scalar.Measurements.Stations
