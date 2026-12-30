import QG.Scalar.Laboratory.Controls.LabReachedComparison

/-! Reached stress and the conserved Einstein developments for the selected calibration shots. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Lab QG.Canonical QG.Canonical.AppliedStress
open scoped Topology

namespace QG.Scalar.Laboratory

open private lab_reached_scaled_slice lab_opening_scaled_mem from QG.Scalar.Laboratory.Controls.LabReachedComparison
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar

/-- The reached stress on the actual calibration preparation and every admitted input of
the same shot, on the two selected developments. -/
def LabStressOnTrialPair {c : Constants} {x : Realized c} (R : Smoothing)
    (n : ℕ) (S C δ : ℝ) (t : ℝ) (shot : Timing.TrialShot x) (Z Z' : ℝ → Development) : Prop :=
  let b := S*c.length
  let d := cell S n
  ∀ θ,
    ∃ before : History x R C (d*c.length) (Icc (-b) (t*c.length)) (fun p => (Z θ).1 (b⁻¹ • p)),
    ∃ after : History x R C (d*c.length) (Icc (t*c.length) (4*b)) (fun p => (Z' θ).1 (b⁻¹ • p)),
      before.book ∧ after.book ∧
      (∀ a ∈ Icc (-S) t, ∃ ρ,
        Reduced (waitMap x ((a+S)*c.length)) shot.start ρ ∧
        ∃ ha : a*c.length ∈ Icc (-b) (t*c.length),
          Nonempty (LabReachedStress (S := S) (δ := δ) before ρ ha)) ∧
      ∀ input ∈ shot.admitted, ∀ a ∈ Icc t shot.stop,
        ∃ ρ, Reduced (shot.field (a-t)) input ρ ∧
          ∃ ha : a*c.length ∈ Icc (t*c.length) (4*b),
            Nonempty (LabReachedStress (S := S) (δ := δ) after ρ ha)

private theorem trialOpening_scaledMem (z : Timing.Check) (direct : Bool)
    {S t : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t-z.whenOffered S n direct| ≤ 0.01 * cell S n) : t/S ∈ Icc (-2 : ℝ) 5 := by
  have h := calibration_opening_clockBounds z direct hS hn ht
  have hCell : 0 < cell S n := by
    unfold cell link
    have : 0 < n := by omega
    positivity
  exact ⟨(le_div_iff₀ hS).mpr (by linarith [h.1]), (div_le_iff₀ hS).mpr (by linarith [h.2])⟩

/-- Use the very same conserved carrier selection as the main comparison.
All calibration modes and both opening alternatives retain their
original shot, measured history and charged comparison constant. -/
theorem LabCarrierSelection.trialGeometry_of_reachedStress {c : Constants} {x : Realized c}
    {j n : ℕ} {A outer C η δ : ℝ} (R : Smoothing) (shots : Timing.Check → Bool → ℝ → Timing.TrialShot x)
    (D : LabCarrierSelection c (physicalS j) (physicalS j * carrier j) A C η δ)
    (hn : 4 ≤ n) (ho : 0 < outer) (hδ : δ ≤ 3/5)
    (hNear : physicalS j ^ (-1 + δ) ≤ 3/16)
    (hC : 3584 * Real.pi * outer^2 / 3 ≤ C)
    (hStrict : C*c.G*physicalS j ^ (-0.4 : ℝ)*(physicalS j / cell (physicalS j) n)^2 < 1/10)
    (hStress : let S := physicalS j; let Q := S * carrier j
      ∀ z, z.local → ∀ direct, z.alternative direct →
      ∀ t, |t-z.whenOffered S n direct| ≤ 0.01 * cell S n →
      ∀ u (hu : CarrierInput S Q A u) v (hv : RestartInput S η v)
        (ht : t/S ∈ Icc (-2 : ℝ) 5),
        LabStressOnTrialPair R n S C δ t (shots z direct t)
          (D.first u hu) (D.second u hu (t/S) ht v hv)) :
    Timing.trialGeometry x shots R j n A outer C η δ := by
  let S := physicalS j
  let d := cell S n
  let b := S*c.length
  have hS : 0 < S := by dsimp [S, physicalS]; positivity
  have hS₁ : 1 ≤ S := by dsimp [S, physicalS]; exact one_le_pow₀ (by norm_num)
  have hd : 0 < d := div_pos (link_bounds hS hn).1 (by norm_num)
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  intro z hz direct hDirect t ht
  dsimp only
  intro u v hu hv
  have ht' : t/S ∈ Icc (-2 : ℝ) 5 := trialOpening_scaledMem z direct hS hn ht
  let Z := D.first u hu
  let Z' := D.second u hu (t/S) ht' v hv
  have hEst := D.estimates u hu (t/S) ht' v hv
  refine ⟨Z, Z', hEst, fun θ => ?_⟩
  obtain ⟨before, after, hBeforeBook, hAfterBook, hBefore, hAfter⟩ :=
    hStress z hz direct hDirect t ht u hu v hv ht' θ
  obtain ⟨_, _, _, _, _, _, _, hSlab⟩ := hEst
  obtain ⟨hSlabBefore, _, hSlabAfter, hFlights, _⟩ := hSlab θ
  obtain ⟨_, _, hFirst, hSecond, _, _, _⟩ := hFlights
  refine ⟨before, after, hBeforeBook, hAfterBook, ?_, ?_⟩
  · intro a ha
    obtain ⟨ρ, hρ, ha', ⟨D'⟩⟩ := hBefore a ha
    have haDate : a/S ∈ Icc (-2 : ℝ) 5 := ⟨
      (le_div_iff₀ hS).2 (by linarith [ha.1]),
      (div_le_iff₀ hS).2 (ha.2.trans ((div_le_iff₀ hS).mp ht'.2))⟩
    obtain ⟨hCont, hFlat⟩ := lab_reached_scaled_slice hS haDate hSlabBefore hFirst hNear
    exact ⟨ρ, hρ, resolvedHistory_of_uniform_stress before ha' D'.measurable_envelope hS₁ hd ho hδ
      hCont hFlat hC hStrict D'.price D'.rows D'.dense D'.measured⟩
  · intro input hInput a ha
    obtain ⟨ρ, hρ, ha', ⟨D'⟩⟩ := hAfter input hInput a ha
    have haS : a ≤ 4*S := le_of_mul_le_mul_right (by
      simpa only [b, mul_assoc] using ha'.2) hc
    have haDate : a/S ∈ Icc (t/S) 5 := ⟨div_le_div_of_nonneg_right ha.1 hS.le,
      (div_le_iff₀ hS).2 (by linarith)⟩
    obtain ⟨hCont, hFlat⟩ := lab_reached_scaled_slice hS haDate hSlabAfter hSecond hNear
    exact ⟨ρ, hρ, resolvedHistory_of_uniform_stress after ha' D'.measurable_envelope hS₁ hd ho hδ
      hCont hFlat hC hStrict D'.price D'.rows D'.dense D'.measured⟩

/-- Main and calibration comparisons with the same selected Einstein
carrier and restart, on the original installation and its dated shots. -/
theorem LabCarrierSelection.geometries_of_reachedStress {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : Installation w ι) (R : Smoothing)
    {j n : ℕ} {A outer C η δ : ℝ} (shots : Timing.Check → Bool → ℝ → Timing.TrialShot x)
    (D : LabCarrierSelection c (physicalS j) (physicalS j * carrier j) A C η δ)
    (hn : 4 ≤ n) (ho : 0 < outer) (hδ : δ ≤ 3/5)
    (hNear : physicalS j ^ (-1 + δ) ≤ 3/16)
    (hC : 3584 * Real.pi * outer^2 / 3 ≤ C)
    (hStrict : C*c.G*physicalS j ^ (-0.4 : ℝ)*(physicalS j / cell (physicalS j) n)^2 < 1/10)
    (hMain : let S := physicalS j; let Q := S * carrier j
      ∀ s t, |t-offer s S n| ≤ 0.01 * cell S n →
      ∀ u (hu : CarrierInput S Q A u) v (hv : RestartInput S η v)
        (ht : t/S ∈ Icc (-2 : ℝ) 5),
        LabStressOnCarrierPair T R n S C δ s t (D.first u hu) (D.second u hu (t/S) ht v hv))
    (hTrials : let S := physicalS j; let Q := S * carrier j
      ∀ z, z.local → ∀ direct, z.alternative direct →
      ∀ t, |t-z.whenOffered S n direct| ≤ 0.01 * cell S n →
      ∀ u (hu : CarrierInput S Q A u) v (hv : RestartInput S η v)
        (ht : t/S ∈ Icc (-2 : ℝ) 5),
        LabStressOnTrialPair R n S C δ t (shots z direct t)
          (D.first u hu) (D.second u hu (t/S) ht v hv)) :
    QG.Canonical.Lab.comparison T R j n A outer C η δ ∧
      Timing.trialGeometry x shots R j n A outer C η δ := by
  refine ⟨labComparison_of_reachedStress T R hn ho hδ hNear hC hStrict ?_,
    D.trialGeometry_of_reachedStress R shots hn ho hδ hNear hC hStrict hTrials⟩
  dsimp only
  intro s t ht u v hu hv
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have ht' := lab_opening_scaled_mem s hS hn ht
  exact ⟨D.first u hu, D.second u hu _ ht' v hv, D.estimates u hu _ ht' v hv, hMain s t ht u hu v hv ht'⟩

/-- The joined comparison has the quantifier order of `NativeLab.Laboratory`.
The price precedes the restart tolerance. Both reached stress books are
called on the same dyadic carrier selection. -/
theorem eventually_labGeometries_of_reachedStress {c : Constants} {x : Realized c} {w : Field x}
    (R : Smoothing) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hslow : subpower atTop physicalS (fun j => (n j : ℝ)) 0)
    {A outer : ℝ} (hA : 0 ≤ A) (ho : 0 < outer) :
    ∃ C > A, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ δ j ∧
          let S := physicalS j
          let Q := S * carrier j
          ∃ D : LabCarrierSelection c S Q A C (η j) (δ j),
            ∀ {ι : Type} [Fintype ι] (T : Installation w ι)
              (shots : Timing.Check → Bool → ℝ → Timing.TrialShot x),
            (∀ s t, |t-offer s S (n j)| ≤ 0.01 * cell S (n j) →
              ∀ u (hu : CarrierInput S Q A u) v (hv : RestartInput S (η j) v)
                (ht : t/S ∈ Icc (-2 : ℝ) 5),
                LabStressOnCarrierPair T R (n j) S C (δ j) s t (D.first u hu) (D.second u hu (t/S) ht v hv)) →
            (∀ z, z.local → ∀ direct, z.alternative direct →
              ∀ t, |t-z.whenOffered S (n j) direct| ≤ 0.01 * cell S (n j) →
              ∀ u (hu : CarrierInput S Q A u) v (hv : RestartInput S (η j) v)
                (ht : t/S ∈ Icc (-2 : ℝ) 5),
                LabStressOnTrialPair R (n j) S C (δ j) t (shots z direct t)
                  (D.first u hu) (D.second u hu (t/S) ht v hv)) →
            QG.Canonical.Lab.comparison T R j (n j) A outer C (η j) (δ j) ∧
              Timing.trialGeometry x shots R j (n j) A outer C (η j) (δ j) := by
  obtain ⟨C, hCA, hC, hSelect⟩ := eventually_labCarrierSelection c (outer := outer) hn hslow hA
  refine ⟨C, hCA, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hStages⟩ := hSelect η hη
  refine ⟨δ, hδ, hStages.mono fun j ⟨hηj, hj, hδj, hε, hStrict, ⟨D⟩⟩ => ?_⟩
  refine ⟨hηj, D, ?_⟩
  intro ι _ T shots hMain hTrials
  exact D.geometries_of_reachedStress T R shots hj ho hδj hε hC hStrict hMain hTrials

end QG.Scalar.Laboratory
