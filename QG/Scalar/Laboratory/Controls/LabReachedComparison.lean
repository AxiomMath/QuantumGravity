import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierLabDiagonal
import QG.Scalar.Laboratory.Controls.Calendar
import QG.Scalar.Laboratory.Controls.ResolvedProperStress

/-! The actual conserved carrier pair and the reached laboratory stress comparison. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Lab QG.Canonical
open QG.Canonical.AppliedStress QG.Scalar.Geometry.AuxiliaryPrice
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open private link_bounds guard_bounds from QG.Scalar.Laboratory.Controls.Calendar

/-- The applied stress inputs at one reached state and date on the given
history. All spatial centres use the same measurable upper envelope. -/
structure LabReachedStress {c : Constants} {x : Realized c}
    {R : Smoothing} {C d S δ a : ℝ} {I : Set ℝ} {g : Metric4}
    (H : History x R C (d*c.length) I g) (σ : State x.H) (ha : a*c.length ∈ I) where
  envelope : Function3
  measurable_envelope : Measurable envelope
  price : ∀ y, 0 ≤ envelope y ∧ d^2 * envelope y ≤ S^(-1+δ)
  rows : ∀ r,
    let L := H.clock (a*c.length,r) ha
    ∃ D : ReachedColumns L σ, ∀ i j,
      meanSquare (H.mean (a*c.length,r) ha (Width.main (d*c.length))) D i j ≤
        ENNReal.ofReal ((envelope r / c.length^2)^2)
  dense : ∀ r, let L := H.clock (a*c.length,r) ha
    Dense (transported x (a*c.length) L.kernel L.date : Set x.H.E)
  measured : ∀ r, let L := H.clock (a*c.length,r) ha
    ∀ ρ i j (v : transported x (a*c.length) L.kernel L.date) k,
      AEStronglyMeasurable (cutIntegrand H.table L ρ i j v k) volume

private theorem lab_terminal_second_le {S : ℝ} {n : ℕ} (s : Program)
    (hS : 0 < S) (hn : 4 ≤ n) : terminal s S n .second + window S n ≤ 4*S := by
  have hl := link_bounds hS hn
  have hg := guard_bounds s hS
  dsimp [terminal, window, cell]
  linarith [hl.2,hg.2]

private theorem lab_reached_scaled_slice {c : Constants} {S a C ε : ℝ}
    {J : Set ℝ} {Z : Development} {q : Four}
    (hS : 0 < S) (ha : a/S ∈ J) (hSlab : QG.Canonical.Lab.GlobalSlab c Z J S C ε)
    (hFlight : QG.Canonical.Lab.Flight c Z J q) (hε : ε ≤ 3/16) :
    (∀ i j, Continuous fun y : Space3 => Z.1 ((S*c.length)⁻¹ • (a*c.length,y)) i j) ∧
    ∀ y : Space3, ∀ i j, |Z.1 ((S*c.length)⁻¹ • (a*c.length,y)) i j - flat4 i j| ≤ 3/16 := by
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hDate (y : Space3) : (((S*c.length)⁻¹ • (a*c.length,y)) : Four).1 ∈ J := by
    change (S*c.length)⁻¹*(a*c.length) ∈ J
    have he : (S*c.length)⁻¹*(a*c.length) = a/S := by field_simp [hS.ne',hLength.ne']
    exact he ▸ ha
  refine ⟨fun i j => continuous_iff_continuousAt.mpr fun y => ?_, fun y i j => ?_⟩
  · have hp : ContinuousAt (fun y : Space3 => ((S*c.length)⁻¹ • (a*c.length,y) : Four)) y := by
      fun_prop
    have hg : ContinuousAt (fun z : Four => Z.1 z i j)
        ((S*c.length)⁻¹ • (a*c.length,y)) :=
      (hFlight.metric _ (hDate y) i j 0).continuousAt
    exact hg.comp (f := fun y : Space3 => ((S*c.length)⁻¹ • (a*c.length,y) : Four)) hp
  · exact ((hSlab _ (hDate y)).2.2.2.2.2.2.1 i j).1.trans hε

/-- The raw reached stress supplier for the exact first and restarted
history of a fixed opening. It must return the original reduced states,
through the complete first resolution window and every allowed second
input through the terminal window. -/
def LabStressOnCarrierPair {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : Installation w ι) (R : Smoothing)
    (n : ℕ) (S C δ : ℝ) (s : Program) (t : ℝ) (Z Z' : ℝ → Development) : Prop :=
  let b := S*c.length
  let d := cell S n
  ∀ θ,
    ∃ before : History x R C (d*c.length) (Icc (-b) (t*c.length)) (fun p => (Z θ).1 (b⁻¹ • p)),
    ∃ after : History x R C (d*c.length) (Icc (t*c.length) (4*b)) (fun p => (Z' θ).1 (b⁻¹ • p)),
      before.book ∧ after.book ∧
      (∀ a ∈ Icc (-S) t, ∃ σ,
        Reduced (waitMap x ((a+S)*c.length)) (T.install s) σ ∧
        ∃ ha : a*c.length ∈ Icc (-b) (t*c.length), Nonempty (LabReachedStress (S := S) (δ := δ) before σ ha)) ∧
      ∀ input ∈ allowed, ∀ a ∈ Icc t (terminal s S n .second + window S n),
        ∃ σ, Reduced ((T.openAt s t).localOutput (a-t)) input σ ∧
          ∃ ha : a*c.length ∈ Icc (t*c.length) (4*b), Nonempty (LabReachedStress (S := S) (δ := δ) after σ ha)

private theorem lab_carrierInput_mono {S Q A B : ℝ} {u : CarrierData}
    (hS : 1 ≤ S) (hA : A ≤ B) (h : CarrierInput S Q A u) : CarrierInput S Q B u := by
  obtain ⟨⟨hLo,hHi,hq,hp,hRows⟩,hDecay⟩ := h
  refine ⟨⟨hLo,hHi,hq,hp,fun i => ⟨(hRows i).1.trans ?_,(hRows i).2.trans ?_⟩⟩,hDecay⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (by exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (Real.rpow_nonneg (Real.log_nonneg hS) _)))

/-- The conserved carrier pair and the raw applied stress rows yield the literal laboratory
comparison at the same fixed physical opening. The single price is used at all centres and
on both closed histories. -/
theorem labComparison_of_reachedStress {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : Installation w ι) (R : Smoothing)
    {j n : ℕ} {A outer C η δ : ℝ} (hn : 4 ≤ n) (ho : 0 < outer)
    (hδ : δ ≤ 3/5) (hNear : physicalS j ^ (-1 + δ) ≤ 3/16)
    (hC : 3584 * Real.pi * outer^2 / 3 ≤ C)
    (hStrict : C*c.G*physicalS j ^ (-0.4 : ℝ)*(physicalS j / cell (physicalS j) n)^2 < 1/10)
    (hPair : let S := physicalS j; let Q := S * carrier j
      ∀ s t, |t-offer s S n| ≤ 0.01*cell S n →
        ∀ u v, CarrierInput S Q A u → RestartInput S η v →
        ∃ Z Z', QG.Canonical.CarrierEstimates c S Q C δ (t/S) u v Z Z' ∧
          LabStressOnCarrierPair T R n S C δ s t Z Z') :
    QG.Canonical.Lab.comparison T R j n A outer C η δ := by
  let S := physicalS j
  let d := cell S n
  let b := S*c.length
  have hS : 0 < S := by dsimp [S,physicalS]; positivity
  have hS₁ : 1 ≤ S := by dsimp [S,physicalS]; exact one_le_pow₀ (by norm_num)
  have hd : 0 < d := (link_bounds hS hn).1 |> fun h => div_pos h (by norm_num)
  dsimp only [QG.Canonical.Lab.comparison]
  intro s t ht u v hu hv
  obtain ⟨Z,Z',hEst,hStress⟩ := hPair s t ht u v hu hv
  refine ⟨Z,Z',hEst,fun θ => ?_⟩
  obtain ⟨before,after,hBookBefore,hBookAfter,hBefore,hAfter⟩ := hStress θ
  obtain ⟨_,_,_,_,_,_,_,hSlab⟩ := hEst
  obtain ⟨hSlabBefore,_,hSlabAfter,hFlights,_⟩ := hSlab θ
  obtain ⟨_,_,hFirst,hSecond,_,_,_⟩ := hFlights
  have hMargins := main_opening_clockBounds s hS hn ht
  refine ⟨before,after,hBookBefore,hBookAfter,?_,?_⟩
  · intro a ha
    obtain ⟨σ,hσ,ha',⟨D⟩⟩ := hBefore a ha
    have hDate : a/S ∈ Icc (-2 : ℝ) 5 := ⟨
      (le_div_iff₀ hS).2 (by linarith [ha.1]),
      (div_le_iff₀ hS).2 (by linarith [ha.2,hMargins.2])⟩
    obtain ⟨hCont,hFlat⟩ := lab_reached_scaled_slice hS hDate hSlabBefore hFirst hNear
    exact ⟨σ,hσ,resolvedHistory_of_uniform_stress before ha' D.measurable_envelope hS₁ hd ho hδ
      hCont hFlat hC hStrict D.price D.rows D.dense D.measured⟩
  · intro input hInput a ha
    obtain ⟨σ,hσ,ha',⟨D⟩⟩ := hAfter input hInput a ha
    have hDate : a/S ∈ Icc (t/S) 5 := ⟨div_le_div_of_nonneg_right ha.1 hS.le,
      (div_le_iff₀ hS).2 (by linarith [ha.2,lab_terminal_second_le s hS hn])⟩
    obtain ⟨hCont,hFlat⟩ := lab_reached_scaled_slice hS hDate hSlabAfter hSecond hNear
    exact ⟨σ,hσ,resolvedHistory_of_uniform_stress after ha' D.measurable_envelope hS₁ hd ho hδ
      hCont hFlat hC hStrict D.price D.rows D.dense D.measured⟩

/-- A carrier choice that is made before the opening and the restart. A
single selected first development is used for every admitted second flight. -/
structure LabCarrierSelection (c : Constants) (S Q A C η δ : ℝ) where
  first : (u : CarrierData) → CarrierInput S Q A u → ℝ → Development
  second : (u : CarrierData) → (hu : CarrierInput S Q A u) →
    (τ : ℝ) → τ ∈ Icc (-2 : ℝ) 5 →
    (v : CarrierData) → RestartInput S η v → ℝ → Development
  estimates : ∀ u hu τ hτ v hv,
    QG.Canonical.CarrierEstimates c S Q C δ τ u v (first u hu) (second u hu τ hτ v hv)

private theorem lab_opening_scaled_mem {S t : ℝ} {n : ℕ} (s : Program)
    (hS : 0 < S) (hn : 4 ≤ n) (ht : |t-offer s S n| ≤ 0.01*cell S n) :
    t/S ∈ Icc (-2 : ℝ) 5 := by
  have hMargins := main_opening_clockBounds s hS hn ht
  have hd : 0 < cell S n := div_pos (link_bounds hS hn).1 (by norm_num)
  exact ⟨(le_div_iff₀ hS).2 (by linarith [hMargins.1]),
    (div_le_iff₀ hS).2 (by linarith [hMargins.2])⟩

/-- Choose a single price and conserved carrier selection before reading
the applied stress of either the main preparations or the dated shots. -/
theorem eventually_labCarrierSelection (c : Constants) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hslow : subpower atTop physicalS (fun j => (n j : ℝ)) 0)
    {A outer : ℝ} (hA : 0 ≤ A) :
    ∃ C > A, 3584 * Real.pi * outer^2 / 3 ≤ C ∧
      ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop,
          η j ≤ δ j ∧ 4 ≤ n j ∧ δ j ≤ 3/5 ∧
          physicalS j ^ (-1 + δ j) ≤ 3/16 ∧
          C*c.G*physicalS j ^ (-0.4 : ℝ)*(physicalS j / cell (physicalS j) (n j))^2 < 1/10 ∧
          Nonempty (LabCarrierSelection c (physicalS j) (physicalS j * carrier j) A C (η j) (δ j)) := by
  let A' := max A (3584 * Real.pi * outer^2 / 3)
  obtain ⟨C,hCA,hSource⟩ := exists_carrierEstimates_on_lab_diagonal c (hA.trans (le_max_left _ _) : 0 ≤ A')
  refine ⟨C,(le_max_left _ _).trans_lt hCA,(le_max_right _ _).trans hCA.le,fun η hη => ?_⟩
  obtain ⟨δ,hδ,hEventually⟩ := hSource η hη
  have hδ₀ : Tendsto δ atTop (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hNear := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.4)).comp hS).eventually_le_const
    (by norm_num : (0 : ℝ) < 3/16)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hEventually,hn.eventually (eventually_ge_atTop 4),hδ₀.eventually_le_const (by norm_num : (0 : ℝ) < 3/5),
    hNear,eventually_strict_resolved_price hn hslow (C*c.G)] with j hPair hj hδj hNear hStrict
  have hS₁ : 1 ≤ physicalS j := by unfold physicalS; exact one_le_pow₀ (by norm_num)
  have hS₀ : 0 < physicalS j := zero_lt_one.trans_le hS₁
  have hε : physicalS j ^ (-1 + δ j) ≤ 3/16 :=
    (Real.rpow_le_rpow_of_exponent_le hS₁ (by linarith : -1 + δ j ≤ -0.4)).trans hNear
  obtain ⟨hηj,hExists⟩ := hPair
  let first := fun u hu =>
    Classical.choose (hExists u (lab_carrierInput_mono hS₁ (le_max_left _ _) hu))
  have hFirst (u) (hu : CarrierInput (physicalS j) (physicalS j * carrier j) A u) :=
    Classical.choose_spec (hExists u (lab_carrierInput_mono hS₁ (le_max_left _ _) hu))
  let second := fun u hu τ hτ v hv => Classical.choose (hFirst u hu τ hτ v hv)
  let D : LabCarrierSelection c (physicalS j) (physicalS j * carrier j) A C (η j) (δ j) :=
    ⟨first, second, fun u hu τ hτ v hv => Classical.choose_spec (hFirst u hu τ hτ v hv)⟩
  exact ⟨hηj, hj, hδj, hε, hStrict, ⟨D⟩⟩

/-- Choose the comparison price before the vanishing restart tolerance. The geometric
comparison supplies both conserved flights on one dyadic comparison. The stress estimates
use only the two selected developments. -/
theorem eventually_labComparison_of_reachedStress {c : Constants} {x : Realized c}
    {w : Field x} {ι : Type} [Fintype ι] (R : Smoothing) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hslow : subpower atTop physicalS (fun j => (n j : ℝ)) 0)
    {A outer : ℝ} (hA : 0 ≤ A) (ho : 0 < outer) :
    ∃ C > A, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ δ j ∧
          let S := physicalS j
          let Q := S * carrier j
          ∃ D : LabCarrierSelection c S Q A C (η j) (δ j),
            ∀ T : Installation w ι,
              (∀ s t, |t-offer s S (n j)| ≤ 0.01*cell S (n j) →
                ∀ u (hu : CarrierInput S Q A u) v (hv : RestartInput S (η j) v)
                  (ht : t/S ∈ Icc (-2 : ℝ) 5),
                    LabStressOnCarrierPair T R (n j) S C (δ j) s t
                      (D.first u hu) (D.second u hu (t/S) ht v hv)) →
              QG.Canonical.Lab.comparison T R j (n j) A outer C (η j) (δ j) := by
  obtain ⟨C, hCA, hC, hSelect⟩ := eventually_labCarrierSelection c (outer := outer) hn hslow hA
  refine ⟨C, hCA, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hStages⟩ := hSelect η hη
  refine ⟨δ, hδ, hStages.mono fun j ⟨hηj, hj, hδj, hε, hStrict, ⟨D⟩⟩ => ?_⟩
  refine ⟨hηj,D,fun T hStress => ?_⟩
  apply labComparison_of_reachedStress T R hj ho hδj hε hC hStrict
  dsimp only
  intro s t ht u v hu hv
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hDate := lab_opening_scaled_mem s hS hj ht
  exact ⟨D.first u hu,D.second u hu _ hDate v hv,D.estimates u hu _ hDate v hv,hStress s t ht u hu v hv hDate⟩

end QG.Scalar.Laboratory
