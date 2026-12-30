import QG.Scalar.Fields.Probes.Moments.ResponseMarkedOccupiedMoment
import QG.Scalar.Fields.Probes.Moments.ResponseFixedBodyMoment
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedUnitary

/-! The original inverse occupied column on the actual moving and defect rows. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BindingRanges (Vacancy)

namespace QG.Scalar.Fields

open QG.Scalar.Binding QG.Scalar.Microscopic
open RadialEmissionBank (PhysicalSources FactorInputs)
open MovingShiftGraph (kineticBand oldWeight)
open MovingVacancyGeometry (defectReference oldStrip lateStrip)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private fillingPrice fillingPrice_pos from QG.Scalar.Fields.Probes.Moments.ResponseMovingAttachedMoment
open private clipped_leg_le_four from QG.Scalar.Fields.Probes.Moments.ResponseFixedBodyMoment
open private clipped_fixes_of_wave markedMomentPrice markedMomentPrice_nonneg
  from QG.Scalar.Fields.Probes.Moments.ResponseMarkedOccupiedMoment
open private response_clipped_cut_wave from QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private scale_le_dyad from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
open private activeAttachment from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option maxHeartbeats 1400000

private theorem vacancy_moment_bound {c : Constants} {x : Realized c} {I : Set ℝ}
    (V : Vacancy x I) {v : x.H.E} (hv : V.reads v) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      responseMomentObservable.value n k ≤ 24 := by
  by_cases hn : n = 5 ∨ n = 6
  · have hN : (n : ℝ) ≤ 6 := by rcases hn with rfl | rfl <;> norm_num
    refine Eventually.of_forall fun k _ _ => ?_
    change (∑ i, responseRemovalLeg (k i)) ≤ _
    calc
      _ ≤ ∑ _ : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ => clipped_leg_le_four (k i)
      _ = (n : ℝ) * 4 := by simp [nsmul_eq_mul]
      _ ≤ 24 := by linarith only [hN]
  · filter_upwards [hv.1 n (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

private def movingMomentCoefficient (c : Constants) {b : Radius} (p : Body.Calibration b) : ℝ :=
  (8 * (2 : ℝ) ^ (8 / 15 : ℝ)) / c.length + fillingPrice p / c.length ^ (23 / 15 : ℝ)

private theorem movingMomentCoefficient_nonneg (c : Constants) {b : Radius}
    (p : Body.Calibration b) : 0 ≤ movingMomentCoefficient c p := by
  have := (fillingPrice_pos p).le
  have : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  unfold movingMomentCoefficient
  positivity

private theorem original_attachment_moment {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {first : ℕ}
    (T : MovingRowSet.Supply p first C τ) (hτ : τ ≤ 1 / 2)
    (a : Cell) (v : MovingCellCoefficients.State a c first (MovingDigitSupply.digits a.scaleIndex)) :
    let u := MovingRowSet.attachment x T a v
    let M := movingMomentCoefficient c p * 4 ^ (23/15 : ℝ) * r a.dyad ^ (23/15 : ℝ)
    (responseMomentObservable.spectral S).P (Iic M) u = u := by
  intro u M
  dsimp only [u, MovingRowSet.attachment]
  split
  · rename_i h
    unfold activeAttachment
    apply clipped_fixes_of_wave S hF
    intro n
    have hW := response_moving_attached_wave_budget x (T.family a.scaleIndex h.1) ⟨a,rfl,h.2⟩
      (MovingDigitSupply.digits_pos a.scaleIndex) (T.margin a h.1) (Or.inl T.start) hτ
      (MovingPhysicalBlocks.raw_blocks x (T.family a.scaleIndex h.1) ⟨a,rfl,h.2⟩
        (MovingDigitSupply.digits_pos a.scaleIndex) (T.margin a h.1) (T.start.trans h.1)) v n
    filter_upwards [hW] with k hk σ hn
    have hs : 0 ≤ a.scale := by
      change 0 ≤ (a.scaleIndex : ℝ)^4
      positivity
    have hPrice := Real.rpow_le_rpow hs (scale_le_dyad (T.start.trans h.1))
      (by norm_num : (0 : ℝ) ≤ 23/15)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (zero_le_one.trans (r_one_le _))] at hPrice
    exact (hk σ hn).2.trans (by
      simpa only [M, movingMomentCoefficient, mul_assoc] using
        mul_le_mul_of_nonneg_left hPrice (movingMomentCoefficient_nonneg c p))
  · exact map_zero ((responseMomentObservable.spectral S).P (Iic M))

/-- One finite overlap bound for the physical bands of all old
cosine columns, including the five- and six-leg defects. -/
theorem response_old_weight_band_multiplicity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ N : ℕ, BandMultiplicity (fun j => Icc (a * oldWeight j) (b * oldWeight j)) (N : ℝ) := by
  let x := a ^ (3/5 : ℝ)
  let y := b ^ (3/5 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hb := ha.le.trans hab
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (y / x) (show 1 < (2 : ℝ) by norm_num)
  have hd : BandMultiplicity (fun j => Icc (x * r j) (y * r j)) (N : ℝ) :=
    ClockBlocks.dyadicBandMultiplicity (fun j => x * r j) (fun j => y * r j) hx
      (by simpa only [mul_comm x] using (div_lt_iff₀ hx).mp hN)
      (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨N, fun I e => ?_⟩
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hd I (e ^ (3/5 : ℝ)))
  by_cases he : e ∈ Icc (a * oldWeight j) (b * oldWeight j)
  · have hr := zero_le_one.trans (r_one_le j)
    have hw : 0 ≤ oldWeight j := Real.rpow_nonneg hr _
    have he₀ : 0 ≤ e := (mul_nonneg ha.le hw).trans he.1
    have hPow : oldWeight j ^ (3/5 : ℝ) = r j := by
      rw [oldWeight, ← Real.rpow_mul hr, show (5/3 : ℝ) * (3/5) = 1 by norm_num, Real.rpow_one]
    have hlo := Real.rpow_le_rpow (mul_nonneg ha.le hw) he.1 (by norm_num : (0 : ℝ) ≤ 3/5)
    have hhi := Real.rpow_le_rpow he₀ he.2 (by norm_num : (0 : ℝ) ≤ 3/5)
    rw [Real.mul_rpow ha.le hw, hPow] at hlo
    rw [Real.mul_rpow hb hw, hPow] at hhi
    have h : e ^ (3/5 : ℝ) ∈ Icc (x * r j) (y * r j) := ⟨hlo, hhi⟩
    simp only [Set.indicator_of_mem he, Set.indicator_of_mem h, le_refl]
  · rw [Set.indicator_of_notMem he]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The ordinary energy witness in the same Cartesian shell
representation used for the clipped moment and its synthesis. -/
def responseOldColumnEnergy (c : Constants) : ShellObservable ℝ where
  value n k := ((ShellObservable.charge c.hbar).value n k).1
  measurable n := measurable_fst.comp ((ShellObservable.charge c.hbar).measurable n)
  perm n π k := congrArg Prod.fst ((ShellObservable.charge c.hbar).perm n π k)

private theorem oldColumnEnergy_projection {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {U : Set ℝ} (hU : MeasurableSet U)
    (v : x.H.E) : ((responseOldColumnEnergy c).spectral S).P U v = x.F.energy.P U v := by
  rw [hF, ← boundedInd _ hU, ← boundedInd _ hU]
  apply S.ext
  intro n
  have hP := ((S.energy_graph (indBB hU).1 _ _).mp
    (graphBounded (S.fock c.hbar).energy (indBB hU) v)) n
  filter_upwards [(responseOldColumnEnergy c).spectral_bounded S (indBB hU) n v, hP]
    with k h₁ h₂
  exact h₁.trans h₂.symm

/-- The reserve's chosen attachment comes with the clipped projector price
in either of the two installed tables, including the marked reindexing. -/
private theorem reserve_attachment_moment {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ) (hτ : τ ≤ 1 / 2) :
    ∃ B ≥ (0 : ℝ), ∀ (a : Cell) (v : (OccupiedSynthesis.E c n a).E),
      (responseMomentObservable.spectral S).P (Iic (B * r a.dyad ^ (23/15 : ℝ)))
        (D.attachment a v) = D.attachment a v := by
  cases D with
  | original T =>
    refine ⟨movingMomentCoefficient c p * 4 ^ (23/15 : ℝ), by
      have := movingMomentCoefficient_nonneg c p
      positivity, ?_⟩
    exact original_attachment_moment S hF T.supply hτ
  | marked T =>
    refine ⟨markedMomentPrice c p * 4 ^ (23/15 : ℝ), by
      have := markedMomentPrice_nonneg c p
      positivity, ?_⟩
    intro a v
    exact response_marked_attachment_moment S hF T.schedule a (OccupiedReserve.reindex T a v)

section Old

variable {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
  {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}
  (D : OccupiedReserve x p n C τ)
  (A : ∀ a : Cell, Between x.H (OccupiedSynthesis.E c n a))
  (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
    ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
  {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

local notation "V" => OccupiedColumn.Reserve.column D A hA H

include hF in
private theorem old_column_moment (hτ : τ ≤ 1 / 2) :
    ∃ M ≥ (0 : ℝ), ∀ (j : ℕ) (v : x.H.E),
      (responseMomentObservable.spectral S).P (Iic (M * r j ^ (23/15 : ℝ))) ((V j).second v) =
        (V j).second v := by
  obtain ⟨B, hB, hAttachment⟩ := reserve_attachment_moment S hF D hτ
  refine ⟨max B 24, le_trans hB (le_max_left _ _), ?_⟩
  intro j v
  let M := max B 24 * r j ^ (23/15 : ℝ)
  let P := (responseMomentObservable.spectral S).P (Iic M)
  let u := (V j).root v
  have hr := r_one_le j
  have hPow := Real.rpow_nonneg (zero_le_one.trans hr) (23/15 : ℝ)
  have hGood := OccupiedSynthesis.Reserve.good_hasSum D A hA j (Q j v)
  have hCell (a : Cell) : P (if a.dyad = j then D.attachment a (A a (Q j v))
      else 0) = (if a.dyad = j then D.attachment a (A a (Q j v)) else 0) := by
    split_ifs with ha
    · have hw := hAttachment a (A a (Q j v))
      rw [ha] at hw
      let C := responseMomentObservable.spectral S
      let K := Iic (B * r j ^ (23/15 : ℝ))
      have hsub : K ⊆ Iic M :=
        Iic_subset_Iic.mpr (mul_le_mul_of_nonneg_right (le_max_left B 24) hPow)
      let w := D.attachment a (A a (Q j v))
      change C.P (Iic M) w = w
      change C.P K w = w at hw
      calc
        _ = C.P (Iic M) (C.P K w) := congrArg (C.P (Iic M)) hw.symm
        _ = _ := by
          change (C.P (Iic M) * C.P K) w = w
          rw [← C.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hsub, hw]
    · exact map_zero P
  have hMoving := ((hGood.mapL P).congr_fun (fun a => (hCell a).symm)).unique hGood
  have hDefect : P (OccupiedBank.reserve p H j u) = OccupiedBank.reserve p H j u := by
    apply clipped_fixes_of_wave S hF
    intro n
    filter_upwards [vacancy_moment_bound _ (OccupiedBank.reads p H j u) n] with k hk σ hn
    exact (hk σ hn).trans ((le_max_right B 24).trans
      (le_mul_of_one_le_right (hB.trans (le_max_left B 24)) (Real.one_le_rpow hr (by norm_num))))
  change P ((V j).second v) = (V j).second v
  rw [OccupiedColumn.Reserve.split D A hA H, map_add, hMoving, hDefect]

/-- The common ordinary band covers the entire completed occupied column. -/
def response_old_occupied_column_band :
    MovingShiftGraph.HeadBand x (fun j v => (V j).second v) oldWeight := by
  let B := OccupiedColumn.Reserve.oldBand D A hA H
  refine ⟨B.lower, B.upper, B.lower_pos, B.lower_le_upper, ?_⟩
  intro j v
  have hv := B.fixes j ((V j).second v)
  have hs : OccupiedBlocks.oldProjector V j ((V j).second v) = (V j).second v := by
    change (V j).second ((V j).second.adjoint ((V j).second v)) = _
    rw [show (V j).second.adjoint ((V j).second v) = Q j v from
      DFunLike.congr_fun (V j).second_initial v]
    exact DFunLike.congr_fun (V j).second_supported v
  simpa only [hs] using hv

include hF in
/-- Both maximal graphs of the complete old occupied column at the
original dyad price. The clipped projection is on the Cartesian shells. -/
theorem response_old_occupied_column_mixed_price (hτ : τ ≤ 1 / 2) :
    ∃ K ≥ (1 : ℝ), ∀ (j : ℕ) (v : x.H.E),
      let u := (V j).second v
      let price := K * r j ^ (23/15 : ℝ)
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) u z ∧
        ResponseMomentGraph S 2 u m ∧ ‖z‖ ≤ price * ‖u‖ ∧ ‖m‖ ≤ price * ‖u‖ := by
  let B := response_old_occupied_column_band D A hA H
  let a := c.mass * B.upper
  have ha : 0 ≤ a := mul_nonneg (mass_pos c).le (B.lower_pos.le.trans B.lower_le_upper)
  obtain ⟨M, hM, hMoment⟩ := old_column_moment S hF D A hA H hτ
  let H₀ := (1 + a) ^ (1/2 : ℝ)
  let K := 1 + H₀ + M
  have hH : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  refine ⟨K, by dsimp only [K]; linarith only [hH, hM], ?_⟩
  intro j v u price
  let α : ℝ := 23/15
  let E := (S.fock c.hbar).energy
  have hr := r_one_le j
  have hr₀ := zero_le_one.trans hr
  have hR : 1 ≤ r j ^ α := Real.one_le_rpow hr (by norm_num [α])
  have hScale : 1 ≤ oldWeight j := Real.one_le_rpow hr (by norm_num)
  have hBand : x.F.energy.P (kineticBand c B.lower B.upper (oldWeight j)) u = u := B.fixes j v
  have hCap : ∀ᵐ e ∂E.law u, e ≤ a * oldWeight j := by
    have h := response_projection_supported x.F.energy (F := kineticBand c B.lower B.upper (oldWeight j))
      measurableSet_Icc u
    rw [hBand, hF] at h
    exact h.mono fun _ he => he.2
  have hDom : ∀ᵐ e ∂E.law u,
      ‖powerSymbol (1/2) e‖ ≤ (H₀ * r j ^ α) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hCap, positiveAE (S.energyScale c.quantum).nonnegative u] with e he he₀
    simp only [Pi.one_apply, norm_one, mul_one, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    calc
      _ ≤ ((1 + a) * oldWeight j) ^ (1/2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by rw [add_mul, one_mul]; linarith) (by norm_num)
      _ = H₀ * r j ^ (5/6 : ℝ) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 1 + a) (zero_le_one.trans hScale),
          oldWeight, ← Real.rpow_mul hr₀, show (5/3 : ℝ) * (1/2) = 5/6 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num [α])) hH
  obtain ⟨z, hz, hzn⟩ := graphOfDomination (powerMeas (1/2)) bbOne.1 (graphOne E u)
    (mul_nonneg hH (Real.rpow_nonneg hr₀ α)) hDom
  have hRows : ∀ n, ∀ᵐ k ∂volume, responseMomentObservable.value n k ≤ M * r j ^ α ∨ S.wave n u k = 0 := by
    intro n
    have hw := response_clipped_cut_wave S hF (M * r j ^ α) n u
    rw [show (responseMomentObservable.spectral S).P (Iic (M * r j ^ α)) u = u from hMoment j v, hF] at hw
    filter_upwards [hw] with k hk
    change S.wave n u k = (if responseMomentObservable.value n k ≤ M * r j ^ α then S.wave n u k else 0) at hk
    by_cases hd : responseMomentObservable.value n k ≤ M * r j ^ α
    · exact Or.inl hd
    · exact Or.inr (by simpa only [ite_eq_right hd] using hk)
  obtain ⟨m, hm, hmn⟩ := response_momentGraph_of_support S 2 u hRows
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1 + M * r j ^ α)] at hmn
  refine ⟨z, m, hz, hm, hzn.trans ?_, hmn.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hM]) (by positivity)) (norm_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change 1 + M * r j ^ α ≤ K * r j ^ α
    dsimp only [K]
    have h := mul_nonneg hH (Real.rpow_nonneg hr₀ α)
    linarith only [hR, h]

variable {f : Factors x} {S₀ : PhysicalSources x} {E₀ : FactorInputs S₀}
  (clock : PhysicalClockFactor.Inputs E₀ f)
  (cov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
  (covQ : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) (Q j))
  (late : MovingPhysicalLevels.HeadVacancyOrthogonal p .late (defectReference p) Q)
  (hOcc : f.occupied = OccupiedColumn.Reserve.occupy D A hA H cov covQ late)
  (hQ : ∀ j, PhysicalClockFactor.Q clock j = Q j)

include hOcc hQ in
/-- The inverse occupied map on any vector in the original late source. -/
theorem response_initial_occupied_column_eq (j : ℕ) (v : x.H.E)
    (hv : PhysicalClockFactor.Q clock j v = v) :
    f.occupied.symm v = (V j).second v := by
  rw [hQ] at hv
  rw [hOcc]
  exact (congrArg (OccupiedColumn.Reserve.occupy D A hA H cov covQ late).symm hv.symm).trans
    (OccupiedColumn.Reserve.inverse D A hA H cov covQ late j v)

include hOcc hQ in
/-- The false clock branch is the old completed head on the actual
cosine input. The original occupied inverse supplies the identification. -/
theorem response_initial_cosine_column_eq (j : ℕ) (u : x.H.E) :
    response_initialClockColumn clock u (j, false) =
      (V j).second (PhysicalClockFactor.cosine clock j u) :=
  response_initial_occupied_column_eq D A hA H clock cov covQ late hOcc hQ j _
    (DFunLike.congr_fun (PhysicalClockFactor.block clock j).source_cosine u)

include hOcc hQ in
/-- The support is the countable same-dyad sum of the original attached
moving rows and the physical five- or six-leg defect at its exact window. -/
theorem response_initial_cosine_old_rows (j : ℕ) (u : x.H.E) :
    ∃ moved defect : x.H.E,
      HasSum (fun a : Cell => if a.dyad = j then
        D.attachment a (A a (Q j (PhysicalClockFactor.cosine clock j u)))
        else 0) moved ∧
      (MovingVacancyBanks.bank x (oldStrip p) lateStrip (defectReference p) (.defect j)).reads defect ∧
      response_initialClockColumn clock u (j, false) = moved + defect := by
  let v := PhysicalClockFactor.cosine clock j u
  refine ⟨OccupiedSynthesis.Reserve.good D A hA j (Q j v),
    OccupiedBank.reserve p H j ((V j).root v), OccupiedSynthesis.Reserve.good_hasSum D A hA j _,
    OccupiedBank.reads p H j _, ?_⟩
  rw [response_initial_cosine_column_eq D A hA H clock cov covQ late hOcc hQ,
    OccupiedColumn.Reserve.split D A hA H]

include hOcc hQ in
def response_initial_cosine_band :
    MovingShiftGraph.HeadBand x (fun j v => response_initialClockColumn clock v (j, false)) oldWeight := by
  let B := response_old_occupied_column_band D A hA H
  refine ⟨B.lower, B.upper, B.lower_pos, B.lower_le_upper, ?_⟩
  intro j v
  rw [response_initial_cosine_column_eq D A hA H clock cov covQ late hOcc hQ]
  exact B.fixes j _

include hF in
/-- The completed old occupied carrier has bounded dyadic overlap. -/
theorem response_old_occupied_column_carrier :
    ∃ (band : ℕ → Set ℝ) (N : ℕ), (∀ j, MeasurableSet (band j)) ∧
      (∀ j v, ((responseOldColumnEnergy c).spectral S).P (band j)
        ((V j).second v) = (V j).second v) ∧
      (∀ (I : Finset ℕ) n (k : Shell n),
        ∑ j ∈ I, ‖ind (band j) ((responseOldColumnEnergy c).value n k)‖^2 ≤ (N : ℝ)) := by
  let B := response_old_occupied_column_band D A hA H
  let lo := c.mass * B.lower
  let hi := c.mass * B.upper
  let band (j : ℕ) := Icc (lo * oldWeight j) (hi * oldWeight j)
  obtain ⟨N, hN⟩ := response_old_weight_band_multiplicity
    (mul_pos (mass_pos c) B.lower_pos) (mul_le_mul_of_nonneg_left B.lower_le_upper (mass_pos c).le)
  refine ⟨band, N, fun _ => measurableSet_Icc, ?_, ?_⟩
  · intro j v
    rw [oldColumnEnergy_projection S hF measurableSet_Icc]
    exact B.fixes j v
  · intro I n k
    let e := (responseOldColumnEnergy c).value n k
    refine le_trans ?_ (hN I e)
    apply Finset.sum_le_sum
    intro j _
    change ‖ind (band j) e‖^2 ≤ (band j).indicator (fun _ => (1 : ℝ)) e
    by_cases he : e ∈ band j
    · simp [ind, he]
    · simp [ind, he]

include hF hOcc hQ in
/-- The cosine carrier is retained by a shell multiplier with bounded
overlap. This is the cosine part of the joint carrier hypothesis for
countable initial-clock synthesis. -/
theorem response_initial_cosine_carrier :
    ∃ (band : ℕ → Set ℝ) (N : ℕ), (∀ j, MeasurableSet (band j)) ∧
      (∀ j v, ((responseOldColumnEnergy c).spectral S).P (band j)
        (response_initialClockColumn clock v (j, false)) = response_initialClockColumn clock v (j, false)) ∧
      (∀ (I : Finset ℕ) n (k : Shell n),
        ∑ j ∈ I, ‖ind (band j) ((responseOldColumnEnergy c).value n k)‖^2 ≤ (N : ℝ)) := by
  obtain ⟨band, N, hBand, hFixed, hOverlap⟩ := response_old_occupied_column_carrier S hF D A hA H
  refine ⟨band, N, hBand, ?_, hOverlap⟩
  intro j v
  rw [response_initial_cosine_column_eq D A hA H clock cov covQ late hOcc hQ]
  exact hFixed j _

include hF hOcc hQ in
/-- The two graphs are measured in the literal false branch, without
changing the clock or replacing the occupied inverse by an ambient map. -/
theorem response_initial_cosine_mixed_price (hτ : τ ≤ 1 / 2) :
    ∃ K ≥ (1 : ℝ), ∀ (j : ℕ) (v : x.H.E),
      let u := response_initialClockColumn clock v (j, false)
      let price := K * r j ^ (23/15 : ℝ)
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) u z ∧
        ResponseMomentGraph S 2 u m ∧ ‖z‖ ≤ price * ‖u‖ ∧ ‖m‖ ≤ price * ‖u‖ := by
  obtain ⟨K, hK, hGraph⟩ := response_old_occupied_column_mixed_price S hF D A hA H hτ
  refine ⟨K, hK, fun j v => ?_⟩
  simpa only [response_initial_cosine_column_eq D A hA H clock cov covQ late hOcc hQ] using
    hGraph j (PhysicalClockFactor.cosine clock j v)

end Old

end QG.Scalar.Fields
