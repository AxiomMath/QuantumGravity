import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseMovingAttachedMoment

/-! The clipped moment on the fixed body rows of the first inverse raise. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Fields

open QG.Scalar.Binding
open private section_energy_partition rowFrequency_nonneg from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
open private clipped_leg_le from QG.Scalar.Fields.Probes.Moments.ResponseMovingAttachedMoment
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

private theorem clipped_leg_le_four (q : Space3) : responseRemovalLeg q ≤ 4 := by
  unfold responseRemovalLeg
  split
  · rename_i h
    calc
      _ ≤ (2 : ℝ) ^ (23 / 15 : ℝ) := Real.rpow_le_rpow (norm_nonneg q) h (by norm_num)
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  · norm_num

private def fixedBodySoftPrice (c : Constants) : ℝ :=
  (2 / c.length) ^ (8 / 15 : ℝ) / c.length

/-- On a literal marked section the non-hard residual legs cost a power
of the soft-frequency edge times the ordinary cap. The hard and marker
legs have a bounded total count. -/
private theorem response_fixed_section_clipped {b : Radius} (p : Body.Calibration b)
    {c : Constants} {x : Realized c} {m n : ℕ} (hm : 1 ≤ m)
    {copy hard : Bool} {U : Set ℝ} {g : Space3 → Sector n} {w : Shell (n + 3)}
    {σ : Spins (n + 3)} (h : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0)
    {B : ℝ} (hEnergy : Body.energy c w ≤ B * (scale m) ^ (5 / 3 : ℝ)) :
    responseMomentObservable.value (n + 3) w ≤
      (48 + fixedBodySoftPrice c * B) * (scale m) ^ (23 / 15 : ℝ) := by
  classical
  let A := scale m
  have hA : 1 ≤ A := one_le_pow₀ (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  have hA₀ := zero_lt_one.trans_le hA
  have hlength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  obtain ⟨π, _, hr, _⟩ := MarkerRows.sectionWave_witness p h
  let k : Shell n := w ∘ π ∘ Fin.castAdd 3
  let t : Shell 3 := fun i => w (π (Fin.natAdd n i))
  have hOcc : (Body.num c k (Body.hardBand A) : ℝ) ≤ 9 := by
    have hh := hr.2.2.2.2.2.2
    cases hard
    · simp only [Bool.false_eq_true, ↓reduceIte] at hh
      have hz : Body.num c k (Body.hardBand A) = 0 := hh.2.1
      simp [hz]
    · simp only [ite_true] at hh
      have hcount : Body.num c k (Body.hardBand A) = 8 ∨ Body.num c k (Body.hardBand A) = 9 := hh.1
      rcases hcount with hcount | hcount <;> norm_num [hcount]
  let edge := (2 / c.length) * A ^ (-1 / 4 : ℝ)
  let Q := edge ^ (8 / 15 : ℝ) / c.length
  have hEdge : 0 ≤ edge := by unfold edge; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hFreq (i : Fin n) (hh : frequency c (k i) ∉ Body.hardBand A) :
      min 2 ‖k i‖ ≤ edge := by
    have hω : frequency c (k i) ≤ 2 * A ^ (-1 / 4 : ℝ) := by
      have hpow : 0 ≤ A ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hA₀.le _
      rcases hr.2.2.2.2.1 i with hl | hf | ⟨_, hd | ⟨_, hs⟩⟩
      · have hsmall := Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 4)
        exact hl.2.trans (hsmall.trans (by linarith only [hpow]))
      · exact hf.2.trans (by linarith only [hpow])
      · exact (hh hd).elim
      · have hsec : frequency c (k i) - A ^ (-3 / 5 : ℝ) ≤ A ^ (-3 / 5 : ℝ) / 30 :=
          (abs_le.mp hs).2
        have hsmall := Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (-3 / 5 : ℝ) ≤ -1 / 4)
        linarith only [hsec, hsmall, hpow]
    apply (min_le_right _ _).trans
    have hω' : ‖k i‖ ≤ (2 * A ^ (-1 / 4 : ℝ)) / c.length :=
      (le_div_iff₀ hlength).mpr (by simpa only [frequency, mul_comm] using hω)
    exact hω'.trans_eq (by unfold edge; ring)
  have hLeg (i : Fin n) : responseRemovalLeg (k i) ≤
      (if frequency c (k i) ∈ Body.hardBand A then (4 : ℝ) else 0) + Q * frequency c (k i) := by
    split
    · exact (clipped_leg_le_four _).trans (le_add_of_nonneg_right (mul_nonneg hQ (rowFrequency_nonneg c _)))
    · rename_i hh
      rw [zero_add]
      exact clipped_leg_le c _ hEdge (hFreq i hh)
  have hCountSum : (∑ i, if frequency c (k i) ∈ Body.hardBand A then (4 : ℝ) else 0) =
      (Body.num c k (Body.hardBand A) : ℝ) * 4 := by
    classical
    rw [← Finset.sum_filter]
    simp [Body.num, nsmul_eq_mul]
  have hBody : Body.energy c k ≤ B * A ^ (5 / 3 : ℝ) := by
    have hsplit := section_energy_partition c w π
    have htail : 0 ≤ ∑ i : Fin 3, frequency c (t i) :=
      Finset.sum_nonneg fun i _ => rowFrequency_nonneg c _
    change Body.energy c w = Body.energy c k + _ at hsplit
    linarith only [hEnergy, hsplit, htail]
  have hK : (∑ i, responseRemovalLeg (k i)) ≤ 36 + Q * (B * A ^ (5 / 3 : ℝ)) := by
    calc
      _ ≤ _ := Finset.sum_le_sum fun i _ => hLeg i
      _ = (Body.num c k (Body.hardBand A) : ℝ) * 4 + Q * Body.energy c k := by
        rw [Finset.sum_add_distrib, hCountSum, ← Finset.mul_sum]
        rfl
      _ ≤ _ := add_le_add (by linarith only [hOcc]) (mul_le_mul_of_nonneg_left hBody hQ)
  have hT : (∑ i, responseRemovalLeg (t i)) ≤ 12 := by
    calc
      _ ≤ ∑ _ : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun i _ => clipped_leg_le_four (t i)
      _ = _ := by norm_num
  have hSplit : responseMomentObservable.value (n + 3) w =
      (∑ i, responseRemovalLeg (k i)) + (∑ i, responseRemovalLeg (t i)) := by
    change (∑ i, responseRemovalLeg (w i)) = _
    rw [← Equiv.sum_comp π (fun i => responseRemovalLeg (w i)), Fin.sum_univ_add]
    rfl
  have hQeq : Q * (B * A ^ (5 / 3 : ℝ)) = fixedBodySoftPrice c * B * A ^ (23 / 15 : ℝ) := by
    unfold Q edge fixedBodySoftPrice
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA₀.le _), ← Real.rpow_mul hA₀.le]
    have hpow : A ^ (-1 / 4 * (8 / 15) : ℝ) * A ^ (5 / 3 : ℝ) = A ^ (23 / 15 : ℝ) := by
      rw [← Real.rpow_add hA₀]
      norm_num
    rw [← hpow]
    ring
  have hPrice : 1 ≤ A ^ (23 / 15 : ℝ) := Real.one_le_rpow hA (by norm_num)
  rw [hSplit, add_mul]
  linarith only [hK, hT, hQeq, hPrice]

private theorem rowSpan_fixed_of_sections {b : Radius} (p : Body.Calibration b)
    {c : Constants} {x : Realized c} {m : ℕ} {copy : Bool} {U : Set ℝ}
    (P : Op x.H) {v : x.H.E} (hv : v ∈ rowSpan x p m copy U)
    (h : ∀ (v : x.H.E) (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
      (∀ k, k ≠ n + 3 → x.F.wave k v =ᵐ[volume] 0) →
      x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g → P v = v) :
    P v = v := by
  let A := P - (1 : Op x.H)
  let fixed := LinearMap.ker A.toLinearMap
  have hc : IsClosed (fixed : Set x.H.E) := A.isClosed_ker
  have hf : v ∈ fixed := by
    apply closure_minimal ?_ hc hv
    refine Submodule.span_le.mpr ?_
    rintro w ⟨n, g, hard, hw, hsec⟩
    change P w - w = 0
    rw [h w n g hard hw hsec, sub_self]
  exact sub_eq_zero.mp hf

/-- Above the common section-energy floor, both fixed body copies have
the maximal clipped moment graph at the original incident price. This
holds throughout each closed row span for arbitrary price sets. -/
theorem response_fixed_body_row_clipped_price {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {b : Radius} (p : Body.Calibration b) :
    ∃ first : ℕ, ∃ C > (0 : ℝ), ∀ m ≥ first, ∀ copy U (v : x.H.E),
      v ∈ rowSpan x p m copy U →
      ∃ y, ResponseMomentGraph S 2 v y ∧ ‖y‖ ≤ (C * (scale m) ^ (23 / 15 : ℝ)) * ‖v‖ := by
  obtain ⟨first, hEnclosure⟩ := exists_sectionEnergyEnclosure p x
  let B := 2 * p.κ ^ (-8 / 3 : ℝ)
  let K := 48 + fixedBodySoftPrice c * B
  have hlength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hK : 0 ≤ K := by unfold K B fixedBodySoftPrice; have := p.price.1; positivity
  refine ⟨max first 1, 1 + K, by positivity, ?_⟩
  intro m hm copy U v hv
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  have hA : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast hm₁ : (1 : ℝ) ≤ m)
  let R := K * (scale m) ^ (23 / 15 : ℝ)
  have hR : 0 ≤ R := mul_nonneg hK (Real.rpow_nonneg (zero_le_one.trans hA) _)
  let P := (responseMomentObservable.spectral S).P (Iic R)
  have hP : P v = v := by
    apply rowSpan_fixed_of_sections p P hv
    intro w n g hard hw hsec
    rw [hF] at hw hsec
    apply S.ext
    intro l
    have hproj := responseMomentObservable.spectral_event S (Iic R) measurableSet_Iic l w
    by_cases hl : l = n + 3
    · subst l
      filter_upwards [hproj, hsec] with k hk hs
      by_cases hzero : S.wave (n + 3) w k = 0
      · rw [hk, hzero, ite_self]
      · obtain ⟨σ, hσ⟩ := not_forall.mp
          (show ¬ ∀ σ, S.wave (n + 3) w k σ = 0 from fun h => hzero (funext h))
        have hne : Body.sectionWave p x (scale m) copy hard U g k σ ≠ 0 :=
          fun hz => hσ ((congrFun hs σ).trans hz)
        have hE : Body.energy c k ≤ B * (scale m) ^ (5 / 3 : ℝ) :=
          (hEnclosure m ((le_max_left _ _).trans hm) copy hard n U g k σ hne).2
        have hmem : responseMomentObservable.value (n + 3) k ∈ Iic R :=
          response_fixed_section_clipped p hm₁ hne hE
        rw [hk, ite_eq_left hmem]
    · filter_upwards [hproj, hw l hl] with k hk hz
      change S.wave l w k = 0 at hz
      rw [hk, hz, ite_self]
  have hSupp (n : ℕ) : ∀ᵐ k ∂volume,
      responseMomentObservable.value n k ≤ R ∨ S.wave n v k = 0 := by
    filter_upwards [responseMomentObservable.spectral_event S (Iic R) measurableSet_Iic n v] with k hk
    change S.wave n (P v) k = _ at hk
    rw [hP] at hk
    by_cases hs : responseMomentObservable.value n k ≤ R
    · exact Or.inl hs
    · exact Or.inr (hk.trans (ite_eq_right hs))
  obtain ⟨y, hy, hyn⟩ := response_momentGraph_of_support S 2 v hSupp
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1 + R)] at hyn
  have hPrice : 1 ≤ (scale m) ^ (23 / 15 : ℝ) := Real.one_le_rpow hA (by norm_num)
  refine ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  rw [add_mul, one_mul]
  exact add_le_add hPrice le_rfl

/-- In the same fixed body rows the ordinary half graph costs at most
order `5/6`, from the calibrated Cartesian energy enclosure. -/
private theorem response_fixed_body_row_half_price {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {b : Radius} (p : Body.Calibration b) :
    ∃ first : ℕ, ∃ C > (0 : ℝ), ∀ m ≥ first, ∀ copy U (v : x.H.E),
      v ∈ rowSpan x p m copy U →
      (S.fock c.hbar).energy.graphBound (1 / 2) v ((C * (scale m) ^ (5 / 6 : ℝ)) * ‖v‖) := by
  obtain ⟨first, hEnclosure⟩ := exists_sectionEnergyEnclosure p x
  let E := (S.fock c.hbar).energy
  let B := c.mass * (2 * p.κ ^ (-8 / 3 : ℝ))
  let C := (1 + B) ^ (1 / 2 : ℝ)
  have hB : 0 ≤ B := by unfold B; have := mass_pos c; have := p.price.1; positivity
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max first 1, C, hC, ?_⟩
  intro m hm copy U v hv
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  have hA : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast hm₁ : (1 : ℝ) ≤ m)
  have hA₀ := zero_le_one.trans hA
  let R := B * (scale m) ^ (5 / 3 : ℝ)
  have hP : E.P (Iic R) v = v := by
    apply rowSpan_fixed_of_sections p (E.P (Iic R)) hv
    intro w n g hard hw hs
    rw [hF] at hw hs
    rw [← boundedInd E measurableSet_Iic]
    apply S.ext
    intro l
    have hp := ((S.energy_graph (indBB (measurableSet_Iic (a := R))).1 _ _).mp
      (graphBounded E (indBB (measurableSet_Iic (a := R))) w)) l
    by_cases hl : l = n + 3
    · subst l
      filter_upwards [hp, hs] with k hk hSec
      rw [hk]
      by_cases hz : S.wave (n + 3) w k = 0
      · rw [hz, smul_zero]
      · obtain ⟨σ, hσ⟩ := not_forall.mp
          (show ¬ ∀ σ, S.wave (n + 3) w k σ = 0 from fun h => hz (funext h))
        have hn : Body.sectionWave p x (scale m) copy hard U g k σ ≠ 0 :=
          fun he => hσ ((congrFun hSec σ).trans he)
        have hEnergy := (hEnclosure m ((le_max_left _ _).trans hm) copy hard n U g k σ hn).2
        have hFree : (freeTotal c.hbar k).1 = c.mass * Body.energy c k := by
          rw [mul_comm c.mass, ← div_eq_iff (mass_pos c).ne']
          exact freeTotal_div_mass c k
        have hcap : (freeTotal c.hbar k).1 ≤ R := by
          rw [hFree, show R = c.mass * ((2 * p.κ ^ (-8 / 3 : ℝ)) * (scale m) ^ (5 / 3 : ℝ))
            by dsimp [R, B]; ring]
          exact mul_le_mul_of_nonneg_left hEnergy (mass_pos c).le
        simp [ind, hcap]
    · filter_upwards [hp, hw l hl] with k hk hz
      change S.wave l w k = 0 at hz
      rw [hk, hz, smul_zero]
  have hCap : ∀ᵐ e ∂E.law v, e ≤ R := by
    rw [← hP]
    exact response_projection_supported E measurableSet_Iic v
  have hUnit : 1 ≤ (scale m) ^ (5 / 3 : ℝ) := Real.one_le_rpow hA (by norm_num)
  refine graphOfDomination (powerMeas (1 / 2)) bbOne.1 (graphOne E v)
    (show 0 ≤ C * (scale m) ^ (5 / 6 : ℝ) by positivity) ?_
  filter_upwards [hCap, positiveAE (S.energyScale c.quantum).nonnegative v] with e he he₀
  have hBase : 1 + e ≤ (1 + B) * (scale m) ^ (5 / 3 : ℝ) := by
    rw [add_mul, one_mul]
    exact add_le_add hUnit he
  simp only [Pi.one_apply, norm_one, mul_one, powerSymbol, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
  calc
    _ ≤ ((1 + B) * (scale m) ^ (5 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hBase (by norm_num)
    _ = C * (scale m) ^ (5 / 6 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA₀ _), ← Real.rpow_mul hA₀]
      norm_num [C]

/-- Both maximal graphs on a fixed body row cost order `23/15` in
its rounded incident scale, uniformly in the section and surviving row. -/
theorem response_fixed_body_row_mixed_price {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {b : Radius} (p : Body.Calibration b) :
    ∃ first : ℕ, ∃ C > (0 : ℝ), ∀ m ≥ first, ∀ copy U (v : x.H.E),
      v ∈ rowSpan x p m copy U →
      ∃ z y, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z ∧
        ResponseMomentGraph S 2 v y ∧ ‖z‖ + ‖y‖ ≤ (C * (scale m) ^ (23 / 15 : ℝ)) * ‖v‖ := by
  obtain ⟨a, A, hA, hHalf⟩ := response_fixed_body_row_half_price x S hF p
  obtain ⟨b, B, hB, hMoment⟩ := response_fixed_body_row_clipped_price x S hF p
  refine ⟨max (max a b) 1, A + B, by positivity, ?_⟩
  intro m hm copy U v hv
  obtain ⟨z, hz, hzn⟩ :=
    hHalf m ((le_max_left _ _).trans ((le_max_left _ _).trans hm)) copy U v hv
  obtain ⟨y, hy, hyn⟩ :=
    hMoment m ((le_max_right _ _).trans ((le_max_left _ _).trans hm)) copy U v hv
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  have hs : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast hm₁ : (1 : ℝ) ≤ m)
  have hPow : (scale m) ^ (5 / 6 : ℝ) ≤ (scale m) ^ (23 / 15 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  refine ⟨z, y, hz, hy, ?_⟩
  calc
    _ ≤ (A * (scale m) ^ (23 / 15 : ℝ)) * ‖v‖ + (B * (scale m) ^ (23 / 15 : ℝ)) * ‖v‖ :=
      add_le_add (hzn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow hA.le) (norm_nonneg v))) hyn
    _ = _ := by ring

/-- The five- and six-leg vacancy patches, including the copied strips
and the moving defect, have a clipped moment independent of strip energy. -/
theorem response_binding_vacancy_clipped_price {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {I : Set ℝ} (P : QG.Canonical.BindingRanges.Vacancy x I)
    {v : x.H.E} (hv : P.reads v) :
    ∃ y, ResponseMomentGraph S 2 v y ∧ ‖y‖ ≤ 25 * ‖v‖ := by
  have hSupp (n : ℕ) : ∀ᵐ k ∂volume, responseMomentObservable.value n k ≤ 24 ∨ S.wave n v k = 0 := by
    by_cases hn : n = 5 ∨ n = 6
    · refine Eventually.of_forall fun k => Or.inl ?_
      have hN : (n : ℝ) ≤ 6 := by rcases hn with rfl | rfl <;> norm_num
      change (∑ i, responseRemovalLeg (k i)) ≤ _
      calc
        _ ≤ ∑ _ : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ => clipped_leg_le_four (k i)
        _ = (n : ℝ) * 4 := by simp [nsmul_eq_mul]
        _ ≤ 24 := by linarith only [hN]
    · have hz := hv.1 n (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
      rw [hF] at hz
      filter_upwards [hz] with k hk
      change S.wave n v k = 0 at hk
      exact Or.inr hk
  obtain ⟨y, hy, hyn⟩ := response_momentGraph_of_support S 2 v hSupp
  refine ⟨y, hy, ?_⟩
  rw [Real.sqrt_sq (by norm_num : 0 ≤ (1 : ℝ) + 24)] at hyn
  norm_num at hyn
  exact hyn

/-- If the literal first four inverse factors land in the assigned fixed
head, the combined continuation through the three later inverse factors
fixes that vector. -/
theorem response_initial_fixed_head {c : Constants} {x : Realized c} {f : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment f p) (hf : Assigned x f)
    (u : x.H.E) :
    let v := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm u)))
    M.fixed v = v → x.J.symm u = v := by
  intro v hv
  obtain ⟨hOcc, hFinal⟩ := M.unmoved v
  rw [hv] at hOcc hFinal
  apply x.J.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hf.2.1, hFinal]
  simp only [Factors.stopped, LinearIsometryEquiv.trans_apply, hOcc, v,
    LinearIsometryEquiv.apply_symm_apply]

/-- The literal initial pullback of the full late block has the old
cosine term, actual admitted emission channel and vacancy defect.
The admitted channel is in the closed source head for this dyad.
The defect has a clipped price independent of the dyad and strip. -/
theorem response_initial_late_emission_split {c : Constants} {x : Realized c} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : QG.Canonical.BH.IdleLaw.Table B} {D : QG.Canonical.BH.IdleLaw.Placement M T}
    {L : QG.Canonical.BH.IdleLaw.Chart D} (E : QG.Canonical.BH.IdleLaw.Link D L)
    (j : ℕ) (v : x.H.E) :
    let a := D.A j (D.sine j v)
    let d := D.D₀ j (D.root j (D.sine j v))
    x.J.symm (f.stopped (f.occupied.symm (D.Q j v))) =
      f.occupied.symm (D.cosine j v) + (a + d) ∧
    a ∈ closure (Submodule.span ℂ
      {u : x.H.E | ∃ s : QG.Canonical.BH.IdleLaw.Live B, s.val.1 = j ∧
        u ∈ (E.copies s).generators 0} : Set x.H.E) ∧
    ∃ y, ResponseMomentGraph S 2 d y ∧ ‖y‖ ≤ 25 * ‖d‖ := by
  intro a d
  refine ⟨(D.assigned j v).trans (congrArg (fun u => f.occupied.symm (D.cosine j v) + u)
    (D.complete j (D.sine j v)).1), ?_, ?_⟩
  · apply (E.enclosure 0 j a).mp
    exact congrArg (fun U : Op x.H => U (D.sine j v)) (D.shifts.clockHead j)
  · exact response_binding_vacancy_clipped_price S hF _
      (D.laterVacancies.defect j (D.root j (D.sine j v)))

end QG.Scalar.Fields
