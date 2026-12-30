import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedImpulsePrice

/-! Square propagation for a retained column under a unitary with a fixed exterior TT band. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 2400000

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private projection_sq_hasSum from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum
open private retained_impulse_cap_factor from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedImpulsePrice
open private retained_impulse_radius_one from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedImpulsePrice

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "obs" => responseRetainedObservable c C R₀ patch
local notation "σ" => SpinShellObservable.spectral obs S
local notation "event" => responseRetainedEvent top order
local notation "row" => responseRetainedVector S C R₀ patch top order
set_option quotPrecheck false in
local notation "ρ" => fun i : ResponseRetainedRow => r i.2.1
set_option quotPrecheck false in
local notation "carrying" => {i : ResponseRetainedRow | Prod.fst i = 2}

private theorem retained_impulse_row_parseval (v : x.H.E) :
    HasSum (fun i => ‖row v i‖^2) (‖∑' i, row v i‖^2) ∧
      (∑' i, ‖row v i‖^2) ≤ ‖v‖^2 := by
  have hD := responseRetainedEvent_measurable top order
  have hApart := responseRetainedEvent_apart top order
  have hz := spectral_hasSum σ event hD hApart v
  have h := projection_sq_hasSum σ event hD hApart v
  exact ⟨(hz.tsum_eq.symm ▸ h), h.tsum_eq.trans_le
    (pow_le_pow_left₀ (norm_nonneg _) ((obs).contract S (MeasurableSet.iUnion hD) v) 2)⟩

private theorem retained_impulse_incident_graph
    (hF : x.F = S.fock c.hbar) (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀)
    {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (v : x.H.E)
    (hPrice : Summable (fun i => ((ρ i+s)^q)^2 * ‖row v i‖^2)) :
    let K := (retained_impulse_cap_factor c C)^(3/5*q)
    let z := ∑' i, row v i
    (impulseShiftedEnergy x.F.energy s).graphBound (3/5*q) z
      (K * Real.sqrt (∑' i, ((ρ i+s)^q)^2 * ‖row v i‖^2)) ∧
      ((1+s)^q)^2 * ‖z‖^2 ≤ ∑' i, ((ρ i+s)^q)^2 * ‖row v i‖^2 := by
  intro K z
  let t i := (ρ i+s)^q
  let m := 3/5*q
  have hm : 0 ≤ m := by unfold m; positivity
  have hK : 0 ≤ K := by
    have hc : 0 < C := zero_lt_one.trans_le hC
    have hM : 0 ≤ c.mass := Real.sqrt_nonneg _
    unfold K retained_impulse_cap_factor
    positivity
  have hD := responseRetainedEvent_measurable top order
  have hApart := responseRetainedEvent_apart top order
  have hOverlap (I : Finset ResponseRetainedRow) (u : ℝ × (ResponseRetainedRow → Prop)) :
      ∑ i ∈ I, ‖ind (event i) u‖^2 ≤ (1 : ℝ) := by
    by_cases he : ∃ i ∈ I, u ∈ event i
    · obtain ⟨i, hi, hu⟩ := he
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [ind, hu]
      · intro j _ hji
        have hv : u ∉ event j := fun hj => (Set.disjoint_left.mp (hApart hji)) hj hu
        simp [ind,hv]
    · have hf (i) (hi : i ∈ I) : u ∉ event i := fun hu => he ⟨i,hi,hu⟩
      have hZero : (∑ i ∈ I, ‖ind (event i) u‖^2) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [ind,hf i hi]
      rw [hZero]
      exact zero_le_one
  have hFixed (i) : (σ).P (event i) (row v i) = row v i := by
    change ((σ).P (event i) * (σ).P (event i)) v = _
    rw [← (σ).inter _ _ (hD i) (hD i), inter_self]
    rfl
  have hRow := sharp_retained_impulse_row_graph S C R₀ patch top order hF hC hR₀ hs hq v
  choose g hg hGPrice using hRow
  have hGraph (i) : Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power m) (row v i) (g i) := by
    rw [← hF]
    exact hg i
  have hSquared : Summable (fun i => (K*t i*‖row v i‖)^2) := by
    simpa only [mul_pow, mul_assoc, t] using hPrice.mul_left (K^2)
  obtain ⟨_,_,hSyn,hSynN⟩ := response_shifted_spin_series S obs
    (S.energyScale c.quantum).nonnegative hs hm event hD zero_le_one hOverlap
    (row v) g hFixed hGraph _ hGPrice hSquared
  refine ⟨⟨∑' i, g i, ?_, ?_⟩, ?_⟩
  · rw [hF]
    exact hSyn
  · simp only [Real.sqrt_one,one_mul,mul_pow,mul_assoc,tsum_mul_left] at hSynN
    change ‖∑' i, g i‖ ≤ Real.sqrt (K^2 * ∑' i, ((ρ i+s)^q)^2 * ‖row v i‖^2) at hSynN
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hSynN
    exact hSynN
  · have hSq := (retained_impulse_row_parseval S C R₀ patch top order v).1
    have hCompare (i : ResponseRetainedRow) : (1+s)^q ≤ t i :=
      Real.rpow_le_rpow (by positivity)
        (add_le_add (retained_impulse_radius_one i) (le_refl s)) hq
    rw [← hSq.tsum_eq, ← tsum_mul_left]
    exact (hSq.summable.mul_left (((1+s)^q)^2)).tsum_le_tsum (fun i =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hCompare i) 2) (sq_nonneg _)) hPrice

private theorem retained_impulse_old_price_square
    (hF : x.F = S.fock c.hbar) (hC : 1 ≤ C) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    {v y : x.H.E} (hGraph : Graph ((impulseShiftedEnergy x.F.energy s).power (3/5*q)) v y) :
    let J : Set ResponseRetainedRow := carryingᶜ
    let g (i : J) := ((ρ i+s)^q)^2 * ‖row v i‖^2
    let M := (C^2/c.mass)^(3/5*q)
    Summable g ∧
      (∑' i, g i) ≤ (2*(2^q)^2) * (M^2 * ‖y‖^2 + ((1+s)^q)^2 * ‖v‖^2) := by
  intro J g M
  let K : ℝ := 2*(2^q)^2
  let A : ℝ := (1+s)^q
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : 0 ≤ M := by
    have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    unfold M
    positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hPrice (i : J) : (ρ i+s)^q ≤ 2^q*((ρ i)^q+A) := by
    have hr : 0 ≤ ρ i := zero_le_one.trans (retained_impulse_radius_one i)
    rcases le_total (ρ i) (1+s) with h | h
    · calc
        _ ≤ (2*(1+s))^q := Real.rpow_le_rpow (by positivity) (by linarith) hq
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hr _)) (by positivity)
    · calc
        _ ≤ (2*ρ i)^q := Real.rpow_le_rpow (by positivity) (by linarith) hq
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) hr]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA) (by positivity)
  let major (i : J) := K * (M^2*‖row y i‖^2 + A^2*‖row v i‖^2)
  have hLe (i : J) : g i ≤ major i := by
    have h1 := mul_le_mul_of_nonneg_right (hPrice i) (norm_nonneg (row v i))
    rw [mul_assoc,add_mul] at h1
    have h2 := sharp_retained_impulse_old_output S C R₀ patch top order hF hC hs hq hGraph i i.2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (A*‖row v i‖)))
      (by positivity))
    have hSqr := pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg (add_nonneg
        (zero_le_one.trans (retained_impulse_radius_one i)) hs) q) (norm_nonneg _)) h3 2
    simp only [mul_pow] at hSqr
    refine hSqr.trans ?_
    have hInner : (M*‖row y i‖ + A*‖row v i‖)^2 ≤
        2*((M*‖row y i‖)^2+(A*‖row v i‖)^2) := by
      nlinarith only [sq_nonneg (M*‖row y i‖ - A*‖row v i‖)]
    calc
      _ ≤ (2^q)^2 * (2*((M*‖row y i‖)^2+(A*‖row v i‖)^2)) :=
        mul_le_mul_of_nonneg_left hInner (sq_nonneg _)
      _ = major i := by unfold major K; ring
  have hY := retained_impulse_row_parseval S C R₀ patch top order y
  have hV := retained_impulse_row_parseval S C R₀ patch top order v
  have hYS : Summable (fun i : J => ‖row y i‖^2) := hY.1.summable.subtype _
  have hVS : Summable (fun i : J => ‖row v i‖^2) := hV.1.summable.subtype _
  have hMS : Summable major := ((hYS.mul_left (M^2)).add (hVS.mul_left (A^2))).mul_left K
  have hSummable := Summable.of_nonneg_of_le
    (fun i : J => show 0 ≤ g i from mul_nonneg (sq_nonneg _) (sq_nonneg _)) hLe hMS
  refine ⟨hSummable,(hSummable.tsum_le_tsum hLe hMS).trans ?_⟩
  unfold major
  rw [tsum_mul_left, (hYS.mul_left (M^2)).tsum_add (hVS.mul_left (A^2)), tsum_mul_left, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((Summable.tsum_subtype_le (fun i => ‖row y i‖^2) J
      (fun _ => sq_nonneg _) hY.1.summable).trans hY.2)
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((Summable.tsum_subtype_le (fun i => ‖row v i‖^2) J
      (fun _ => sq_nonneg _) hV.1.summable).trans hV.2)
      (sq_nonneg _))) hK

/-- The full shifted graph estimate at one real order for one unitary. -/
def RetainedShiftPowerBound {c : Constants} {x : Realized c} (s m : ℝ)
    (U : Unitary x.H x.H) (M : ℝ) : Prop :=
  ∀ v y : x.H.E, Graph ((impulseShiftedEnergy x.F.energy s).power m) v y →
    (impulseShiftedEnergy x.F.energy s).graphBound m (U v) (M * ‖y‖)

/-- The full retained square estimate for any unitary preserving exterior
max-TT support and the real shifted physical graph at order (3q/5).
The same threshold works for any such unitary and any shift. -/
theorem sharp_shift_retained_unitary_of_shifted_power
    (hF : x.F = S.fock c.hbar) (hC : 1 ≤ C) {q : ℝ} (hq : 0 ≤ q) (B : ℝ) :
    ∃ R₁ ≥ Real.exp 1, ∃ K ≥ (1 : ℝ), ∀ Rmin ≥ R₁,
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop))
        (top : ℝ) (order : ResponseRetainedRow ≃ ℕ) (U : Unitary x.H x.H),
        RetainedTTTransport B U → ∀ {s M : ℝ}, 0 ≤ s → 0 ≤ M →
        RetainedShiftPowerBound s (3/5*q) U M → ∀ v : x.H.E,
        let col := responseRetainedVector S C Rmin patch top order
        let w := fun i : ResponseRetainedRow => (ρ i+s)^q
        Summable (fun i => (w i)^2 * ‖col v i‖^2) →
          let z := ∑' i, col v i
          let g := fun i => (w i)^2 * ‖col (U z) i‖^2
          Summable g ∧ (∑' i, g i) ≤ K*(1+M^2) * ∑' i, (w i)^2 * ‖col v i‖^2 := by
  let m := 3/5*q
  let F := (C^2/c.mass)^m
  let G := (retained_impulse_cap_factor c C)^m
  let A := (C^4)^q
  let K₀ : ℝ := 2*(2^q)^2
  obtain ⟨R₁,hR₁,hTT⟩ := sharp_retained_unitary_carry_zero (c := c) (x := x) C hC (B := B)
  let K := A^2 + K₀*(F^2*G^2 + 1)
  have hA : 1 ≤ A := Real.one_le_rpow (one_le_pow₀ hC) hq
  have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity
  have hK₁ : 1 ≤ K := (one_le_pow₀ hA).trans (le_add_of_nonneg_right
    (mul_nonneg hK₀ (by positivity)))
  refine ⟨R₁,hR₁,K,hK₁,?_⟩
  intro Rmin hRmin patch top order U hLocal s M hs hM hPower v col w hPrice z g
  let I := carrying
  let J := (Iᶜ : Set ResponseRetainedRow)
  let input := ∑' i, (w i)^2 * ‖col v i‖^2
  have hin : 0 ≤ input := tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let spec := (responseRetainedObservable c C Rmin patch).spectral S
  let D := responseRetainedEvent top order
  let P i := spec.P (D i)
  have hD := responseRetainedEvent_measurable top order
  have hSelf i : IsSelfAdjoint (P i) := spec.symm _ (hD i)
  have hIdem i : P i * P i = P i := by
    change spec.P (D i) * spec.P (D i) = spec.P (D i)
    rw [← spec.inter _ _ (hD i) (hD i), inter_self]
  have hApart i k (hik : i ≠ k) : P i * P k = 0 := by
    change spec.P (D i) * spec.P (D k) = 0
    rw [← spec.inter _ _ (hD i) (hD k),disjoint_iff_inter_eq_empty.mp
      (responseRetainedEvent_apart top order hik)]
    ext x'
    exact (lawZero spec MeasurableSet.empty x').mp measure_empty
  have hz : HasSum (fun i => P i v) z :=
    (spectral_hasSum spec D hD (responseRetainedEvent_apart top order) v).summable.hasSum
  have hCut (i : ResponseRetainedRow) (j : I) (h : A*w i < w j) (y : x.H.E) :
      P j (unitaryOp U (P i y)) = 0 := by
    have hr := retained_impulse_radius_one i
    have hj : C^4 * ρ i < ρ j := by
      by_contra! hn
      have hShift : ρ j+s ≤ C^4*(ρ i+s) := by
        rw [mul_add]
        exact add_le_add hn (le_mul_of_one_le_left hs (one_le_pow₀ hC))
      have hPow := Real.rpow_le_rpow
        (add_nonneg (zero_le_one.trans (retained_impulse_radius_one j)) hs) hShift hq
      rw [Real.mul_rpow (zero_le_one.trans (one_le_pow₀ hC))
        (add_nonneg (zero_le_one.trans hr) hs)] at hPow
      exact (not_lt_of_ge hPow) h
    exact hTT S hF Rmin hRmin patch top order U hLocal y j.2 hj
  have hCarry : Summable (fun i : I => g i) ∧ ∑' i : I, g i ≤ A^2 * input :=
    sharp_shift_lowering_hasSum P (fun j : I => P j) (unitaryOp U)
      (fun y => (U.norm_map y).le) hSelf hApart (fun j => hSelf j) (fun j => hIdem j)
      (fun j k h => hApart _ _ (Subtype.coe_injective.ne h)) w (fun j => w j) A
      (fun j => Real.rpow_nonneg (add_nonneg (zero_le_one.trans (retained_impulse_radius_one j)) hs) _)
      hCut hz hPrice
  obtain ⟨⟨yin,hyin,hyinN⟩,hzn⟩ := retained_impulse_incident_graph S C Rmin patch top order
    hF hC (hR₁.trans hRmin) hs hq v hPrice
  obtain ⟨y,hy,hyN⟩ := hPower z yin hyin
  have hOld : Summable (fun i : J => g i) ∧ ∑' i : J, g i ≤
      K₀ * (F^2*‖y‖^2 + ((1+s)^q)^2 * ‖U z‖^2) :=
    retained_impulse_old_price_square S C Rmin patch top order hF hC hs hq hy
  have hTotal : HasSum g ((∑' i : I, g i) + ∑' i : J, g i) :=
    hCarry.1.hasSum.add_compl hOld.1.hasSum
  have hys : ‖y‖^2 ≤ M^2 * (G^2 * input) := by
    have hSy := hyN.trans (mul_le_mul_of_nonneg_left hyinN hM)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hSy 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hin] at hh
    exact hh
  have hzs : ((1+s)^q)^2 * ‖U z‖^2 ≤ input := by rw [U.norm_map]; exact hzn
  have hBatch : input ≤ (1+M^2)*input := le_mul_of_one_le_left hin (le_add_of_nonneg_right (sq_nonneg _))
  have hGraphBatch : M^2 * (G^2 * input) ≤ G^2 * ((1+M^2)*input) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hin) (sq_nonneg _)
  refine ⟨hTotal.summable,?_⟩
  rw [hTotal.tsum_eq]
  calc
    _ ≤ A^2 * ((1+M^2)*input) + K₀ * (F^2*(G^2*((1+M^2)*input)) + (1+M^2)*input) :=
      add_le_add (hCarry.2.trans (mul_le_mul_of_nonneg_left hBatch (sq_nonneg _)))
        (hOld.2.trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hys.trans hGraphBatch) (sq_nonneg _))
          (hzs.trans hBatch)) hK₀))
    _ = _ := by unfold K; ring

end QG.Scalar.Dynamics.Radiation
