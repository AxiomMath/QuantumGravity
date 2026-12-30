import QG.Scalar.Fields.Probes.Moments.ResponseFixedHeadInversePrice
import QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableCarrier

/-! Square-synthesis of the actual fixed head in the two maximal graphs. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges
open scoped Classical Topology

namespace QG.Scalar.Fields

open QG.Scalar.Binding
open QG.Scalar.Binding.RowTableCarrier (carrier)
open QG.Scalar.Binding.PhysicalBindingShiftGraph (fixed_zero_before_start)
open private fixedHead_idempotent fixedRows_decompose from QG.Scalar.Fields.Probes.Moments.ResponseFixedHeadInversePrice
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

private def fixedCarrier (p : Body.Calibration b) (c : Constants) (first m n : ℕ) :
    Set (Shell n) :=
  if first ≤ m then carrier p c m false n ∪ carrier p c m true n else ∅

private def fixedCarrierObservable (p : Body.Calibration b) (c : Constants) (first m : ℕ) :
    ShellObservable ℝ where
  value n k := if k ∈ fixedCarrier p c first m n then 1 else 0
  measurable n := by
    apply Measurable.ite _ measurable_const measurable_const
    unfold fixedCarrier
    split_ifs
    · exact (RowTableCarrier.carrier_measurable p c m false n).union
        (RowTableCarrier.carrier_measurable p c m true n)
    · exact MeasurableSet.empty
  perm n π k := by
    by_cases hm : first ≤ m <;> simp [fixedCarrier, hm, RowTableCarrier.carrier_perm]

private theorem fixedCarrierObservable_mem {first m n : ℕ} (k : Shell n) :
    (fixedCarrierObservable p c first m).value n k ∈ ({1} : Set ℝ) ↔
      k ∈ fixedCarrier p c first m n := by
  change (if k ∈ fixedCarrier p c first m n then (1 : ℝ) else 0) ∈ ({1} : Set ℝ) ↔ _
  by_cases hk : k ∈ fixedCarrier p c first m n <;> simp [hk]

private theorem fixedCarrierObservable_fixes (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {m : ℕ} (hm : M.first ≤ m) (copy : Bool)
    {v : x.H.E} (hv : v ∈ rowSpan x p m copy univ) :
    ((fixedCarrierObservable p c M.first m).spectral S).P ({1} : Set ℝ) v = v := by
  let A := fixedCarrierObservable p c M.first m
  let T := (A.spectral S).P ({1} : Set ℝ)
  change T v = v
  apply sub_eq_zero.mp
  let U : Op x.H := T - 1
  change U v = 0
  unfold rowSpan at hv
  refine (closure_minimal ?_ U.isClosed_ker) hv
  apply Submodule.span_le.mpr
  rintro u ⟨n, g, hard, hzero, hwave⟩
  change T u - u = 0
  apply sub_eq_zero.mpr
  apply S.ext
  intro j
  have hCut := A.spectral_event S ({1} : Set ℝ) (measurableSet_singleton 1) j u
  change ∀ᵐ k ∂volume, S.wave j (T u) k = if A.value j k ∈ ({1} : Set ℝ) then _ else _ at hCut
  by_cases hj : j = n + 3
  · subst j
    rw [hF] at hwave
    filter_upwards [hCut, hwave] with k hk hSection
    change S.wave (n + 3) u k = _ at hSection
    rw [hk, hSection]
    by_cases hmem : A.value (n + 3) k ∈ ({1} : Set ℝ)
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      funext σ
      apply Eq.symm
      by_contra hne
      have hRow := RowTableCarrier.sectionWave_mem_carrier p c (σ := σ) hne
      apply hmem
      apply (fixedCarrierObservable_mem k).mpr
      rw [fixedCarrier, ite_eq_left hm]
      cases copy
      · exact Or.inl hRow
      · exact Or.inr hRow
  · have hZero := hzero j hj
    rw [hF] at hZero
    filter_upwards [hCut, hZero] with k hk hZ
    change S.wave j u k = 0 at hZ
    rw [hk, hZ]
    simp

private theorem fixedCarrierObservable_overlap {first : ℕ}
    (hEnclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) first)
    (hfloor : max 1024 first ≤ M.first) (I : Finset ℕ) (n : ℕ) (k : Shell n) :
    (∑ m ∈ I, ‖ind ({1} : Set ℝ) ((fixedCarrierObservable p c M.first m).value n k)‖ ^ 2) ≤ 1 := by
  have hUnique {i j : ℕ} (h : i ≠ j) (hi : k ∈ fixedCarrier p c M.first i n)
      (hj : k ∈ fixedCarrier p c M.first j n) : False := by
    have hi' : M.first ≤ i := by by_contra! hlt; simp [fixedCarrier, not_le.mpr hlt] at hi
    have hj' : M.first ≤ j := by by_contra! hlt; simp [fixedCarrier, not_le.mpr hlt] at hj
    rw [fixedCarrier, ite_eq_left hi'] at hi
    rw [fixedCarrier, ite_eq_left hj'] at hj
    obtain ⟨ci, hci⟩ : ∃ copy, k ∈ carrier p c i copy n :=
      hi.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨cj, hcj⟩ : ∃ copy, k ∈ carrier p c j copy n :=
      hj.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    exact Set.disjoint_left.mp
      (RowTableCarrier.carrier_disjoint p c x hEnclosure (hfloor.trans hi') (hfloor.trans hj')
        (fun eq => h (congrArg Prod.fst eq)) n) hci hcj
  by_cases hex : ∃ i ∈ I, k ∈ fixedCarrier p c M.first i n
  · obtain ⟨i, hi, hki⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [ind, (fixedCarrierObservable_mem k).mpr hki]
    · intro j _ hj
      have hz : k ∉ fixedCarrier p c M.first j n := fun hk => hUnique hj hk hki
      simp [ind, not_congr (fixedCarrierObservable_mem k) |>.mpr hz]
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro j hj
      have hz : k ∉ fixedCarrier p c M.first j n := fun hk => hex ⟨j, hj, hk⟩
      simp [ind, not_congr (fixedCarrierObservable_mem k) |>.mpr hz]

/-- The order-23/15 graph of the arbitrary pre-binding input controls the
two cut graphs after inverse binding and projection onto the whole fixed head.
The common installation floor is chosen for canonical carrier separation
and the block moment bounds before the input is chosen. -/
theorem response_binding_fixed_head_projection_mixed_price
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ first : ℕ, ∀ (_D : Binding M), first ≤ M.first →
      ∃ K > (0 : ℝ), ∀ (u y : x.H.E), Graph (x.F.energy.power (23 / 15)) u y →
        let v := M.fixed (f.binding.symm u)
        ∃ z a, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z ∧
          ResponseMomentGraph S 2 v a ∧ ‖z‖ + ‖a‖ ≤ K * ‖y‖ := by
  obtain ⟨firstCarrier, hEnclosure⟩ := exists_sectionEnergyEnclosure p x
  obtain ⟨firstRow, K₀, _, hBody⟩ := response_fixed_blocks_mixed_price (M := M) S hF
  let K := max 1 K₀
  let q : ℝ := 23 / 15
  let B := (4 / c.mass) ^ q
  have hq : 0 ≤ q := by unfold q; norm_num
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := Real.rpow_pos_of_pos (div_pos (by norm_num) (mass_pos c)) _
  refine ⟨max (max 1024 firstCarrier) firstRow, ?_⟩
  intro D hFloor
  have hRowFloor := (le_max_right (max 1024 firstCarrier) firstRow).trans hFloor
  have hCarrierFloor := (le_max_left (max 1024 firstCarrier) firstRow).trans hFloor
  have h1024 := (le_max_left 1024 firstCarrier).trans hCarrierFloor
  refine ⟨2 * K * B, by positivity, ?_⟩
  intro u y hy v
  have hv : M.fixed v = v := fixedHead_idempotent _
  let C := D.compression
  let w (m : ℕ) := C.fixed m v
  let price (m : ℕ) := K * max 1 ((scale m) ^ q)
  have hlower (m : ℕ) (hm : M.first ≤ m) : 1 ≤ (scale m) ^ q := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by omega)
    exact Real.one_le_rpow (one_le_pow₀ hm') hq
  have hAlign (m : ℕ) : price m * ‖w m‖ = K * ((scale m) ^ q * ‖w m‖) := by
    by_cases hm : M.first ≤ m
    · dsimp only [price]
      rw [max_eq_right (hlower m hm), mul_assoc]
    · simp only [w, fixed_zero_before_start C (lt_of_not_ge hm), zero_apply,
        norm_zero, mul_zero]
  have hSquareBound (I : Finset ℕ) : ∑ m ∈ I, (price m * ‖w m‖)^2 ≤ (K * (B * ‖y‖))^2 := by
    simp only [hAlign]
    calc
      _ = K ^ 2 * ∑ m ∈ I, ((scale m) ^ q * ‖w m‖) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => mul_pow _ _ _
      _ ≤ K ^ 2 * (B * ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left
        (response_binding_fixed_head_projection_weighted_rows D h1024 hq hy I) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hSquare : Summable (fun m => (price m * ‖w m‖)^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hSquareBound
  have hRows (m : ℕ) : ∃ z a, Graph ((S.fock c.hbar).energy.power (1 / 2)) (w m) z ∧
      ResponseMomentGraph S 2 (w m) a ∧ ‖z‖ ≤ price m * ‖w m‖ ∧ ‖a‖ ≤ price m * ‖w m‖ := by
    by_cases hm : M.first ≤ m
    · obtain ⟨z, a, hz, ha, hn⟩ := hBody C m (hRowFloor.trans hm) v
      have hN : ‖z‖ + ‖a‖ ≤ price m * ‖w m‖ := by
        rw [hAlign, ← mul_assoc]
        have hw : 0 ≤ (scale m) ^ q := by unfold scale; positivity
        exact hn.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hw) (norm_nonneg _))
      exact ⟨z, a, hz, ha, (le_add_of_nonneg_right (norm_nonneg _)).trans hN,
        (le_add_of_nonneg_left (norm_nonneg _)).trans hN⟩
    · have hw : w m = 0 := by simp only [w, fixed_zero_before_start C (lt_of_not_ge hm), zero_apply]
      refine ⟨0, 0, ?_, ?_, by simp [hw], by simp [hw]⟩
      · simpa only [hw] using graphMem.mpr (((S.fock c.hbar).energy.power (1 / 2)).graph.zero_mem)
      · rw [hw]
        exact (response_moment_graph_spectral S 2 _ _).mpr (graphMem.mpr (Submodule.zero_mem _))
  let A := fixedCarrierObservable p c M.first
  have hSupport (m : ℕ) : ((A m).spectral S).P ({1} : Set ℝ) (w m) = w m := by
    by_cases hm : M.first ≤ m
    · have hpiece (copy : Bool) : ((A m).spectral S).P ({1} : Set ℝ) (C.row m copy (w m)) =
          C.row m copy (w m) := by
        apply fixedCarrierObservable_fixes S hF hm copy
        rw [← C.rowRange m hm]
        exact ⟨w m, rfl⟩
      have hs := fixedRows_decompose C m v
      change C.row m false (w m) + C.row m true (w m) = w m at hs
      rw [← hs, map_add, hpiece false, hpiece true]
    · simp only [w, fixed_zero_before_start C (lt_of_not_ge hm),
        zero_apply, map_zero]
  have hPrice (m : ℕ) : 1 ≤ price m := by
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  obtain ⟨_, z, a, hz, ha, hn⟩ := response_retained_moment_series S A
    (fun _ => ({1} : Set ℝ)) (fun _ => measurableSet_singleton 1) zero_le_one
    (fixedCarrierObservable_overlap hEnclosure hCarrierFloor) w hSupport price hPrice hSquare hRows
  have hs : (∑' m, w m) = v := by
    have hs := C.fixedSum v
    rw [hv] at hs
    exact hs.tsum_eq
  rw [hs] at hz ha
  refine ⟨z, a, hz, ha, hn.trans ?_⟩
  have htsum := le_of_tendsto' hSquare.hasSum hSquareBound
  have hsqrt := Real.sqrt_le_sqrt htsum
  rw [Real.sqrt_sq (by positivity : 0 ≤ K * (B * ‖y‖))] at hsqrt
  simpa only [Real.sqrt_one, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 2)

/-- Restriction to a vector already in the assigned fixed head. -/
theorem response_binding_fixed_head_mixed_price (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ first : ℕ, ∀ (_D : Binding M), first ≤ M.first →
      ∃ K > (0 : ℝ), ∀ (v y : x.H.E), M.fixed v = v →
        Graph (x.F.energy.power (23 / 15)) (f.binding v) y →
        ∃ z a, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z ∧
          ResponseMomentGraph S 2 v a ∧ ‖z‖ + ‖a‖ ≤ K * ‖y‖ := by
  obtain ⟨first, hfixed⟩ := response_binding_fixed_head_projection_mixed_price (M := M) S hF
  refine ⟨first, fun D hFloor => ?_⟩
  obtain ⟨K, hK, hprice⟩ := hfixed D hFloor
  refine ⟨K, hK, fun v y hv hy => ?_⟩
  simpa only [f.binding.symm_apply_apply, hv] using hprice (f.binding v) y hy

/-- The chronological inverse on a fixed head uses the actual assigned
factor order. Once the first four inverse factors reach that head, its
uniform mixed price is measured immediately before inverse binding. -/
theorem response_fixed_head_chronological_inverse (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) :
    ∃ first : ℕ, ∀ (_D : Binding M), first ≤ M.first →
      ∃ K > (0 : ℝ), ∀ (u y : x.H.E),
        let w := f.placement.symm (f.regular.symm (f.particle.symm u))
        Graph (x.F.energy.power (23 / 15)) w y → M.fixed (f.binding.symm w) = f.binding.symm w →
        ∃ z a, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z ∧
          ResponseMomentGraph S 2 (x.J.symm u) a ∧ ‖z‖ + ‖a‖ ≤ K * ‖y‖ := by
  obtain ⟨first, hfixed⟩ := response_binding_fixed_head_mixed_price (M := M) S hF
  refine ⟨first, fun D hFloor => ?_⟩
  obtain ⟨K, hK, hprice⟩ := hfixed D hFloor
  refine ⟨K, hK, ?_⟩
  intro u y w hy hw
  let v := f.binding.symm w
  have hg : Graph (x.F.energy.power (23 / 15)) (f.binding v) y := by
    simpa only [v, f.binding.apply_symm_apply] using hy
  obtain ⟨z, a, hz, ha, hn⟩ := hprice v y hw hg
  have hInv : x.J.symm u = v := response_initial_fixed_head M hf u hw
  exact ⟨z, a, hInv ▸ hz, hInv ▸ ha, hn⟩

/-- On the original finite incident bands the bound is uniform in the
band index at each fixed dilation. The required input price is the
no-loss estimate for the inverse particle, regular and placement prefix
on those vectors. The bound applies to the whole fixed head. -/
theorem response_fixed_head_chronological_inverse_of_incident_bands
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hf : Assigned x f) {L C : ℝ} (hC : 0 < C)
    (hPrefix : ∀ (n : ℕ) (v y : x.H.E), x.F.energy.P (band freq n) v = v →
      Graph (x.F.energy.power (23 / 15)) v y →
      let u := x.F.scaling L v
      let w := f.placement.symm (f.regular.symm (f.particle.symm u))
      M.fixed (f.binding.symm w) = f.binding.symm w →
      x.F.energy.graphBound (23 / 15) w (C * ‖y‖)) :
    ∃ first : ℕ, ∀ (_D : Binding M), first ≤ M.first →
      ∃ K > (0 : ℝ), ∀ (n : ℕ) (v y : x.H.E),
        x.F.energy.P (band freq n) v = v → Graph (x.F.energy.power (23 / 15)) v y →
        let u := x.F.scaling L v
        let a := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm u)))
        M.fixed a = a →
        ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z ∧
          ResponseMomentGraph S 2 (x.J.symm u) m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖ := by
  obtain ⟨first, hfixed⟩ := response_fixed_head_chronological_inverse (M := M) S hF hf
  refine ⟨first, fun D hFloor => ?_⟩
  obtain ⟨K, hK, hprice⟩ := hfixed D hFloor
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro n v y hv hy u a ha
  obtain ⟨t, ht, htn⟩ := hPrefix n v y hv hy ha
  obtain ⟨z, m, hz, hm, hn⟩ := hprice u t ht ha
  exact ⟨z, m, hz, hm, hn.trans ((mul_le_mul_of_nonneg_left htn hK.le).trans_eq (by ring))⟩

/-- The fixed projection after inverse binding is the fixed summand of
the chronological inverse. Its two maximal graph norms are bounded by
the laboratory energy graph norm immediately before inverse binding. -/
theorem response_fixed_head_chronological_split
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hf : Assigned x f) :
    ∃ first : ℕ, ∀ (_D : Binding M), first ≤ M.first →
      ∃ K > (0 : ℝ), ∀ (u y : x.H.E),
        let pre := f.placement.symm (f.regular.symm (f.particle.symm u))
        let a := f.binding.symm pre
        let fixed := M.fixed a
        let rest := a - fixed
        Graph (x.F.energy.power (23 / 15)) pre y →
        x.J.symm u = fixed + f.emission.symm (f.occupied.symm (f.clockRotation rest)) ∧
          ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) fixed z ∧
            ResponseMomentGraph S 2 fixed m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖ := by
  obtain ⟨first, hfixed⟩ := response_binding_fixed_head_projection_mixed_price (M := M) S hF
  refine ⟨first, fun D hFloor => ?_⟩
  obtain ⟨K, hK, hprice⟩ := hfixed D hFloor
  refine ⟨K, hK, ?_⟩
  intro u y pre a fixed rest hy
  obtain ⟨z, m, hz, hm, hn⟩ := hprice pre y hy
  refine ⟨?_, z, m, hz, hm, hn⟩
  have hFixed : M.fixed fixed = fixed := fixedHead_idempotent _
  let u' := f.particle (f.regular (f.placement (f.binding fixed)))
  have hU' : f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm u'))) = fixed := by
    simp only [u', LinearIsometryEquiv.symm_apply_apply]
  have hInv' : x.J.symm u' = fixed := by
    have h := response_initial_fixed_head M hf u'
    dsimp only at h
    rw [hU'] at h
    exact h hFixed
  have hTail : f.emission.symm (f.occupied.symm (f.clockRotation fixed)) = fixed := by
    have h := response_assigned_initial_cut_eq hf u'
    rw [hInv', hU'] at h
    exact h.symm
  have hSum : fixed + rest = a := by
    dsimp only [rest]
    abel
  have hInv := response_assigned_initial_cut_eq hf u
  change x.J.symm u = f.emission.symm (f.occupied.symm (f.clockRotation a)) at hInv
  rw [hInv, ← hSum, map_add, map_add, map_add, hTail]

/-- For every literal dilated incident vector, the fixed component of
the chronological inverse is exactly the fixed projection after inverse
binding. The complementary vector traverses the last three factors.
The fixed summand has a uniform order-23/15 bound in the two cut graphs. -/
theorem response_fixed_head_chronological_split_of_incident_bands
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hf : Assigned x f) {L C : ℝ} (hC : 0 < C)
    (hPrefix : ∀ (n : ℕ) (v y : x.H.E), x.F.energy.P (band freq n) v = v →
      Graph (x.F.energy.power (23 / 15)) v y →
      let u := x.F.scaling L v
      x.F.energy.graphBound (23 / 15)
        (f.placement.symm (f.regular.symm (f.particle.symm u))) (C * ‖y‖)) :
    ∃ first : ℕ, ∀ (_D : Binding M), first ≤ M.first →
      ∃ K > (0 : ℝ), ∀ (n : ℕ) (v y : x.H.E),
        x.F.energy.P (band freq n) v = v → Graph (x.F.energy.power (23 / 15)) v y →
        let u := x.F.scaling L v
        let a := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm u)))
        let fixed := M.fixed a
        let rest := a - fixed
        x.J.symm u = fixed + f.emission.symm (f.occupied.symm (f.clockRotation rest)) ∧
          ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) fixed z ∧
            ResponseMomentGraph S 2 fixed m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖ := by
  obtain ⟨first, hfixed⟩ := response_fixed_head_chronological_split (M := M) S hF hf
  refine ⟨first, fun D hFloor => ?_⟩
  obtain ⟨K, hK, hprice⟩ := hfixed D hFloor
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro n v y hv hy u a fixed rest
  obtain ⟨t, ht, htn⟩ := hPrefix n v y hv hy
  obtain ⟨hEq, z, m, hz, hm, hn⟩ := hprice u t ht
  exact ⟨hEq, z, m, hz, hm, hn.trans ((mul_le_mul_of_nonneg_left htn hK.le).trans_eq (by ring))⟩

end QG.Scalar.Fields
