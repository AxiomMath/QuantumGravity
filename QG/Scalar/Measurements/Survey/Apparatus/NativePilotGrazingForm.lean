import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCompression

/-! The two registered grazing windows and their physical force bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Spectral QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record armPair)
open QG.Canonical.Null QG.Witness QG.Canonical.StationSources QG.Canonical.PilotSettings
open private root_finset_sum from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCompression

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
variable {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {C : ℝ}

private theorem grazingWindow_data (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) :
    (∀ side : Bool, EndpointWindow P T.disk N C (T.K i) T.localizationError
      (T.arms i r) (T.predict i r) y p u (date side) (F side) (T.bands i)) ∧
    armPair u (date false) (date true) (T.arms i r).h ∧
    Disjoint (bumpDates u (date false)) (bumpDates u (date true)) ∧
    (∀ s, (T.arms i r).offset s = c.hbar/L * T.design.offset i * (T.arms i r).P *
      |(T.arms i r).h (s/L)|) := by
  have h := (T.limits.2.2 i r).2.2
  unfold Window at h
  rw [hsite] at h
  rcases h with ⟨_, _, _, _, _, hEnd, _, _, hPair, _, _, hDisjoint,
    _, _, _, _, _, _, _, _, _, _, _, _, hOffset⟩
  exact ⟨hEnd, hPair, hDisjoint, hOffset⟩

private theorem grazingEndpoint_laws (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) (side : Bool) :
    (∀ n z, (F side).cut ((F side).frame.V n z) =
      if (∑ j, (n j : ℝ)) ≤ C * (T.arms i r).P then (F side).frame.V n z else 0) ∧
    (∀ t ∈ bumpDates u (date side), (T.arms i r).cut t = (F side).cut ∧
      linearCut (F side).frame ((F side).coefficients t) (C * (T.arms i r).P) (F side).cut
        ((F side).cut * (T.arms i r).generator t * (F side).cut)) := by
  have h := (grazingWindow_data T i r hsite).1 side
  rcases h with ⟨_, _, _, _, _, hlaw, hcut, _⟩
  exact ⟨by simpa only [Nat.cast_sum] using hcut, fun t ht => ⟨(hlaw t ht).1, (hlaw t ht).2.2.2⟩⟩

private theorem grazingEndpoint_cut_norm (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) (side : Bool) {t : ℝ}
    (ht : t ∈ bumpDates u (date side)) :
    ‖(F side).cut‖ ≤ 1 := by
  rw [← ((grazingEndpoint_laws T i r hsite side).2 t ht).1]
  exact IsStarProjection.norm_le _ ⟨((T.arms i r).projection t).1, ((T.arms i r).projection t).2⟩

def grazingPulse (a : Arm w L) (j : Fin a.P) (s : ℝ) : ℝ :=
  -c.hbar / L * Real.sqrt j.val * a.h (s/L)

private theorem grazingPulse_zero (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P) (s : ℝ)
    (hout : ∀ side, s/L ∉ bumpDates u (date side)) :
    grazingPulse (T.arms i r) j s = 0 := by
  have hp := (grazingWindow_data T i r hsite).2.1.2.2.2.2
  unfold grazingPulse
  rw [hp]
  have h₀ : u (s/L-date false) = 0 := image_eq_zero_of_notMem_tsupport (f := fun t => u (t-date false)) (hout false)
  have h₁ : u (s/L-date true) = 0 := image_eq_zero_of_notMem_tsupport (f := fun t => u (t-date true)) (hout true)
  simp only [h₀, h₁, sub_self, mul_zero]

/-- Occupation compression at the specified endpoint, times its support
indicator in physical time. -/
def grazingActiveOperator (F : Bool → BumpFrame w) (u : ℝ → ℝ) (date : Bool → ℝ)
    (cap L : ℝ) (side : Bool) (s : ℝ) : Op x.H :=
  if s/L ∈ bumpDates u (date side) then
    grazingCompression (F side).frame (F side).cut cap ((F side).coefficients (s/L)) else 0

/-- The corresponding finite scalar cost on the same active window. -/
def grazingActiveCost (F : Bool → BumpFrame w) (u : ℝ → ℝ) (date : Bool → ℝ)
    (cap L : ℝ) (side : Bool) (s : ℝ) : ℝ :=
  if s/L ∈ bumpDates u (date side) then
    grazingCompressionCost cap ((F side).coefficients (s/L)) else 0

theorem grazingActiveCost_nonneg (F : Bool → BumpFrame w) (u : ℝ → ℝ) (date : Bool → ℝ)
    (cap L : ℝ) (side : Bool) (s : ℝ) :
    0 ≤ grazingActiveCost F u date cap L side s := by
  unfold grazingActiveCost
  split
  · exact grazingCompressionCost_nonneg _ _
  · exact le_rfl

/-- The literal installed Hamiltonian is the offset plus the pulse
times the endpoint compression, using each endpoint only on its window. -/
theorem pilotPlan_grazingForce_eq (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P) (s : ℝ) :
    (T.arms i r).H j s = (T.arms i r).offset s • (1 : Op x.H) +
      grazingPulse (T.arms i r) j s •
        ∑ side : Bool, grazingActiveOperator F u date (C * (T.arms i r).P) L side s := by
  by_cases h : ∃ side : Bool, s/L ∈ bumpDates u (date side)
  · obtain ⟨side, ht⟩ := h
    have hD := (grazingWindow_data T i r hsite).2.2.1
    have hno (other : Bool) (hne : other ≠ side) : s/L ∉ bumpDates u (date other) := by
      intro ho
      cases side <;> cases other
      · exact hne rfl
      · exact Set.disjoint_left.mp hD ht ho
      · exact Set.disjoint_left.mp hD ho ht
      · exact hne rfl
    rw [Finset.sum_eq_single side
      (fun other _ hne => by simp only [grazingActiveOperator, ite_eq_right (hno other hne)])
      (fun hside => (hside (Finset.mem_univ _)).elim)]
    obtain ⟨hc, hgen⟩ := (grazingEndpoint_laws T i r hsite side).2 _ ht
    rw [((T.arms i r).force j s).1, hc]
    rw [grazingCompression_eq _ _ _ _ _ hgen]
    simp only [grazingPulse, grazingActiveOperator, ite_eq_left ht]
  · have hno (side : Bool) : s/L ∉ bumpDates u (date side) := fun hs => h ⟨side,hs⟩
    have hp := grazingPulse_zero T i r hsite j s hno
    rw [((T.arms i r).force j s).1]
    change _ + grazingPulse (T.arms i r) j s • _ = _
    simp only [hp, zero_smul, add_zero]

/-- True-energy force envelope at the actual physical scale. -/
def grazingForceRootEnvelope (a : Arm w L) (j : Fin a.P) (cap : ℝ)
    (F : Bool → BumpFrame w) (u : ℝ → ℝ) (date : Bool → ℝ)
    (extract insert : Bool → ℝ) (s : ℝ) : ℝ :=
  |a.offset s| + |grazingPulse a j s| *
    ∑ side : Bool, (insert side * extract side) * grazingActiveCost F u date cap L side s

/-- Operator norm envelope from the literal finite compression on each window. -/
def grazingForceNormEnvelope (a : Arm w L) (j : Fin a.P) (cap : ℝ)
    (F : Bool → BumpFrame w) (u : ℝ → ℝ) (date : Bool → ℝ) (s : ℝ) : ℝ :=
  |a.offset s| + |grazingPulse a j s| * ∑ side : Bool, grazingActiveCost F u date cap L side s

theorem pilotPlan_grazingForce_norm (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P) (s : ℝ) :
    ‖(T.arms i r).H j s‖ ≤ grazingForceNormEnvelope (T.arms i r) j (C * (T.arms i r).P) F u date s := by
  have h (side : Bool) :
      ‖grazingActiveOperator F u date (C * (T.arms i r).P) L side s‖ ≤
        grazingActiveCost F u date (C * (T.arms i r).P) L side s := by
    by_cases ht : s/L ∈ bumpDates u (date side)
    · simp only [grazingActiveOperator, grazingActiveCost, ite_eq_left ht]
      exact grazingCompression_norm _ _ (grazingEndpoint_cut_norm T i r hsite side ht) _ _
    · simp only [grazingActiveOperator, grazingActiveCost, ite_eq_right ht, norm_zero, le_refl]
  rw [pilotPlan_grazingForce_eq T i r hsite]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold grazingForceNormEnvelope
  have h₁ : ‖(1 : Op x.H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact add_le_add
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun side _ => h side))
      (abs_nonneg _))

/-- The original two-sided compressions give the force graph on the
original true-energy root domain at every physical time. -/
theorem pilotPlan_grazingForce_root (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P) (s : ℝ)
    {idle : ∀ side, Spectrum (F side).frame.rem} {extract insert : Bool → ℝ}
    (hcompare : ∀ side, GrazingCutFormComparison (F side).frame (C * (T.arms i r).P)
      (idle side) (extract side) (insert side))
    {v q : x.H.E} (hq : Graph x.D.energy.root v q) :
    ∃ z, Graph x.D.energy.root ((T.arms i r).H j s v) z ∧
      ‖z‖ ≤ grazingForceRootEnvelope (T.arms i r) j (C * (T.arms i r).P) F u date extract insert s *
        (‖v‖ + ‖q‖) := by
  let a := T.arms i r
  let cap := C * a.P
  let B := grazingActiveOperator F u date cap L
  let cost (side : Bool) := (insert side * extract side) * grazingActiveCost F u date cap L side s
  have h (side : Bool) : ∃ z, Graph x.D.energy.root (B side s v) z ∧
      ‖z‖ ≤ cost side * (‖v‖ + ‖q‖) := by
    by_cases ht : s/L ∈ bumpDates u (date side)
    · obtain ⟨z,hz,hzN⟩ := grazingCompression_root (F side).frame (F side).cut cap
        ((F side).coefficients (s/L)) (grazingEndpoint_laws T i r hsite side).1
        (hcompare side) hq
      refine ⟨z, by simpa only [B, grazingActiveOperator, ite_eq_left ht] using hz, hzN.trans_eq ?_⟩
      simp only [cost, grazingActiveCost, ite_eq_left ht]
      ring
    · exact ⟨0, by simpa only [B, grazingActiveOperator, ite_eq_right ht, zero_apply] using
        (graphMem.mpr x.D.energy.root.graph.zero_mem : Graph x.D.energy.root 0 0),
        by simp only [cost, grazingActiveCost, ite_eq_right ht, mul_zero, zero_mul, norm_zero, le_refl]⟩
  obtain ⟨z,hz,hzN⟩ := root_finset_sum Finset.univ (fun side _ => h side)
  rw [pilotPlan_grazingForce_eq T i r hsite]
  let f := grazingPulse a j s
  refine ⟨a.offset s • q + f • z, ?_, ?_⟩
  · simp only [add_apply, smul_apply, one_apply_eq_self, sum_apply]
    simpa only [← Complex.coe_smul] using
      (graphMem.mpr (x.D.energy.root.graph.add_mem
        (x.D.energy.root.graph.smul_mem (a.offset s : ℂ) (graphMem.mp hq))
        (x.D.energy.root.graph.smul_mem (f : ℂ) (graphMem.mp hz))) :
          Graph x.D.energy.root ((a.offset s : ℂ) • v + (f : ℂ) • ∑ side : Bool, B side s v)
            ((a.offset s : ℂ) • q + (f : ℂ) • z))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hz' : ‖z‖ ≤ (∑ side : Bool, cost side) * (‖v‖ + ‖q‖) := by
      rw [Finset.sum_mul]
      exact hzN
    change _ ≤ (|a.offset s| + |f| * ∑ side : Bool, cost side) * (‖v‖ + ‖q‖)
    rw [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hz' (abs_nonneg _))


/-- A physical-time bound on the actual force gives the ambient bound
for its interaction-picture coefficient. -/
private theorem pilotInteraction_norm_of_force (a : Arm w L) (j : Fin a.P) (s : ℝ)
    {B : ℝ} (hB : ‖a.H j s‖ ≤ B) :
    ‖pilotInteraction a j s‖ ≤ ‖-Complex.I / (c.hbar : ℂ)‖ * B := by
  have hBn := (norm_nonneg _).trans hB
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hBn)
  intro v
  change ‖(-Complex.I / (c.hbar : ℂ)) •
    x.wait (L*a.start-s) (a.H j s (x.wait (s-L*a.start) v))‖ ≤ _
  rw [norm_smul, LinearIsometryEquiv.norm_map, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map] using (a.H j s).le_of_opNorm_le hB (x.wait (s-L*a.start) v)

/-- The exact grazing flight supplies the same zero-weight source
criterion as the rim. Time regularity is imposed on the actual powered
scalar costs and the actual interaction coefficient. -/
theorem pilotPlan_grazingSectorSource_of_comparison (T : PilotPlan w P N L C)
    (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (hsite : T.sites i r = .grazing y p u date F)
    (j : Fin (T.arms i r).P) (stock : State x.H) (incoming : stock.mean x.D.energy ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc (L * (T.arms i r).start) (L * (T.arms i r).stop))
    {idle : ∀ side, Spectrum (F side).frame.rem} {extract insert : Bool → ℝ}
    (hcompare : ∀ side, GrazingCutFormComparison (F side).frame (C * (T.arms i r).P)
      (idle side) (extract side) (insert side))
    (hCostI : ∀ side, IntervalIntegrable
      (fun s => |grazingPulse (T.arms i r) j s| *
        grazingActiveCost F u date (C * (T.arms i r).P) L side s) volume (L * (T.arms i r).start) t)
    (hStrong : ∀ v, AEStronglyMeasurable (fun s => pilotInteraction (T.arms i r) j s v)
      (volume.restrict (Ioc (L * (T.arms i r).start) t))) :
    PilotSectorSourceFormBound (T.arms i r) j stock t := by
  let a := T.arms i r
  let α := L * a.start
  let cap := C * a.P
  let k : ℂ := -Complex.I / c.hbar
  let force := grazingForceRootEnvelope a j cap F u date extract insert
  let ambient (s : ℝ) := ‖k‖ * grazingForceNormEnvelope a j cap F u date s
  let graphBound (s : ℝ) := ambient s + 2 * ‖k‖ * force s
  let rate := 4 * Real.exp (2 * ∫ s in α..t, graphBound s)
  have hoff : Continuous a.offset := by
    have h := (grazingWindow_data T i r hsite).2.2.2
    have hcont := (a.valid.1 0).continuous.comp (continuous_id.div_const L)
    exact (continuous_const.mul (continuous_abs.comp hcont)).congr fun s => (h s).symm
  have hAmbientI : IntervalIntegrable ambient volume α t := by
    convert (((continuous_abs.comp hoff).intervalIntegrable α t |>.add
      ((hCostI false).add (hCostI true))).const_mul ‖k‖) using 1
    ext s
    simp only [ambient, grazingForceNormEnvelope, Fintype.sum_bool, Function.comp_apply]
    change _ = ‖k‖ * (|a.offset s| + (|grazingPulse a j s| * grazingActiveCost F u date cap L false s +
      |grazingPulse a j s| * grazingActiveCost F u date cap L true s))
    ring
  have hForceI : IntervalIntegrable force volume α t := by
    convert ((continuous_abs.comp hoff).intervalIntegrable α t |>.add
      (((hCostI false).const_mul (insert false * extract false)).add
        ((hCostI true).const_mul (insert true * extract true)))) using 1
    ext s
    simp only [force, grazingForceRootEnvelope, Fintype.sum_bool, Function.comp_apply]
    change _ = |a.offset s| +
      ((insert false * extract false) * (|grazingPulse a j s| * grazingActiveCost F u date cap L false s) +
        (insert true * extract true) * (|grazingPulse a j s| * grazingActiveCost F u date cap L true s))
    ring
  have hA (s : ℝ) : ‖pilotInteraction a j s‖ ≤ ambient s :=
    pilotInteraction_norm_of_force a j s (pilotPlan_grazingForce_norm T i r hsite j s)
  have hFn (s : ℝ) : 0 ≤ force s := by
    have hcost (side : Bool) : 0 ≤
        (insert side * extract side) * grazingActiveCost F u date cap L side s :=
      mul_nonneg (mul_nonneg (hcompare side).insert_nonneg (hcompare side).extract_nonneg)
        (grazingActiveCost_nonneg _ _ _ _ _ _ _)
    exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun side _ => hcost side))
  have hGraphN (s : ℝ) : 0 ≤ graphBound s :=
    add_nonneg ((norm_nonneg _).trans (hA s)) (mul_nonneg (by positivity) (hFn s))
  have hGraphI : IntervalIntegrable graphBound volume α t :=
    hAmbientI.add (hForceI.const_mul (2 * ‖k‖))
  have hGraph (s : ℝ) : PilotGraphOperatorBound x.D.energy (pilotInteraction a j s) (graphBound s) :=
    pilotInteraction_graph_of_force a j s (hA s) (hFn s) fun hp =>
      pilotPlan_grazingForce_root T i r hsite j s hcompare hp
  apply pilotSectorSourceFormBound_of_relative a j stock incoming
    (envelope := fun s => force s * rate) (hForceI.1.mul_const rate)
  intro n q hq
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := α) (b := t))] with s hs
  obtain ⟨z,hz,hzN⟩ := pilotFlight_root_propagates a j ht hAmbientI hGraphI
    (ae_of_all _ hA) (ae_of_all _ hGraph) (ae_of_all _ hGraphN) hStrong hq s ⟨hs.1.le,hs.2⟩
  obtain ⟨q',hq',hq'N⟩ := pilotPlan_grazingForce_root T i r hsite j s hcompare hz
  have hint := intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2 (ae_of_all _ hGraphN) hGraphI
  have hExp : Real.exp (2 * ∫ r in α..s, graphBound r) ≤ Real.exp (2 * ∫ r in α..t, graphBound r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint (by norm_num))
  have hsize : ‖stock.vec n‖ + ‖z‖ ≤ rate * (‖stock.vec n‖ + ‖q‖) := by
    calc
      _ ≤ 2 * max ‖stock.vec n‖ ‖z‖ := by
        linarith [le_max_left ‖stock.vec n‖ ‖z‖, le_max_right ‖stock.vec n‖ ‖z‖]
      _ ≤ 2 * ((2 * Real.exp (2 * ∫ r in α..s, graphBound r)) * max ‖stock.vec n‖ ‖q‖) :=
        mul_le_mul_of_nonneg_left hzN (by norm_num)
      _ ≤ 2 * ((2 * Real.exp (2 * ∫ r in α..t, graphBound r)) * (‖stock.vec n‖ + ‖q‖)) := by
        gcongr
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      _ = _ := by unfold rate; ring
  refine ⟨q',hq',hq'N.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsize (hFn s)

end QG.Scalar.Laboratory.NativePilotAdmission
