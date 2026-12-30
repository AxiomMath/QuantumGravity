import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredBoundedUpper
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions

/-! Energy graph and support tests for the literal pre-radial comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Canonical.BindingRanges Scattering QG.Spectral
open QG.Approximation
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  factorUnitary factorUnitary_fixes_complement)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_mass_pos reached_prefix_energy_eq
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private image_vacancy from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

variable {c : Constants} {x : Realized c}

/-- Exact sectorwise support in the original laboratory one-leg energies. -/
def RareReturnLegCap (x : Realized c) (h : ℝ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, h < c.hbar * ‖k i‖) → x.F.wave n v k = 0

theorem RareReturnLegCap.projection {h : ℝ} {v : x.H.E} (hv : RareReturnLegCap x h v)
    {A : Set ℝ} (hA : MeasurableSet A) : RareReturnLegCap x h (x.F.energy.P A v) := by
  intro n
  filter_upwards [energy_wave x hA n v, hv n] with k hk hs hHard
  rw [hk, hs hHard, ite_self]

theorem RareReturnLegCap.image (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {h : ℝ} {v y : x.H.E} (hv : RareReturnLegCap x h v)
    (hy : Graph x.F.energy.operator v y) : RareReturnLegCap x h y := by
  rw [hF] at hy
  unfold RareReturnLegCap at hv ⊢
  rw [hF] at hv ⊢
  intro n
  have hw := (S.energy_graph (hbar := c.hbar) (f := fun a : ℝ => (a : ℂ))
    (by fun_prop) v y).mp hy n
  filter_upwards [hw, hv n] with k hk hs hHard
  change S.wave n y k = 0
  rw [hk, show S.wave n v k = 0 from hs hHard, smul_zero]

private theorem mass_mul_frequency (c : Constants) (k : Space3) :
    c.mass * ScalarModel.BH.frequency c k = c.hbar * ‖k‖ := by
  have hScale : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [ScalarModel.BH.frequency, ← mul_assoc, hScale]

private theorem cap_inner_zero {h : ℝ} {v u : x.H.E}
    (hv : RareReturnLegCap x h v)
    (hu : Canonical.BodyPlacement.Supported x u
      (fun n (k : Shell n) _ => ∃ i : Fin n, h < c.hbar * ‖k i‖)) : ⟪u,v⟫_ℂ = 0 := by
  exact inner_eq_zero_of_wave_disjoint fun n => by
    filter_upwards [hv n, hu n] with k hk hs σ hσ
    exact congrFun (hk (hs σ hσ)) σ

private theorem cap_inner_vacancy {a h : ℝ} {A : Set ℝ} {P : Vacancy x A} {v u : x.H.E}
    (hv : RareReturnLegCap x h v) (hA : ∀ e ∈ A, a ≤ e)
    (hCap : h ≤ c.mass*(a/10)) (hu : P.reads u) : ⟪u,v⟫_ℂ = 0 := by
  apply cap_inner_zero hv
  have hPatch {n : ℕ} [NeZero n] {V : Patch n} (hV : V.wave x A u) :
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n u k σ ≠ 0 → ∃ i : Fin n, h < c.hbar * ‖k i‖ := by
    filter_upwards [hV] with k hk σ hs
    let i : Fin n := 0
    have he := hA _ (hk σ hs).1
    have hePos : 0 < Body.energy c k := by
      by_contra! hE
      have hn : 0 ≤ Body.energy c k :=
        Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k j))
      have hZero := le_antisymm hE hn
      have hNear := ((hk σ hs).2.2.2 i).2.1
      rw [hZero, div_zero] at hNear
      exact (by norm_num : ¬ (1/10 : ℝ) < 0) hNear
    have hi := (lt_div_iff₀ hePos).mp ((hk σ hs).2.2.2 i).2.1
    refine ⟨i, ?_⟩
    rw [← mass_mul_frequency]
    exact hCap.trans_lt (mul_lt_mul_of_pos_left (by linarith) reached_prefix_mass_pos)
  intro n
  by_cases h5 : n = 5
  · subst n
    exact hPatch hu.2.1
  by_cases h6 : n = 6
  · subst n
    exact hPatch hu.2.2
  filter_upwards [hu.1 n h5 h6] with k hk σ hn
  exact (hn (congrFun hk σ)).elim

private theorem physical_emission_level_zero {S : PhysicalSources x} (out : Bool)
    (j d : ℕ) {h : ℝ} {v : x.H.E} (hv : RareReturnLegCap x h v)
    (hh : h ≤ c.mass/2) : (physicalLevels S out).level d j v = 0 := by
  apply apply_eq_zero_of_inner ((physicalLevels S out).projection d j).1
  intro u
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hPrice : 5 ≤ emissionPrice out j := by cases out <;> simp [emissionPrice] <;> linarith
  refine cap_inner_vacancy hv (fun _ he => hPrice.trans he.1) ?_
    (physicalLevel_reads S out d j u)
  linarith

/-- The selected physical emission fixes both sides of the free graph for
soft enough one-leg caps, with no total-energy cutoff. -/
theorem rareReturn_outgoing_emission_fixes_leg_cap {S : PhysicalSources x} {E : FactorInputs S}
    (Y : AdmittedEnclosure E) {h : ℝ} {v : x.H.E} (hv : RareReturnLegCap x h v)
    (hh : h ≤ c.mass/2) : factorUnitary E v = v ∧ (factorUnitary E).symm v = v := by
  apply factorUnitary_fixes_complement E
  · rintro d ⟨j, side⟩
    cases side
    · rw [E.defectLevel]
      exact physical_emission_level_zero false j d hv hh
    · apply apply_eq_zero_of_inner (E.source.projection d (j, true)).1
      intro u
      let T := innerSL ℂ v
      have hSpan : Submodule.span ℂ (Y.generators d j) ≤ T.ker := by
        apply Submodule.span_le.mpr
        intro z hz
        change ⟪v,z⟫_ℂ = 0
        apply inner_eq_zero_symm.mp
        apply cap_inner_zero hv
        intro n
        filter_upwards [Y.support d j z hz n] with k hk σ hσ
        obtain ⟨_, i, _, hi⟩ := hk σ hσ
        refine ⟨i, ?_⟩
        rw [← mass_mul_frequency]
        have hMass : h ≤ c.mass := hh.trans (by linarith [reached_prefix_mass_pos (c := c)])
        exact hMass.trans_lt
          (by simpa only [mul_one] using mul_lt_mul_of_pos_left hi reached_prefix_mass_pos)
      exact (closure_minimal hSpan T.isClosed_ker)
        ((Y.enclosure d j _).mp (DFunLike.congr_fun (E.source.projection d (j,true)).2 u)) |>
        inner_eq_zero_symm.mp
  · exact fun d j => physical_emission_level_zero true j d hv hh

/-- The outgoing side of the actual clock rotation is the original
16r bank. Once the incoming heads miss the column, both signs fix it. -/
theorem rareReturn_outgoing_clock_fixes_leg_cap {S : PhysicalSources x} {E : FactorInputs S}
    {factors : Factors x} (D : QG.Scalar.Microscopic.PhysicalClockFactor.Inputs E factors)
    {h : ℝ} {v : x.H.E} (hv : RareReturnLegCap x h v) (hh : h ≤ c.mass/2)
    (hHead : ∀ j, (D.defect j).source v = 0) :
    QG.Scalar.Microscopic.PhysicalClockFactor.unitary D v = v ∧ (QG.Scalar.Microscopic.PhysicalClockFactor.unitary D).symm v = v := by
  apply QG.Scalar.Microscopic.PhysicalClockFactor.fixes_complement D
  intro j
  refine ⟨hHead j, ?_⟩
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  refine cap_inner_vacancy (a := 5) hv (fun _ he => ?_) ?_ (image_vacancy D j w)
  · have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    exact (show 5 ≤ emissionPrice true j by simp [emissionPrice]; linarith).trans he.1
  · linarith

/-- The strict high input and its actual energy image have the same
one-leg cap throughout the signed first-kicked free orbit. -/
theorem rareReturn_outgoing_prefix_input_graph (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f) {η : ℝ} (hη : 0 < η)
    (d : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ R ≥ (1 : ℝ), ∀ b s : ℝ, ∀ {w y : x.H.E},
      x.F.energy.P (Iic (R*L^η)) w = w →
      let E := x.F.energy
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      Graph E.operator u y →
      let v := E.P (Ioi d) (x.F.free s u)
      let z := E.P (Ioi d) (x.F.free s y)
      Graph E.operator v z ∧ RareReturnLegCap x (R*L^η/L) v ∧
        RareReturnLegCap x (R*L^η/L) z := by
  obtain ⟨δ, M, hδ, hδM, hAnn⟩ := hf.2.2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (c.hbar*(2*M))] with L hL hM
  intro R hR b s w y hw E u hy v z
  have hRange := hM.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) hR)
  have hSoft := rareReturn_outgoing_capped_first_kick_soft A S hF hf.1 hδ
    (hδ.trans hδM).le hL hRange hAnn b s hw
  have hCap : RareReturnLegCap x (R*L^η/L) (x.F.free s u) := by
    unfold RareReturnLegCap
    rw [hF] at hSoft ⊢
    exact hSoft
  have hv := hCap.projection (measurableSet_Ioi (a := d))
  have hGraph : Graph E.operator v z := projectionGraph measurableSet_Ioi freqMeas
    (boundedPreserves freqMeas (forwardBB c.hbar s) hy)
  exact ⟨hGraph, hv, hv.image S hF hGraph⟩

/-- On the bounded-count orbit the literal prefix has a maximal generator
graph. This construction selects the exact defect relative to the
unmodified transported image and gives a uniform order-zero price. -/
theorem rareReturn_outgoing_prefix_graph_of_bounded_frame_moments
    {factors : Factors x} (hFactors : FactorBounds factors)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {B η d : ℝ} (hB : 0 ≤ B) (hη : η < 1/2) :
    ∃ C ≥ (0 : ℝ), ∀ {L R b : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      L*b^2 ≤ B → ∀ (s : ℝ) {w y : x.H.E}, x.F.energy.P (Iic (R*L^η)) w = w →
      let E := x.F.energy
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      Graph E.operator u y →
      let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
        factors.binding).trans factors.placement).trans factors.regular)
      let v := E.P (Ioi d) (x.F.free s u)
      let z := E.P (Ioi d) (x.F.free s y)
      ∃ ePre, Graph E.operator (V v) (V z + ePre) ∧ ‖ePre‖ ≤ C*‖w‖ := by
  obtain ⟨q, C₀, hq, hC₀, hPrefix⟩ :=
    rareReturn_outgoing_pre_radial_graphControl hFactors 1 zero_le_one
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 q)
  obtain ⟨D, hD, hMom⟩ := rareReturn_outgoing_capped_frame_moments A S hF hf hB hη m
  refine ⟨(C₀+1)*D, by positivity, ?_⟩
  intro L R b hL hR hRup hb s w y hw E u hy V v z
  obtain ⟨a, ha, haN⟩ := hMom hL hR hRup hb hw
  have hPositive := (freeOrbit x.F c.quantum).positive
  obtain ⟨a₀, ha₀, ha₀N⟩ := powerMono hPositive ((le_max_right (1 : ℝ) q).trans hm) ha
  obtain ⟨a₁, ha₁, ha₁N⟩ := powerMono hPositive ((le_max_left (1 : ℝ) q).trans hm) ha
  let u₀ := x.F.free s a₀
  let u₁ := x.F.free s a₁
  obtain ⟨hu₀, hu₀N⟩ := response_free_energyGraph q s ha₀
  obtain ⟨hu₁, hu₁N⟩ := response_free_energyGraph 1 s ha₁
  obtain ⟨r, hr, hrN⟩ := closing_apply_graphControl hPrefix
    (projectionGraph (measurableSet_Ioi (a := d)) (powerMeas q) hu₀)
  have hvGraph : Graph E.operator v z := projectionGraph measurableSet_Ioi freqMeas
    (boundedPreserves freqMeas (forwardBB c.hbar s) hy)
  have hz : E.P (Ioi d) u₁ = z+v := graphUnique
    (projectionGraph measurableSet_Ioi (powerMeas 1) hu₁) ((powerOne E v z).mpr hvGraph)
  refine ⟨r - V (z+v), (powerOne E _ _).mp ?_, ?_⟩
  · convert hr using 1
    rw [map_add]
    abel
  have hR : ‖r‖ ≤ C₀ * (D*‖w‖) := hrN.trans (mul_le_mul_of_nonneg_left
    ((response_projection_contract E measurableSet_Ioi u₀).trans (hu₀N.le.trans (ha₀N.trans haN))) hC₀.le)
  have hZ : ‖V (z+v)‖ ≤ D*‖w‖ := by
    rw [V.norm_map, ← hz]
    exact (response_projection_contract E measurableSet_Ioi u₁).trans (hu₁N.le.trans (ha₁N.trans haN))
  exact (norm_sub_le _ _).trans ((add_le_add hR hZ).trans_eq (by ring))

/-- A hard fractional late head misses the actual strict free-energy
column once the physical one-leg cap is below the fraction of the floor. -/
theorem rareReturn_outgoing_late_head_zero {h d a : ℝ} {v : x.H.E}
    (ha : 0 < a) (hSmall : h ≤ a*d) (hv : RareReturnLegCap x h v)
    (hFloor : x.F.energy.P (Ioi d) v = v)
    {Q : Op x.H} (hQ : IsSelfAdjoint Q)
    (hHard : ∀ w, QG.Scalar.Binding.OccupiedHard.HardFraction x a (Q w)) : Q v = 0 := by
  apply apply_eq_zero_of_inner hQ
  intro u
  apply inner_eq_zero_of_wave_disjoint
  intro n
  have hWave := energy_wave x (measurableSet_Ioi (a := d)) n v
  rw [hFloor] at hWave
  filter_upwards [hWave, hHard u n, hv n] with k hk hu hs σ hσ
  by_cases hkFloor : d < (freeTotal c.hbar k).1
  · obtain ⟨i, hi⟩ := hu σ hσ
    have hE : h < a * (freeTotal c.hbar k).1 := hSmall.trans_lt (mul_lt_mul_of_pos_left hkFloor ha)
    have hLeg : a * (freeTotal c.hbar k).1 ≤ c.hbar*‖k i‖ := by
      rw [reached_prefix_energy_eq, ← mass_mul_frequency]
      exact (mul_le_mul_of_nonneg_left hi reached_prefix_mass_pos.le).trans_eq'
        (by ring)
    exact congrFun (hs ⟨i, hE.trans_le hLeg⟩) σ
  · exact congrFun (hk.trans (ite_eq_right hkFloor)) σ

private theorem true_row_leg {n m : ℕ} {b : Radius} {p : Body.Calibration b}
    {hard : Bool} {g : Space3 → Sector n} {k : Shell (n+3)} {σ : Spins (n+3)}
    (hm : 1024 ≤ m) (hz : Body.sectionWave p x (scale m) true hard univ g k σ ≠ 0) :
    ∃ i, (1 : ℝ) < ScalarModel.BH.frequency c (k i) := by
  classical
  obtain ⟨τ, _, hrow, _⟩ := QG.Scalar.Binding.MarkerRows.sectionWave_witness p hz
  have hHard := hrow.2.2.2.2.2.2
  cases hard with
  | false => exact (hHard.1 rfl).elim
  | true =>
    have hn : (Body.num c (k ∘ fun i : Fin n => τ (Fin.castAdd 3 i))
        (Body.hardBand (scale m))) ≠ 0 := by
      rcases hHard.1 with h8 | h9
      · rw [h8]; decide
      · rw [h9]; decide
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp hn
    have hi' := (Finset.mem_filter.mp hi).2.1
    have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
    have hscale : (25 : ℝ) ≤ scale m := by
      unfold scale
      exact (by norm_num : (25 : ℝ) ≤ 1024^4).trans
        (pow_le_pow_left₀ (by norm_num) hm' 4)
    exact ⟨τ (Fin.castAdd 3 i), (show 1 ≤ scale m / 25 by linarith).trans_lt hi'⟩

private theorem cap_inner_true_row {b : Radius} {p : Body.Calibration b} {m : ℕ}
    {h : ℝ} {v u : x.H.E} (hm : 1024 ≤ m) (hv : RareReturnLegCap x h v)
    (hh : h ≤ c.mass) (hu : u ∈ Body.spanAt p x m true univ) : ⟪u,v⟫_ℂ = 0 := by
  apply inner_eq_zero_symm.mp
  let T := innerSL ℂ v
  apply show u ∈ T.ker from ?_
  apply closure_minimal _ T.isClosed_ker hu
  apply Submodule.span_le.mpr
  rintro z ⟨k, hk, n, g, hard, hOther, hWave⟩
  change ⟪v,z⟫_ℂ = 0
  apply inner_eq_zero_symm.mp
  apply cap_inner_zero hv
  intro j
  by_cases hj : j = n+3
  · subst j
    filter_upwards [hWave] with p' hp σ hs
    obtain ⟨i, hi⟩ := true_row_leg (hm.trans hk)
      (show Body.sectionWave p x (scale k) true hard univ g p' σ ≠ 0 by
        simpa only [scale, ← congrFun hp σ] using hs)
    refine ⟨i, ?_⟩
    rw [← mass_mul_frequency]
    exact hh.trans_lt (by simpa using mul_lt_mul_of_pos_left hi reached_prefix_mass_pos)
  · filter_upwards [hOther j hj] with p' hp σ hs
    exact (hs (congrFun hp σ)).elim

private theorem moving_window_floor
    {b : Radius} (p : Body.Calibration b) (key : MovingPatch) :
    ∀ e ∈ key.window (QG.Scalar.Binding.MovingVacancyGeometry.oldStrip p) QG.Scalar.Binding.MovingVacancyGeometry.lateStrip
      (QG.Scalar.Binding.MovingVacancyGeometry.defectReference p), (1/4 : ℝ) ≤ e := by
  open QG.Scalar.Binding.MovingVacancyGeometry in
  intro e he
  cases key with
  | defect j =>
    exact (div_le_div_of_nonneg_right (show 1 ≤ r j from one_le_pow₀ (by norm_num)) (by norm_num)).trans
      ((QG.Scalar.Binding.OccupiedBank.reference_lower p j).trans he.1)
  | oldCopy j k =>
    have h₀ : 0 < defectReference p j :=
      (div_pos (pow_pos (by norm_num) _) (by norm_num)).trans_le (QG.Scalar.Binding.OccupiedBank.reference_lower p j)
    have h₁ : 1 ≤ oldStrip p j := Nat.ceil_pos.mpr h₀
    have h₂ : (1 : ℝ) ≤ oldStrip p j := by exact_mod_cast h₁
    exact (by norm_num : (1/4 : ℝ) ≤ 1).trans (h₂.trans he.1)
  | lateCopy j k =>
    exact (by norm_num : (1/4 : ℝ) ≤ 1).trans
      ((show 1 ≤ r j from one_le_pow₀ (by norm_num)).trans ((Nat.le_ceil (r j)).trans he.1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
/-- Once the full late heads miss the strict high column, the selected
occupied map fixes it. The original old good component lies in the
true table row, and the reserve and both successors are physical vacancies. -/
theorem rareReturn_outgoing_selected_occupied_fixes_leg_cap {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    (O : QG.Scalar.Integration.RegisteredOccupiedInputs D) {h : ℝ} {v : completedHilbert.E}
    (hv : RareReturnLegCap (elementaryInputs c).witness h v) (hh : h ≤ c.mass/40)
    (hHead : ∀ j, O.Q j v = 0) : O.occupied.map v = v := by
  let x₀ := (elementaryInputs c).witness
  let p := QG.Scalar.Binding.radiusCalibration
  let price := QG.Scalar.Binding.MovingVacancyGeometry.defectReference p
  let V := QG.Scalar.Binding.OccupiedColumn.column D O.analyse O.budget O.heads
  let T := QG.Scalar.Binding.OccupiedColumn.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart
  have hVac {key : MovingPatch} {u : x₀.H.E}
      (hu : (QG.Scalar.Binding.MovingVacancyBanks.bank x₀ (QG.Scalar.Binding.MovingVacancyGeometry.oldStrip p)
        QG.Scalar.Binding.MovingVacancyGeometry.lateStrip price key).reads u) : ⟪u,v⟫_ℂ = 0 := by
    exact cap_inner_vacancy hv (moving_window_floor p key) (by linarith) hu
  change QG.Scalar.Binding.MovingCompletion.unitary T.completion v = v
  apply QG.Scalar.Binding.MovingCompletion.fixes_outside T.completion
  · intro d j
    change T.old.level d j v = 0
    apply apply_eq_zero_of_inner (T.old.projection d j).1
    intro w
    cases d with
    | zero =>
      have hOld := DFunLike.congr_fun
        (QG.Scalar.Binding.MovingPhysicalLevels.head_eq p .old price T.oldHeads T.oldApart j) w
      have hOld' : T.old.level 0 j w = (V j).second ((V j).second.adjoint w) := hOld
      rw [hOld']
      let a := (V j).second.adjoint w
      rw [QG.Scalar.Binding.OccupiedColumn.split D O.analyse O.budget O.heads j a]
      let good : completedHilbert.E := QG.Scalar.Binding.OccupiedSynthesis.good D O.analyse O.budget j (O.Q j a)
      let reserve : completedHilbert.E := QG.Scalar.Binding.OccupiedBank.reserve p O.heads j ((V j).root a)
      change ⟪good+reserve,v⟫_ℂ = 0
      rw [inner_add_left]
      have hMove : D.fixed.moving good = good :=
        QG.Scalar.Binding.OccupiedSynthesis.good_moving D O.analyse O.budget j (O.Q j a)
      have hg : good ∈ Body.spanAt p x₀ (QG.Scalar.Binding.GlobalTableSpectrum.floor n) true univ := by
        rw [← QG.Scalar.Binding.RowProjections.aggregateRange]
        refine ⟨good, ?_⟩
        conv_lhs => rw [← hMove]
        exact (DFunLike.congr_fun D.fixed.below good).trans hMove
      have hGood : ⟪good,v⟫_ℂ = 0 := cap_inner_true_row (le_max_left 1024 n) hv
        (hh.trans (by linarith [reached_prefix_mass_pos (c := c)])) hg
      have hReserve : ⟪reserve,v⟫_ℂ = 0 :=
        hVac (QG.Scalar.Binding.OccupiedBank.reads p O.heads j ((V j).root a))
      exact (congrArg₂ (· + ·) hGood hReserve).trans (zero_add 0)
    | succ d =>
      exact hVac (QG.Scalar.Binding.MovingPhysicalLevels.reads p .old price T.oldHeads T.oldApart j d w)
  · intro d j
    change T.late.level d j v = 0
    cases d with
    | zero =>
      exact (DFunLike.congr_fun (QG.Scalar.Binding.MovingPhysicalLevels.head_eq p .late price T.lateHeads T.lateApart j) v).trans (hHead j)
    | succ d =>
      apply apply_eq_zero_of_inner (T.late.projection (d+1) j).1
      intro w
      exact hVac (QG.Scalar.Binding.MovingPhysicalLevels.reads p .late price T.lateHeads T.lateApart j d w)

private theorem cap_inner_row_of_product {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}
    (D : QG.Scalar.Binding.BindingReserveInputs.Data x p n C τ) {h A : ℝ} {v u : x.H.E}
    (hh : 0 ≤ h) (hv : RareReturnLegCap x h v)
    (hEnergy : x.F.energy.P (Iic A) v = v)
    (hProduct : h*A ≤ c.mass^2 * p.κ^(-8/3 : ℝ)/8) (copy : Bool)
    (hu : u ∈ Body.spanAt p x (QG.Scalar.Binding.GlobalTableSpectrum.floor n) copy univ) : ⟪u,v⟫_ℂ = 0 := by
  apply inner_eq_zero_symm.mp
  let T := innerSL ℂ v
  apply show u ∈ T.ker from ?_
  apply closure_minimal _ T.isClosed_ker hu
  apply Submodule.span_le.mpr
  rintro z ⟨m, hm, k, g, hard, hOther, hWave⟩
  change ⟪v,z⟫_ℂ = 0
  apply inner_eq_zero_of_wave_disjoint
  intro j
  by_cases hj : j = k+3
  · subst j
    have hCut := energy_wave x (measurableSet_Iic (a := A)) (k+3) v
    rw [hEnergy] at hCut
    filter_upwards [hWave, hv (k+3), hCut] with q hq hSoft hCap σ hvσ
    by_contra hzσ
    have hSection : Body.sectionWave p x (scale m) copy hard univ g q σ ≠ 0 := by
      simpa only [scale, ← congrFun hq σ] using hzσ
    have hDim := (D.enclosure m ((le_max_right 1024 n).trans hm) copy hard k univ g q σ hSection).1
    obtain ⟨i, hi⟩ := (QG.Scalar.Binding.MarkerRows.sectionWave_support p hSection).1
    have hm0 : 0 < m := by
      have := (le_max_left 1024 n).trans hm
      omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hMarker := abs_lt.mp ((QG.Scalar.Binding.MarkerRows.marker_nonzero_iff hm0 copy _).mp hi)
    have hMarker' : (m : ℝ)/2 < (m : ℝ)^3 * ScalarModel.BH.frequency c (q i) := by
      cases copy <;> simp at hMarker <;> linarith [hMarker.1]
    have hFreq : 1/2 < (m : ℝ)^2 * ScalarModel.BH.frequency c (q i) := by
      have h := (mul_lt_mul_iff_right₀ (show 0 < (m : ℝ) by exact_mod_cast hm0)).mp
        (show (m : ℝ)*(1/2) < (m : ℝ)*((m : ℝ)^2 * ScalarModel.BH.frequency c (q i)) by
          convert hMarker' using 1 <;> ring)
      exact h
    have hTotal : (freeTotal c.hbar q).1 ≤ A := by
      by_contra hn
      change ¬ (freeTotal c.hbar q).1 ∈ Iic A at hn
      rw [ite_eq_right hn] at hCap
      exact hvσ (congrFun hCap σ)
    have hκ : 0 ≤ p.κ^(-8/3 : ℝ) := Real.rpow_nonneg p.price.1.le _
    have hPow : (m : ℝ)^2 ≤ (scale m)^(5/3 : ℝ) := calc
      _ ≤ (m : ℝ)^4 := pow_le_pow_right₀ hm1 (by decide)
      _ = (scale m)^(1 : ℝ) := by rw [Real.rpow_one, scale]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hm1) (by norm_num)
    have hEnergy' : (c.mass * p.κ^(-8/3 : ℝ) / 4) * (m : ℝ)^2 ≤ A := by
      have hLow : p.κ^(-8/3 : ℝ) * (m : ℝ)^2 / 4 ≤ Body.energy c q :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hκ) (by norm_num)).trans hDim
      rw [reached_prefix_energy_eq] at hTotal
      calc
        _ = c.mass * (p.κ^(-8/3 : ℝ) * (m : ℝ)^2 / 4) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hLow reached_prefix_mass_pos.le).trans hTotal
    have hLeg : c.hbar*‖q i‖ ≤ h := by
      by_contra! hn
      exact hvσ (congrFun (hSoft ⟨i, hn⟩) σ)
    rw [← mass_mul_frequency] at hLeg
    have hLeft := mul_lt_mul_of_pos_left hFreq
      (show 0 < c.mass^2 * p.κ^(-8/3 : ℝ) / 4 by positivity [reached_prefix_mass_pos (c := c), p.price.1])
    have hBound : (c.mass^2 * p.κ^(-8/3 : ℝ) / 4) *
        ((m : ℝ)^2 * ScalarModel.BH.frequency c (q i)) ≤ h*A := calc
      _ = (c.mass * ScalarModel.BH.frequency c (q i)) *
          ((c.mass * p.κ^(-8/3 : ℝ) / 4) * (m : ℝ)^2) := by ring
      _ ≤ h * ((c.mass * p.κ^(-8/3 : ℝ) / 4) * (m : ℝ)^2) :=
        mul_le_mul_of_nonneg_right hLeg (by positivity [reached_prefix_mass_pos (c := c), hκ])
      _ ≤ h*A := mul_le_mul_of_nonneg_left hEnergy' hh
    nlinarith only [hLeft, hBound, hProduct]
  · filter_upwards [hOther j hj] with q hq σ _
    exact congrFun hq σ

open private first_read assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph
open private le_half_scale from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
open private below from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion

/-- On the bounded energy side the marker support removes both original
binding rows. All remaining nonzero levels are above a positive scalar
vacancy floor, so the actual selected binding fixes the whole column. -/
theorem rareReturn_outgoing_binding_fixes_leg_cap_of_product {b : Radius}
    {p : Body.Calibration b} {n : ℕ} {C τ : ℝ} (D : QG.Scalar.Binding.BindingReserveInputs.Data x p n C τ)
    {h A : ℝ} {v : x.H.E} (hh : 0 ≤ h) (hv : RareReturnLegCap x h v)
    (hSmall : h ≤ c.mass/10) (hEnergy : x.F.energy.P (Iic A) v = v)
    (hProduct : h*A ≤ c.mass^2 * p.κ^(-8/3 : ℝ)/8) : D.binding D.physicalSymmetries v = v := by
  let G := D.fixed
  let F := QG.Scalar.Binding.BindingPhysicalChains.inputs G D.physicalSymmetries D.headApart
  let first := QG.Scalar.Binding.GlobalTableSpectrum.floor n
  have hAggregate (copy : Bool) : QG.Scalar.Binding.RowProjections.aggregate x p first copy v = 0 := by
    apply apply_eq_zero_of_inner (QG.Scalar.Binding.RowProjections.aggregateProjection x p first copy).1
    intro u
    apply cap_inner_row_of_product D hh hv hEnergy hProduct
    rw [← QG.Scalar.Binding.RowProjections.aggregateRange]
    exact ⟨u,rfl⟩
  have hMoving : G.moving v = 0 := by
    apply apply_eq_zero_of_inner G.project.1
    intro u
    rw [← DFunLike.congr_fun G.below u]
    change ⟪QG.Scalar.Binding.RowProjections.aggregate x p first true (G.moving u),v⟫_ℂ = 0
    have hSelf := (QG.Scalar.Binding.RowProjections.aggregateProjection x p first true).1.adjoint_eq
    calc
      _ = ⟪G.moving u,(QG.Scalar.Binding.RowProjections.aggregate x p first true).adjoint v⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = 0 := by rw [hSelf, hAggregate true, inner_zero_right]
  have hFixed : G.fixed v = 0 := by
    change QG.Scalar.Binding.RowProjections.aggregate x p first false v +
      (QG.Scalar.Binding.RowProjections.aggregate x p first true v - G.moving v) = 0
    simp [hAggregate, hMoving]
  change QG.Scalar.Binding.BindingChainAssembly.unitary F v = v
  have hFirst (d m : ℕ) : F.first.level d m v = 0 := by
    by_cases hm : first ≤ m
    · cases d with
      | zero =>
        have hP := DFunLike.congr_fun
          (below F.first G.fixed (QG.Scalar.Binding.BindingChainAssembly.first_head_sum F) m) v
        change F.first.level 0 m (G.fixed v) = F.first.level 0 m v at hP
        simpa only [hFixed, map_zero] using hP.symm
      | succ d =>
        apply apply_eq_zero_of_inner (F.first.projection (d+1) m).1
        intro u
        have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by
          have := (le_max_left 1024 n).trans hm
          omega)
        have hStrip : (1 : ℝ) ≤ QG.Scalar.Binding.BindingHeadSupport.firstStrip m :=
          (Real.one_le_rpow (one_le_pow₀ hm₀) (by norm_num)).trans (Nat.le_ceil _)
        exact cap_inner_vacancy hv (fun e he => hStrip.trans he.1)
          (by simpa [div_eq_mul_inv] using hSmall) (first_read F m d u)
    · have hz : F.first.level 0 m = 0 := by
        rw [QG.Scalar.Binding.BindingChainAssembly.first_head, QG.Scalar.Binding.BindingCopySupport.fixedRow_beforeFloor G (lt_of_not_ge hm)]
      have hZero : ∀ k, F.first.level k m = 0 := by
        intro k
        induction k with
        | zero => exact hz
        | succ k ih =>
          have hStep := (F.first.chain F.firstIntertwining).step k m
          change _ * F.first.level k m * _ = F.first.level (k+1) m at hStep
          rw [← hStep, ih, mul_zero, zero_mul]
      rw [hZero, zero_apply]
  have hAssigned (d : ℕ) (i : ℕ × ℕ) : F.assigned.level d i v = 0 := by
    obtain ⟨m, k⟩ := i
    cases k with
    | succ k =>
      apply apply_eq_zero_of_inner (F.assigned.projection d (m,k+1)).1
      intro u
      have hStrip : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      exact cap_inner_vacancy hv (fun e he => hStrip.trans he.1)
        (by simpa [div_eq_mul_inv] using hSmall) (assigned_read F m (k+1) d u)
    | zero =>
      have hz : QG.Scalar.Binding.BindingChainAssembly.stripProjection G m 0 = 0 := by
        by_cases hm : first ≤ m
        · apply QG.Scalar.Binding.BindingCopySupport.strip_eq_zero_of_disjoint G
          rw [Set.disjoint_left]
          intro e he hw
          have hm' : 1024 ≤ m := (le_max_left 1024 n).trans hm
          have hLow : (m : ℝ) ≤ e := ((le_half_scale hm').trans (block_lower_ge hm')).trans hw.1
          have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by omega)
          exact (show e < 1 by simpa [stripWindow] using he.2).not_ge (h₁.trans hLow)
        · exact QG.Scalar.Binding.BindingCopySupport.strip_beforeFloor G (lt_of_not_ge hm) 0
      have hHead : F.assigned.level 0 (m,0) = 0 := by
        rw [QG.Scalar.Binding.BindingChainAssembly.assigned_head F, hz, mul_zero, zero_mul]
      have hZero : ∀ k, F.assigned.level k (m,0) = 0 := by
        intro k
        induction k with
        | zero => exact hHead
        | succ k ih =>
          have hStep := (F.assigned.chain F.assignedIntertwining).step k (m,0)
          change _ * F.assigned.level k (m,0) * _ = F.assigned.level (k+1) (m,0) at hStep
          rw [← hStep, ih, mul_zero, zero_mul]
      rw [hZero, zero_apply]
  have hz : F.head v = 0 := norm_eq_zero.mp (by rw [F.headNorm, hFixed, norm_zero])
  change F.head v + F.assigned.shift (F.first.shift.toContinuousLinearMap.adjoint v) = v
  rw [hz, F.first.adjoint_identityOutside v hFirst, F.assigned.shift_identityOutside v hAssigned, zero_add]

/-- The physical small-square placement test applies on the joint
one-leg and energy cap. No occupation cutoff is used. -/
theorem rareReturn_outgoing_placement_fixes_square_cap (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (P : Unitary x.H x.H) {h A J₀ : ℝ}
    (hh : 0 ≤ h) {v : x.H.E} (hv : RareReturnLegCap x h v)
    (hEnergy : x.F.energy.P (Iic A) v = v) (hGap : h*A/c.hbar^2 < J₀)
    (hPlace : ∀ u, P ((responseSquareObservable.spectral S).P (Iio J₀) u) =
      (responseSquareObservable.spectral S).P (Iio J₀) u) : P v = v := by
  have hFixed : (responseSquareObservable.spectral S).P (Iio J₀) v = v := by
    apply S.ext
    intro n
    have he := energy_wave x (measurableSet_Iic (a := A)) n v
    rw [hEnergy, hF] at he
    have hv' := hv n
    rw [hF] at hv'
    filter_upwards [responseSquareObservable.spectral_event S _ measurableSet_Iio n v, he, hv']
      with k hk he hs
    rw [hk]
    by_cases hz : S.wave n v k = 0
    · simp [hz]
    have hLeg (i : Fin n) : c.hbar*‖k i‖ ≤ h := by
      by_contra! hBad
      exact hz (hs ⟨i,hBad⟩)
    have hTotal : (freeTotal c.hbar k).1 ≤ A := by
      by_contra hTooHigh
      change ¬ (freeTotal c.hbar k).1 ∈ Iic A at hTooHigh
      rw [ite_eq_right hTooHigh] at he
      exact hz he
    suffices hsq : responseSquareObservable.value n k ∈ Iio J₀ by rw [ite_eq_left hsq]
    change responseSquareObservable.value n k < J₀
    refine lt_of_le_of_lt ?_ hGap
    change (∑ i : Fin n, ‖k i‖^2) ≤ h*A/c.hbar^2
    rw [freeTotal_time] at hTotal
    rw [le_div_iff₀ (by positivity [c.quantum]), Finset.sum_mul]
    calc
      _ ≤ ∑ i : Fin n, h * (c.hbar*‖k i‖) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ = (c.hbar*‖k i‖) * (c.hbar*‖k i‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hLeg i) (by positivity [c.quantum])
      _ = h * ∑ i : Fin n, c.hbar*‖k i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hTotal hh
  simpa only [hFixed] using hPlace v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
/-- The first three literal maps of the selected family fix the whole strict soft column.
The clock shell supplies the hard-fraction premise. -/
theorem rareReturn_outgoing_selected_first_three_fixed {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : QG.Scalar.Integration.RegisteredOccupiedInputs D} (L : QG.Scalar.Integration.RegisteredOpeningColumns O)
    (H : L.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (O.Q j w))
    {h d : ℝ} {v : completedHilbert.E}
    (hv : RareReturnLegCap (elementaryInputs c).witness h v)
    (hSmall : h ≤ c.mass/40) (hGap : h ≤ d/20)
    (hFloor : (elementaryInputs c).witness.F.energy.P (Ioi d) v = v) :
    let F := L.family H P
    F.clockRotation.map.symm (F.occupied.map (F.emission.map v)) = v := by
  intro F
  have hHalf : h ≤ c.mass/2 := hSmall.trans (by linarith [reached_prefix_mass_pos (c := c)])
  have hLate (j : ℕ) : O.Q j v = 0 :=
    rareReturn_outgoing_late_head_zero (by norm_num) (by linarith only [hGap])
      hv hFloor (O.heads.project j).1 (hHard j)
  have hEmit := (rareReturn_outgoing_emission_fixes_leg_cap L.generators hv hHalf).1
  have hOcc := rareReturn_outgoing_selected_occupied_fixes_leg_cap O hv hSmall hLate
  have hClock := (rareReturn_outgoing_clock_fixes_leg_cap (L.clock P) hv hHalf hLate).2
  obtain ⟨_, _, _, hO, hE, hC⟩ := L.family_maps H P
  have hEmission : F.emission.map v = v :=
    (congrArg (fun U : Unitary (elementaryBoundary c).H (elementaryBoundary c).H => U v) hE).trans hEmit
  have hOccupied : F.occupied.map v = v :=
    (congrArg (fun U : Unitary (elementaryBoundary c).H (elementaryBoundary c).H => U v) hO).trans hOcc
  have hRotation : F.clockRotation.map.symm v = v :=
    (congrArg (fun U : Unitary (elementaryBoundary c).H (elementaryBoundary c).H => U.symm v) hC).trans hClock
  rw [hEmission, hOccupied, hRotation]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
/-- The same selected word through binding fixes the joint strict lower
and bounded upper column. The hypotheses apply to the actual energy
image as well, since both projections preserve it. -/
theorem rareReturn_outgoing_selected_first_four_fixed {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : QG.Scalar.Integration.RegisteredOccupiedInputs D} (L : QG.Scalar.Integration.RegisteredOpeningColumns O)
    (H : L.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (O.Q j w))
    {h d A : ℝ} {v : completedHilbert.E}
    (hh : 0 ≤ h) (hv : RareReturnLegCap (elementaryInputs c).witness h v)
    (hSmall : h ≤ c.mass/40) (hGap : h ≤ d/20)
    (hFloor : (elementaryInputs c).witness.F.energy.P (Ioi d) v = v)
    (hEnergy : (elementaryInputs c).witness.F.energy.P (Iic A) v = v)
    (hProduct : h*A ≤ c.mass^2 * QG.Scalar.Binding.radiusCalibration.κ^(-8/3 : ℝ)/8) :
    let F := L.family H P
    F.binding.map (F.clockRotation.map.symm (F.occupied.map (F.emission.map v))) = v := by
  intro F
  rw [rareReturn_outgoing_selected_first_three_fixed L H P hHard hv hSmall hGap hFloor]
  obtain ⟨_, _, hB, _⟩ := L.family_maps H P
  have hMap := congrArg (fun U : Unitary (elementaryBoundary c).H (elementaryBoundary c).H => U v) hB
  exact hMap.trans (rareReturn_outgoing_binding_fixes_leg_cap_of_product D hh hv
    (hSmall.trans (by linarith [reached_prefix_mass_pos (c := c)])) hEnergy hProduct)

/-- All three support inequalities needed through binding hold
uniformly under the bounded-count window's one-leg cap. -/
theorem rareReturn_outgoing_bounded_prefix_thresholds (c : Constants) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ h ≤ L^(-1/4 : ℝ),
      h ≤ c.mass/40 ∧ h ≤ d/20 ∧
        h*(c.mass*L^(1/32 : ℝ)) ≤ c.mass^2 * QG.Scalar.Binding.radiusCalibration.κ^(-8/3 : ℝ)/8 := by
  have hm := reached_prefix_mass_pos (c := c)
  have hκ := QG.Scalar.Binding.radiusCalibration.price.1
  have hLeg := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/4 by norm_num)
  have hDecay : Tendsto (fun L : ℝ => c.mass * L^(-(7/32 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7/32 by norm_num)).const_mul c.mass
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hLeg.eventually_le_const (show 0 < c.mass/40 by positivity),
    hLeg.eventually_le_const (show 0 < d/20 by positivity),
    hDecay.eventually_le_const
      (show 0 < c.mass^2 * QG.Scalar.Binding.radiusCalibration.κ^(-8/3 : ℝ)/8 by positivity)]
    with L hL hMass hFloor hProd
  intro h hh
  refine ⟨hh.trans (by simpa [neg_div] using hMass),
    hh.trans (by simpa [neg_div] using hFloor), ?_⟩
  calc
    _ ≤ L^(-1/4 : ℝ)*(c.mass*L^(1/32 : ℝ)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = c.mass*L^(-(7/32 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hL)]
      norm_num
    _ ≤ _ := hProd

end QG.Scalar.Fields
