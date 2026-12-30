import QG.Scalar.Measurements.Survey.Rim.PilotRimFrozenScale

/-! Uniform frozen-slot derivative bounds on a small prior with smooth coordinate charts. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open Filter Set
open scoped ContDiff Topology

open private rimFrozen_scaleBound from QG.Scalar.Measurements.Survey.Rim.PilotRimFrozenScale

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c} {e : Canonical.Background x}
  {S : History → Tangent}

theorem pilotRimFrozen (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ d > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} (P : Prior e χ b H),
    (∀ θ : P.box, xNorm 6 (energyData c (P.z θ.val)) ≤ d) →
    (∀ m : ℕ, ∃ y : Param × ℝ → Phase,
      (∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ContDiffAt ℝ ∞ y (θ.val,t)) ∧
      ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, y (θ.val,t) =
        coordinates m (F.flow (energyData c (P.z θ.val)) t)) →
    ∃ M ≥ (1:ℝ), ∀ θ : P.box, ∀ t ∈ Ioo 0 P.time, ∀ m r : ℕ, m+r ≤ 48 → ∀ q, SmoothEnergy q →
      ‖iteratedDeriv r (fun s => coordinates m
        (F.gradient.linearization (F.flow (energyData c (P.z θ.val)) s) q)) t‖ ≤ M * xNorm (m+r) q := by
  classical
  obtain ⟨ρ, hρ, hρF, L, hL, hDrift⟩ := stationJet_drift F
  obtain ⟨σ, hσ, _, J, hJ, hGraph⟩ := stationJet_graph F 0 2 (zero_le_one.trans hL)
  have hGrowth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let η := min ρ (min σ 1)
  have hη : 0 < η := lt_min hρ (lt_min hσ zero_lt_one)
  let d := (η/2) / F.growth
  have hd : 0 < d := div_pos (half_pos hη) hGrowth
  refine ⟨d, hd, ?_⟩
  intro χ b H P hSize hChart
  let y (θ : Param) := F.flow (energyData c (P.z θ))
  have hSmall (θ : P.box) (s : ℝ) (hs : s ∈ Icc (0:ℝ) P.time) :
      SmoothEnergy (y θ.val s) ∧ xNorm 6 (y θ.val s) < η := by
    obtain ⟨hy, hySize⟩ := stationPrior_growth hF (stationPrior_regular θ) hs hd (hSize θ)
    have hProd : F.growth * d = η / 2 := by dsimp only [d]; field_simp
    rw [hProd] at hySize
    exact ⟨hy, hySize.trans_lt (half_lt_self hη)⟩
  have hy (θ : Param) (hθ : θ ∈ P.box) (s : ℝ) (hs : s ∈ Icc (0:ℝ) P.time) :
      inBall F.gradient.radius (y θ s) ∧ SmoothEnergy (y θ s) := by
    obtain ⟨hSmooth, hηBound⟩ := hSmall ⟨θ,hθ⟩ s hs
    have hNorm := (lower_X (by decide : 2 ≤ 6) (hSmooth 6)).2.trans_lt hηBound
    exact ⟨⟨hSmooth 2, hNorm.trans_le ((min_le_left ρ _).trans hρF)⟩, hSmooth⟩
  have hLarge (m r : ℕ) (hmr : 2 ≤ m+r) :
      ∃ K ≥ (0:ℝ), ∀ θ : P.box, ∀ t ∈ Ioo (0:ℝ) P.time, ∀ q, SmoothEnergy q →
        ‖iteratedDeriv r (fun s => coordinates m (F.gradient.linearization (y θ.val s) q)) t‖ ≤
          K * xNorm (m+r) q := by
    obtain ⟨Y, hY, hYeq⟩ := hChart (m+r)
    have hCompact : IsCompact P.box := isCompact_closedBall _ _
    obtain ⟨K, hK, h⟩ := rimFrozen_scaleBound hCompact y hy m r hmr Y
      (fun θ hθ => hY ⟨θ,hθ⟩) (fun θ hθ => hYeq ⟨θ,hθ⟩)
    exact ⟨K, hK, fun θ => h θ.val θ.property⟩

  have hZero (θ : P.box) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) P.time) (m : ℕ) (hm : m ≤ 1)
      (q : Amp) (hq : SmoothEnergy q) :
      ‖iteratedDeriv 0 (fun s => coordinates m (F.gradient.linearization (y θ.val s) q)) t‖ ≤
        L * xNorm m q := by
    obtain ⟨hSmooth, hNorm⟩ := hSmall θ t (Ioo_subset_Icc_self ht)
    obtain ⟨_, _, _, _, hLinear⟩ := hDrift hSmooth (hNorm.trans_le (min_le_left _ _))
    obtain ⟨hOut, hBound⟩ := hLinear m (hm.trans (by decide)) q hq
    rw [iteratedDeriv_zero]
    exact (coordinates_norm_le_xNorm (hOut m)).trans hBound

  have hOne (θ : P.box) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) P.time) (q : Amp) (hq : SmoothEnergy q) :
      ‖iteratedDeriv 1 (fun s => coordinates 0 (F.gradient.linearization (y θ.val s) q)) t‖ ≤
        J * xNorm 1 q := by
    let u := vectorField (F.gradient.grad (y θ.val t))
    let v := gradientRate F (y θ.val t) u q
    let A (s : ℝ) := F.gradient.linearization (y θ.val s) q
    let L₀ : Phase →L[ℝ] Phase := scaleBase ∘L scaleBase
    obtain ⟨hSmooth, hNorm⟩ := hSmall θ t (Ioo_subset_Icc_self ht)
    obtain ⟨hU, hU₄, _, _, _⟩ := hDrift hSmooth (hNorm.trans_le (min_le_left _ _))
    have hRadius : inBall σ (y θ.val t) :=
      ⟨hSmooth 2, ((lower_X (by decide : 2 ≤ 6) (hSmooth 6)).2.trans_lt hNorm).trans_le
        ((min_le_right ρ _).trans (min_le_left σ 1))⟩
    have hNorm₃ : xNorm 3 (y θ.val t) ≤ L :=
      ((lower_X (by decide : 3 ≤ 6) (hSmooth 6)).2.trans hNorm.le).trans
        (((min_le_right ρ _).trans (min_le_right σ 1)).trans hL)
    let inputs : Fin 2 → Amp := ![u,q]
    have hInputs (i : Fin 2) : SmoothEnergy (inputs i) := by fin_cases i <;> assumption
    have hOther (i : Fin 2) (hi : i ≠ 1) : xNorm 2 (inputs i) ≤ L := by
      fin_cases i
      · exact (lower_X (by decide : 2 ≤ 4) (hU 4)).2.trans hU₄
      · exact (hi rfl).elim
    obtain ⟨hV, hvBound⟩ := hGraph hRadius hSmooth hNorm₃ hInputs 1 hOther
    change SmoothEnergy v at hV
    change xNorm 0 v ≤ J * xNorm 0 q at hvBound
    obtain ⟨_, T, hT, hInterval⟩ := stationPrior_interval hF θ
    have ht' : t ∈ Ioo (-T) T :=
      ⟨(neg_nonpos.mpr (P.future.1.le.trans hT)).trans_lt ht.1, ht.2.trans_le hT⟩
    obtain ⟨_, _, _, _, _, hD, _, _⟩ := stationGradientTime F hInterval ht' hq
    change HasDerivAt (coordinates 2 ∘ A) (coordinates 2 v) t at hD
    have hDerivative := L₀.hasFDerivAt.comp_hasDerivAt t hD
    have hLower (w : Amp) (hw : SmoothEnergy w) : coordinates 0 w = L₀ (coordinates 2 w) := by
      change coordinates 0 w = scaleBase (scaleBase (coordinates 2 w))
      rw [← coordinates_lower (hw 2), ← coordinates_lower (hw 1)]
    have hEq : (fun s => L₀ ((coordinates 2 ∘ A) s)) =ᶠ[𝓝 t] (fun s => coordinates 0 (A s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hb := hy θ.val θ.property s (Ioo_subset_Icc_self hs)
      exact (hLower (A s) (F.gradient.linearization_smoothEnergy hb.1 hb.2 hq)).symm
    have hDeriv : HasDerivAt (fun s => coordinates 0 (A s)) (coordinates 0 v) t :=
      (hDerivative.congr_of_eventuallyEq hEq.symm).congr_deriv (hLower v hV).symm
    rw [iteratedDeriv_one]
    change ‖deriv (fun s => coordinates 0 (A s)) t‖ ≤ _
    rw [hDeriv.deriv]
    exact ((coordinates_norm_le_xNorm (hV 0)).trans hvBound).trans
      (mul_le_mul_of_nonneg_left (lower_X (by decide : 0 ≤ 1) (hq 1)).2 (zero_le_one.trans hJ))

  let Indices := Fin 49 × Fin 49
  have hEach (p : Indices) : ∃ K ≥ (0:ℝ), ∀ θ : P.box, ∀ t ∈ Ioo (0:ℝ) P.time,
      ∀ q, SmoothEnergy q →
        ‖iteratedDeriv p.2.val (fun s => coordinates p.1.val
          (F.gradient.linearization (y θ.val s) q)) t‖ ≤ K * xNorm (p.1.val+p.2.val) q := by
    by_cases h : 2 ≤ p.1.val+p.2.val
    · exact hLarge p.1.val p.2.val h
    by_cases hr : p.2.val = 0
    · have hm : p.1.val ≤ 1 := by omega
      exact ⟨L, zero_le_one.trans hL, fun θ t ht q hq => by
        simpa only [hr, Nat.add_zero] using hZero θ t ht p.1.val hm q hq⟩
    have hr' : p.2.val = 1 := by omega
    have hm' : p.1.val = 0 := by omega
    exact ⟨J, zero_le_one.trans hJ, fun θ t ht q hq => by
      simpa only [hr', hm', Nat.zero_add] using hOne θ t ht q hq⟩
  choose K hK hBound using hEach
  let M := max 1 (∑ p, K p)
  refine ⟨M, le_max_left _ _, ?_⟩
  intro θ t ht m r hmr q hq
  let p : Indices := (⟨m, by omega⟩, ⟨r, by omega⟩)
  have hKM : K p ≤ M := (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ p)).trans
    (le_max_right _ _)
  exact (hBound p θ t ht q hq).trans (mul_le_mul_of_nonneg_right hKM (xNorm_nonneg _ _))

end QG.Scalar.Measurements.Stations
