import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSparseDebit
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform
import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

/-! The first hit of the main threshold and the subsequent sparse
visits have separate failure rates. The date uses the physical mass
debit even as the stage constants become large. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PartnerPorts
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Evaporation.TerminalSparseFlight

open QG.Scalar.Microscopic MainMassFlight MainMassReference MainMassDrift MainMassTruncation
open StationaryFirstZeroTrace PhysicalStationaryOpening TerminalSparseDebit
open QG.Scalar.Records (degreeLines refiningMesh)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private main_clippedContact_uniform physicalStep_tendsto_zero cutoff_le_root
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform
open private installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

set_option autoImplicit false

/-- Price clipping, the two excursions, and all the sparse visits at
the smaller of the two decay rates. -/
private theorem failure {Y B e : ℝ} (hY : 0 < Y) (hB : 0 < B) (he : 0 < e) :
    ∃ γ > (0 : ℝ), ∀ᶠ M : ℝ in atTop, ∀ N K : ℕ,
      let L := Real.log M ^ 2
      let θ := MainMassAsymptotic.tilt Y B L M
      ((N + K : ℕ) : ℝ) * (L / M ^ 2) ≤ Y →
      (N : ℝ) * (11 * Real.exp (-4 * L)) +
        2 * Real.exp (N * ((B * L / 2)^2 * θ^2 / 2) - θ * (M * L^2)) +
        (K : ℝ) * Real.exp (-e * L) ≤ Real.exp (-γ * L) := by
  let a := 2 / (Y * B ^ 2)
  let d := min 4 (min a e)
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := lt_min (by norm_num) (lt_min ha he)
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [eventually_ge_atTop (11 * Y + 2), eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (6 / d)]
    with M hC hM₁ hlog hscale N K L θ hT
  have hM := zero_lt_one.trans_le hM₁
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hN := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_add_right N K)) (div_nonneg hL₀ (sq_nonneg M))).trans hT
  have hcount : ((N + K : ℕ) : ℝ) ≤ Y * M^2 := by
    rw [← mul_div_assoc] at hT
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hL).trans
      ((div_le_iff₀ (by positivity)).mp hT)
  let r := Real.exp (-d * L)
  have h₁ : Real.exp (-4 * L) ≤ r :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hL₀)
  have h₂ : Real.exp (N * ((B * L / 2)^2 * θ^2 / 2) - θ * (M * L^2)) ≤ r := by
    refine (MainMassAsymptotic.optimized_exponential_le hY hB hL₀ hM hN).trans
      (Real.exp_le_exp.mpr ?_)
    have hda : d ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [neg_mul] using neg_le_neg (mul_le_mul hda (le_self_pow₀ hL
      (by decide : (3 : ℕ) ≠ 0)) hL₀ ha.le)
  have h₃ : Real.exp (-e * L) ≤ r :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
      ((min_le_right _ _).trans (min_le_right _ _))) hL₀)
  calc
    _ ≤ (N * 11 + 2 + K : ℝ) * r := by
      rw [add_mul, add_mul, mul_assoc]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
    _ ≤ M ^ 3 * r := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      rw [Nat.cast_add] at hcount
      nlinarith only [hcount, Nat.cast_nonneg (α := ℝ) K, one_le_pow₀ hM₁ (n := 2),
        mul_le_mul_of_nonneg_right hC (sq_nonneg M)]
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hscale) (zero_le_one.trans hlog)
      rw [← Real.exp_log hM, ← Real.exp_nat_mul]
      change Real.exp (3 * Real.log M) * Real.exp (-d * L) ≤ Real.exp (-(d / 2) * L)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp only [L]; nlinarith only [hs])

/-- The actual normalized time paid by the sparse part of stage k. -/
def sparseTime (k : ℕ) := (meshReciprocal k / 2) ^ 2 / sparseDebit (refiningMesh k).rate

theorem sparseTime_zero : Tendsto sparseTime atTop (𝓝 0) := sparseDuration_tendsto

set_option maxHeartbeats 1500000 in
/-- Uniform in the layout, the installed comparison data and the
incoming main level. At this fixed stage the design threshold precedes
the mass threshold. The normalized extra date is independent of D. -/
theorem staged_survival (F : Barrier) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, ∀ D : StageDesign, C₀ ≤ D.C → ∃ Mmin γ : ℝ, 0 < γ ∧
      ∀ {S : Schedule} {s : IdleLaw.Setting} (L : LivePartnerLayout S s), Mmin ≤ s.2.1 →
      let d := D.mesh L k
      ∀ {initial : ℕ} (A : Allocation d) (root : UpperLevel (d := d) initial)
        (G : StationaryContactData d) (E : ExteriorFallbackMargins d), main d root.val →
      ∃ N : ℕ, N + 1 ≤ root.val ∧
        (∫ U, (survivalEffect A root (F := F) G E (N+1) U).trace.re / (dimension d root.val : ℝ)
          ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ Real.exp (-γ * length₂ s) ∧
        ((N+1 : ℕ) : ℝ) * period d ≤ (1 + d.ε) * s.2.1 ^ 3 *
          (travelTime (mainMassRate d F) (mass s root.val / s.2.1) d.x₀ + sparseTime k + δ) := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  let x₀ := a / 2
  let lo := x₀ / 2
  let H := (k : ℝ) + 2
  let K := ((degreeLines k).card : ℝ)
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  obtain ⟨ha, ha₁⟩ := meshReciprocal_bounds k
  have hx : 0 < x₀ := half_pos ha
  have hlo : 0 < lo := half_pos hx
  have hlo₂ : lo ≤ 2 := by dsimp only [lo, x₀, a]; linarith only [ha₁]
  have hH : 0 < H := by dsimp [H]; positivity
  have hK : 0 ≤ K := Nat.cast_nonneg _
  obtain ⟨C₀, hsparse⟩ := sparseDebit_uniform ρ a x₀ H K hρ ha hx hH.le hK
  obtain ⟨B, hB, D₀, hD, Mclip, hclip⟩ := main_clippedContact_uniform ρ a x₀ H K hρ ha hx hH.le hK
  obtain ⟨lower, upper, lip, hl, hu, hband⟩ :=
    uniformRateBand F (degreeLines k) ρ a H K 1 lo 2 hρ ha hH hK zero_lt_one hlo hlo₂
  refine ⟨C₀, fun D hC => ?_⟩
  obtain ⟨Mtail, e, he, htail⟩ := hsparse D.C (zero_lt_one.trans D.C_gt_one)
  let b := sparseDebit ρ
  have hb : 0 < b := sparseDebit_pos hρ
  let slack := min (x₀ / 4) (δ * lower / 2)
  have hsl : 0 < slack := lt_min (by positivity) (by positivity)
  have hsl₁ : slack ≤ x₀ / 4 := min_le_left _ _
  have hsl₂ : slack / lower ≤ δ / 2 :=
    (div_le_iff₀ hl).mpr ((min_le_right _ _).trans_eq (by ring))
  let Y := 2 / lower + x₀^2 / b + 3
  have hY : 0 < Y := by unfold Y; positivity
  obtain ⟨γ, hγ, hprob⟩ := failure hY hB he
  let euler := (lip : ℝ) * upper^2 / lower
  have heu := MainMassAsymptotic.eulerBudget_eventually_lt (Y := Y) lip.coe_nonneg hD.le
    (show 0 ≤ euler by unfold euler; positivity) hsl
  have hLlim : Tendsto (fun M : ℝ => Real.log M ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have hstep := physicalStep_tendsto_zero.eventually (gt_mem_nhds (show
    0 < min 1 (min (x₀ / (4 * (1 + upper))) (δ / 6)) from
      lt_min zero_lt_one (lt_min (by positivity) (by positivity))))
  obtain ⟨Mmin, hmin⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop Mclip).and
      ((eventually_ge_atTop Mtail).and
        ((hLlim.eventually_ge_atTop (max 1 (max (4 * Real.pi) (2 * Real.pi * Y / x₀)))).and
          (hstep.and (heu.and hprob))))))
  refine ⟨Mmin, γ, hγ, ?_⟩
  intro S s L hMmin d initial A root G E hmain
  let M := s.2.1
  let ℓ := length₂ s
  let Δ := physicalStep s
  let start := mass s root.val / M
  let target := x₀ - slack
  let n := physicalHitIndex d F start target
  let m := sparseVisitAfterMain d b
  obtain ⟨hM, hc, ht, hℓ, hΔ, hE, hf⟩ := hmin M hMmin
  have hℓ₁ : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hΔ₁ : Δ ≤ 1 := hΔ.le.trans (min_le_left _ _)
  have hΔδ : Δ ≤ δ / 6 := hΔ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [ha₁, Nat.cast_nonneg (α := ℝ) k]
  have hbin : 2 * (2 * Real.pi / ℓ) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hℓ₀, one_mul]
    linarith only [show 4 * Real.pi ≤ ℓ from (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)]
  have hstart : x₀ ≤ start := (le_div_iff₀ hM).mpr hmain.1
  have htwo : start ≤ 2 := (div_le_iff₀ hM).mpr hmain.2
  have hp : lo ≤ target := by dsimp only [target, lo]; linarith only [hsl₁, hx]
  have ht₀ := hlo.trans_le hp
  have ht₁ : target ≤ start := (sub_le_self _ hsl.le).trans hstart
  have band {u v : ℝ} (hu : lo ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :=
    hband d hM hℓ₁ le_rfl le_rfl le_rfl le_rfl Finset.Subset.rfl hw hbin hu huv hv
  obtain ⟨flight, hfl, hfu, hfp⟩ := band le_rfl (hp.trans ht₁) htwo
  obtain ⟨full, _, _, hlip⟩ := band le_rfl hlo₂ le_rfl
  have hU : 0 < upper := by
    obtain ⟨h₁, h₂⟩ := flight.bounds start ⟨flight.ordered, le_rfl⟩
    exact (flight.lower_pos.trans_le (h₁.trans h₂)).trans_eq hfu
  have hfull : Δ ≤ (target - lo) / flight.upper := by
    rw [hfu, le_div_iff₀ hU]
    have hsmall : Δ ≤ x₀ / (4 * (1 + upper)) :=
      hΔ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsmall' := (le_div_iff₀ (by positivity : 0 < 4 * (1 + upper))).mp hsmall
    have hd : 0 < Δ := physicalStep_pos hM hℓ₀
    dsimp only [target, lo]
    nlinarith only [hsmall', hd, hsl₁]
  have htime := (physical_hit_time_bounds flight hM hℓ₀ ⟨hp, ht₁⟩).2
  have htravel := (flight.travelTime_diff_bounds ⟨hp, ht₁⟩ ⟨flight.ordered, le_rfl⟩ ht₁).2
  rw [show travelTime (mainMassRate d F) start start = 0 by simp [travelTime],
    sub_zero, hfl] at htravel
  have hmax := htravel.trans (div_le_div_of_nonneg_right (show start - target ≤ 2 by
    linarith only [htwo, ht₀]) hl.le)
  change (n : ℝ) * Δ < travelTime (mainMassRate d F) start target + Δ at htime
  have htime' := (sparseVisitAfterMain_bounds d hM hℓ₀ hb).2
  change (m : ℝ) * Δ ≤ x₀^2 / b + 2 * Δ at htime'
  have hnm : ((n + m : ℕ) : ℝ) * Δ ≤ Y := by
    rw [Nat.cast_add, add_mul]
    dsimp only [Y]
    linarith only [htime, hmax, htime', hΔ₁]
  have hn : (n : ℝ) * Δ ≤ Y :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right n m))
      (physicalStep_pos hM hℓ₀).le).trans hnm
  have hbudget := hE n hn
  rw [MainMassAsymptotic.eulerBudget, ← MainMassAsymptotic.normalized_threshold hM.ne'] at hbudget
  have hcost : flight.eulerConstant = euler := by rw [RateBand.eulerConstant, hfp, hfu, hfl]
  let g := installed A (F := F) (identityData (initial := initial) G) E
  have hmom := hclip hc d le_rfl le_rfl le_rfl le_rfl le_rfl g
  have hLip : LipschitzOnWith lip (mainMassRate d F) (Icc lo 2) := hlip ▸ full.lipschitz
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hℓ₀)
  have hout := survival_at_reference_flight A root (F := F) G E hM hℓ₀
    hs.le flight hLip hmain hsl hp hfull
    hB.le (show 0 ≤ D₀ * ℓ / M ^ 2 + 22 * Real.exp (-2 * ℓ) by positivity)
    (show 0 < M * ℓ ^ 2 by positivity) (MainMassAsymptotic.tilt_pos hY hB hℓ₀ hM).le
    (show 0 ≤ 11 * Real.exp (-4 * ℓ) by positivity) (Real.exp_nonneg _) hb
    (fun z hz => (hmom z hz).1) (fun z hz => (hmom z hz).2)
    (htail ht d le_rfl le_rfl le_rfl le_rfl le_rfl hC le_rfl g)
    (by rw [hcost]; exact hbudget)
  have hbound : 2 * Real.pi * Y ≤ x₀ * ℓ^2 := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
    rw [mul_comm x₀]
    exact (div_le_iff₀ hx).mp (h.trans (le_self_pow₀ hℓ₁ (by decide)))
  have hshort := cutoff_le_root hM hℓ₀ hmain (le_rfl : x₀ ≤ d.x₀) hnm hbound
  have hm : 0 < m := Nat.zero_lt_succ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (show n + m ≠ 0 by omega)
  change n + m = N + 1 at hN
  refine ⟨N, hN ▸ hshort, ?_, ?_⟩
  · rw [← hN]
    exact hout.1.trans (hf n m hnm)
  · rw [← hN, physical_period_of_visit d hM]
    have hε : 0 < d.ε := d.allowed.2.2.2.2.2.1.1
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (pow_nonneg hM.le _))
    have ht' := hout.2
    rw [hfl] at ht'
    change ((n + m : ℕ) : ℝ) * Δ ≤
      travelTime (mainMassRate d F) start d.x₀ + slack / lower + sparseTime k + 3 * Δ at ht'
    change ((n + m : ℕ) : ℝ) * Δ ≤ travelTime (mainMassRate d F) start d.x₀ + sparseTime k + δ
    linarith only [ht', hsl₂, hΔδ]

end QG.Scalar.Evaporation.TerminalSparseFlight
