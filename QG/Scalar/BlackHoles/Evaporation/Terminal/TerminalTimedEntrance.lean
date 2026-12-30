import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSparseFlight
import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedDyadSelection

/-! The measured terminal deadline is imposed on the very same
occupied net as the logical residence test, before drawing any mixers. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Canonical.BH.IdleLaw (Live entry)
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Evaporation.TerminalTimedEntrance

open QG.Scalar.Microscopic StationaryFirstZeroTrace StationaryFirstZeroSelection
open PhysicalStationaryOpening MainMassReference MainMassFlight TerminalSparseFlight
open QG.Scalar.Records (degreeLines refiningMesh)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- A survival trace on a predetermined visit controls the same
half-net used at the earlier logical threshold. -/
private theorem survival_on_net {ρ a γ : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hγ : 0 < γ) (q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j → r s.1 / 3 ≤ s.2.1 →
      ∀ (d : Mesh s) {initial : ℕ} (A : Allocation d) (root : UpperLevel (d := d) initial)
        (G : StationaryContactData d) (E : ExteriorFallbackMargins d) (N : ℕ),
        ρ ≤ d.rate → a * r j ≤ mass s root.val →
        (∫ U, (survivalEffect A root (F := F) G E (N+1) U).trace.re / (dimension d root.val : ℝ)
          ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ Real.exp (-γ * length₂ s) →
        ∀ (levels : Finset ℕ) (upper : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
          {ι : Type} [Fintype ι] [Nonempty ι] (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        let R := r s.1
        let t := stationaryResidenceThreshold R
        (∀ i, ‖rows i‖ = 1) →
        (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
          Real.exp ((dimension d root.val : ℝ) * (R ^ (-6 : ℝ) * t) / 32) →
        mixerTupleHaar (fun m : levels => dimension d m.val)
          {z | R ^ (-2 : ℝ) * t / 2 < survivalMenuError A root (F := F) G E N levels upper rows z} ≤
          ENNReal.ofReal (R ^ (-q)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop 2, eventually_stationaryResidenceTrace_scale hγ 0 (q + 4),
    eventually_stationaryResidence_dimension_budget_power hρ ha zero_lt_one
      (fraction := 1/2) (by norm_num) (by norm_num) (p := 2) (by norm_num) (q + 1),
    eventually_stationaryResidence_dimension_budget_power hρ ha zero_lt_one
      (fraction := 1/4) (by norm_num) (by norm_num) (p := 2) (by norm_num) (q + 1)] with
    j hr htrace hdim hquarter s hs hM d initial A root G E N hd hm hmean levels upper ι _ _ rows R t hunit hcap
  have hR : 2 ≤ R := by simpa only [R, hs] using hr
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ := zero_lt_one.trans_le hR₁
  have hi : R⁻¹ ≤ 1/2 := (inv_le_comm₀ hR₀ (by norm_num)).mpr (by simpa using hR)
  have hm' : a * r j ^ (1 : ℝ) ≤ mass s root.val := by rwa [Real.rpow_one]
  obtain ⟨_, ht, _⟩ := hdim s hs d root.val hd hm'
  obtain ⟨_, _, hsize⟩ := hquarter s hs d root.val hd hm'
  let b := R ^ (-(q + 1))
  let D := (dimension d root.val : ℝ)
  let τ := R ^ (-2 : ℝ) * (1/2 * t)
  have hb := Real.rpow_nonneg hR₀.le (-(q + 1))
  have hscale := (htrace s hs hM 0 (by simp)).2
  have ht₀ : 0 ≤ t := sq_nonneg _
  have htrace' : Real.exp (-γ * length₂ s) ≤ τ / 8 * b := calc
    _ ≤ t / 8 * R ^ (-(q + 4)) := by
      simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hscale
    _ = t / 8 * (b * R ^ (-2 : ℝ) * R⁻¹) := by
      rw [show -(q+4) = (-(q+1) + -2) + -1 by ring, Real.rpow_add hR₀,
        Real.rpow_add hR₀, Real.rpow_neg_one]
    _ ≤ t / 8 * (b * R ^ (-2 : ℝ) * (1/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
        (mul_nonneg hb (Real.rpow_nonneg hR₀.le _))) (by positivity)
    _ = _ := by unfold τ; ring
  have hrows : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-D * τ / 8)) ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hbudget : D * (R ^ (-6 : ℝ) * t) / 32 ≤ D * τ / 16 := by
      have hD : 0 ≤ D := Nat.cast_nonneg _
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR₁
          (show (-6 : ℝ) ≤ -2 by norm_num)) ht₀) hD
      unfold τ
      linarith only [h]
    calc
      _ ≤ (D * Real.exp (D * τ / 16)) * Real.exp (-D * τ / 8) :=
        mul_le_mul_of_nonneg_right (hcap.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hbudget) (Nat.cast_nonneg _))) (Real.exp_nonneg _)
      _ = D * Real.exp (-D * (R ^ (-2 : ℝ) * (1/4 * t)) / 8) := by
        rw [mul_assoc, ← Real.exp_add]
        unfold τ
        congr 2
        ring
      _ ≤ _ := hsize
  rw [show R ^ (-2 : ℝ) * t / 2 = τ by unfold τ; ring]
  refine (survivalMenuError_bad_of_trace_mean A root G E N levels upper rows hunit ht
    (hmean.trans htrace') hrows).trans ?_
  rw [← ENNReal.ofReal_add hb hb]
  apply ENNReal.ofReal_le_ofReal
  change b + b ≤ R ^ (-q)
  unfold b
  rw [neg_add, Real.rpow_add hR₀, Real.rpow_neg_one]
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hR₀.le (-q))])

set_option maxHeartbeats 1400000 in
/-- Prepare the common physical design and the two first-hit tests
with a sparse allowance tending to zero on the actual refinement. -/
theorem exists_timed_entrance (k : ℕ) {A δ gap : ℝ} (q : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) (hgap : 0 < gap) :
    ∃ D : StageDesign, D.A = A ∧
      ∀ᶠ j : ℕ in atTop, ∀ (l : Live B), l.val.1 = j →
        ∀ L : LivePartnerLayout B.clock.s l.val,
          let d := D.mesh L k
          ∃ R : ReadyContact B d L rfl, ∀ M : OrderedStageMenu.{u} B d gap,
            ∃ T : EarlyEntrance R M.entrance M.enter M.levels q,
              ((T.cutoff + 1 : ℕ) : ℝ) * period d ≤ (1 + d.ε) * l.val.2.1 ^ 3 *
                (travelTime (mainMassRate d F) (mass l.val (entry d B) / l.val.2.1) d.x₀ +
                  sparseTime k + δ) := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  let H := (k : ℝ) + 2
  let K := ((degreeLines k).card : ℝ)
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hthird : 0 < a / 2 / 3 := by positivity
  obtain ⟨Cf, hf⟩ := staged_survival F k hδ
  obtain ⟨Cl, hl⟩ := eventually_roundedLogicalResidenceTest_exp (S := B) ρ a (a/2) H K 1
    hρ ha (half_pos ha) (by unfold H; positivity) (Nat.cast_nonneg _) zero_lt_one
    (p := 6) (by norm_num) q
  obtain ⟨C, hC₁, hC, hmin, hframe, hready⟩ :=
    eventually_readyStageContact (B := B) k (max Cf Cl) A hA
  let D : StageDesign := ⟨C, A, hC₁, hC, hframe, hA⟩
  obtain ⟨Mmin, γ, hγ, hhit⟩ := hf D ((le_max_left _ _).trans hmin)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨D, rfl, ?_⟩
  filter_upwards [hr.eventually_ge_atTop (3 * Mmin), hready, hl C (zero_lt_one.trans hC₁),
    eventually_exists_occupiedEntranceRows hgap hρ hthird,
    survival_on_net (F := F) hρ hthird hγ q] with j hj hready hfirst hnet hs l hkey L d
  obtain ⟨_, R, _⟩ := hready l hkey L
  refine ⟨R, ?_⟩
  intro M
  have hM : r l.val.1 / 3 ≤ l.val.2.1 := by
    have hr₀ : 0 ≤ r l.val.1 := by unfold r; positivity
    linarith only [l.property.2.1.1, hr₀]
  have hm : a / 2 / 3 * r j ≤ mass l.val (entry d B) := by
    rw [← hkey]
    exact (show a / 2 / 3 * r l.val.1 = (a / 2) * (r l.val.1 / 3) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hM (half_pos ha).le).trans R.entryBand.1)
  have hw : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  let root := entryUpperRoot R.base (show main d (entry d B) from R.entryBand)
  obtain ⟨N, hN, htail, hdate⟩ := hhit L (by rw [← hkey] at hj; linarith only [hM, hj])
    R.allocation root R.base R.exterior R.entryBand
  have hgap' : M.entropy + gap * r j ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2 := by
    rw [← hkey]
    exact M.rankGap
  obtain ⟨Q, hQ, _, hhalf, hunit, hcap⟩ := hnet l.val hkey d (entry d B) M.entropy M.space
    le_rfl hm M.rank hgap' (M.entrance.frames.enter.comp M.enter)
  let _ : Nonempty Q := hQ.to_subtype
  let rows := entranceTestRows (fun i : Q => M.entrance.frames.enter (M.enter i))
  rw [← hkey] at hcap
  have hlogical := hfirst l hkey d le_rfl le_rfl le_rfl le_rfl le_rfl hw
    ((le_max_right _ _).trans hmin) le_rfl B.H R.allocation R.base R.exterior root rfl
    M.levels M.upper _ rows hunit hcap
  have hsurvive := hs l.val hkey hM d R.allocation root R.base R.exterior N le_rfl hm htail
    M.levels M.upper rows hunit hcap
  exact ⟨⟨M.upper, N, hN, Q, hQ, hhalf, hlogical.2.2, hsurvive⟩, hdate⟩

end QG.Scalar.Evaporation.TerminalTimedEntrance
