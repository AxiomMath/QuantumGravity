import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalMeanMenu
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningEntry
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceTraceBudget

/-! The original rounded entry and its earlier stationary Haar cutoff. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic

open StationaryFirstZeroTrace StationaryFirstZeroSelection MainMassReference MainMassFlight

/-- The actual live-key rounded entrance has a common cutoff with
rapid Haar survival at the original residence threshold. The physical
age uses the exact mesh period. The root and cutoff are chosen before
the rows, and the row estimate permits the full stated entrance net. -/
theorem eventually_roundedReferenceFlightMenu_uniform
    {c : Constants} {x : Realized c}
    {F : Barrier}
    (modes : Finset ModeIndex) (ρ a x₀ H K width δ : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hx₂ : x₀ ≤ 1/2)
    (hH : 0 < H) (hK : 0 ≤ K) (hwidth : 0 < width) (hδ : 0 < δ)
    {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ}
        (S : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H →
          (d.list.card : ℝ) ≤ K → d.list ⊆ modes → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax →
          ∀ (A : Allocation d) (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
          let initial := QG.Canonical.BH.IdleLaw.entry d S
          ∃ (root : UpperLevel (d := d) initial) (N : ℕ),
            root.val = initial ∧ N + 1 ≤ root.val ∧
            ((N+1 : ℕ) : ℝ) * period d ≤
              (1 + d.ε) * l.val.2.1^3 *
                (travelTime (mainMassRate d F) (mass l.val initial / l.val.2.1) d.x₀ +
                  d.x₀^2 / debit + δ) ∧
            let t := r l.val.1 ^ (-p) * ((1/2 : ℝ) * stationaryResidenceThreshold (r l.val.1))
            t ∈ Ioc 0 1 ∧
            ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
              (ι : Type) [Fintype ι] [Nonempty ι]
              (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
              (∀ i, ‖rows i‖ = 1) →
              (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
                Real.exp ((dimension d root.val : ℝ) * t / 16) →
              let err := survivalMenuError A root (F := F) G E N levels hlevels rows
              Continuous err ∧ mixerTupleHaar (fun m : levels => dimension d m.val)
                {z | t < err z} ≤ ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  obtain ⟨C₀, hflight⟩ := exists_referenceFlightSurvival_uniform F modes ρ a x₀ H K width δ
    hρ ha hx₀ hx₂ hH hK hwidth hδ
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨M₀, debit, decay, hd, hdecay, hhit⟩ := hflight Cmax hCmax
  refine ⟨debit, hd, ?_⟩
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hxThird : 0 < x₀ / 3 := div_pos hx₀ (by norm_num)
  filter_upwards [hR.eventually_ge_atTop (max 2 (3 * M₀)),
    eventually_stationaryOpeningEntry_uniform (x := x) Cmax x₀ hx₀,
    eventually_stationaryResidenceTrace_scale hdecay 0 (q + p + 2),
    eventually_stationaryResidence_dimension_budget_power hρ hxThird (show (0 : ℝ) < 1 by norm_num)
      (fraction := 1/2) (by norm_num) (by norm_num) hp (q+1),
    eventually_stationaryResidence_dimension_budget_power hρ hxThird (show (0 : ℝ) < 1 by norm_num)
      (fraction := 1/4) (by norm_num) (by norm_num) hp (q+1)] with
    j hj hent htrace hdim hdimQuarter w f J S l hl d hr ha' hx hhi hcard hmodes hw hCl hCu A G E
  let s := l.val
  let initial := QG.Canonical.BH.IdleLaw.entry d S
  let R := r s.1
  let t := R ^ (-p) * ((1/2 : ℝ) * stationaryResidenceThreshold R)
  have hR₂ : 2 ≤ R := by simpa only [R, s, hl] using (le_max_left _ _).trans hj
  have hRp : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le hR₂
  have hMlo : R / 3 ≤ s.2.1 := by
    have h := l.property.2.1.1
    change 0.45 * R ≤ s.2.1 at h
    linarith only [h, hRp]
  have hM : 0 < s.2.1 := (by positivity : 0 < R / 3).trans_le hMlo
  have hM₀ : M₀ ≤ s.2.1 := by
    have h := (le_max_right _ _).trans hj
    change 3 * M₀ ≤ r j at h
    have hRj : R = r j := by simp only [R, s, hl]
    linarith only [h, hRj, hMlo]
  obtain ⟨_, hm, _, _⟩ := hent S l hl d hCu hx
  let root : UpperLevel (d := d) initial := ⟨initial, le_rfl, Or.inl hm, ordinary_upper G (Or.inl hm)⟩
  obtain ⟨N, hshort, hmean, hdate⟩ := hhit hM₀ d hr ha' hx hhi hcard hmodes hw hCl hCu A root G E hm
  have hm₀ : x₀ / 3 * r j ^ (1 : ℝ) ≤ mass s initial := by
    have hRj : R = r j := by simp only [R, s, hl]
    rw [Real.rpow_one, ← hRj]
    calc
      _ = x₀ * (R / 3) := by ring
      _ ≤ x₀ * s.2.1 := mul_le_mul_of_nonneg_left hMlo hx₀.le
      _ ≤ d.x₀ * s.2.1 := mul_le_mul_of_nonneg_right hx hM.le
      _ ≤ _ := hm.1
  obtain ⟨_, ht, _⟩ := hdim s hl d initial hr hm₀
  obtain ⟨_, _, hSize⟩ := hdimQuarter s hl d initial hr hm₀
  have hap : 0 ≤ (1 + d.ε) * s.2.1^3 := by
    have hε := d.allowed.2.2.2.2.2.1.1
    exact mul_nonneg (by linarith only [hε]) (pow_nonneg hM.le _)
  refine ⟨root, N, rfl, hshort, ?_, ht, ?_⟩
  · rw [physical_period_of_visit d hM]
    exact mul_le_mul_of_nonneg_left hdate hap
  intro levels hlevels ι instFintype instNonempty rows hunit hrows
  let b := R ^ (-(q+1))
  have hb : 0 ≤ b := Real.rpow_nonneg hRp.le _
  have hhalf : R⁻¹ ≤ 1/2 := (inv_le_comm₀ hRp (by norm_num)).mpr (by simpa using hR₂)
  have hscale := (htrace s hl hMlo 0 (by simp only [Nat.zero_add, Nat.cast_one, Real.rpow_zero, le_rfl])).2
  have hpay : Real.exp (-decay * length₂ s) ≤ (t / 8) * b := calc
    _ ≤ (stationaryResidenceThreshold R / 8) * R ^ (-(q + p + 2)) := by
      simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hscale
    _ = (stationaryResidenceThreshold R / 8) * (b * R ^ (-p) * R⁻¹) := by
      rw [show -(q+p+2) = (-(q+1) + -p) + -1 by ring, Real.rpow_add hRp, Real.rpow_add hRp,
        Real.rpow_neg_one]
    _ ≤ (stationaryResidenceThreshold R / 8) * (b * R ^ (-p) * (1/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf (mul_nonneg hb (Real.rpow_nonneg hRp.le _)))
        (div_nonneg (sq_nonneg _) (by norm_num))
    _ = _ := by dsimp only [t]; ring
  have hrowBad : (Fintype.card ι : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    let D : ℝ := dimension d root.val
    change (Fintype.card ι : ℝ) * Real.exp (-D * t / 8) ≤ _
    have hSize' : D * Real.exp (-D * t / 16) ≤ b := by
      rw [show -D * t / 16 =
          -(dimension d initial : ℝ) * (R ^ (-p) * (1/4 * stationaryResidenceThreshold R)) / 8 by
            dsimp only [D, root, t]; ring]
      exact hSize
    calc
      _ ≤ (D * Real.exp (D * t / 16)) * Real.exp (-D * t / 8) :=
        mul_le_mul_of_nonneg_right hrows (Real.exp_nonneg _)
      _ = D * Real.exp (-D * t / 16) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := hSize'
  refine ⟨survivalMenuError_continuous A root G E N levels hlevels rows, ?_⟩
  refine (survivalMenuError_bad_of_trace_mean A root G E N levels hlevels rows hunit ht
    (hmean.trans hpay) hrowBad).trans ?_
  rw [← ENNReal.ofReal_add hb hb]
  apply ENNReal.ofReal_le_ofReal
  change b + b ≤ R ^ (-q)
  dsimp only [b]
  rw [neg_add, Real.rpow_add hRp, Real.rpow_neg_one]
  calc
    _ = R ^ (-q) * (2 * R⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hRp.le _) (by linarith only [hhalf])

/-- Reference flight on the specified physical system. -/
theorem eventually_roundedReferenceFlightMenu
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F}
    (modes : Finset ModeIndex) (ρ a x₀ H K width δ : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hx₂ : x₀ ≤ 1/2)
    (hH : 0 < H) (hK : 0 ≤ K) (hwidth : 0 < width) (hδ : 0 < δ)
    {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live S, l.val.1 = j →
        ∀ d : Mesh l.val, ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H →
          (d.list.card : ℝ) ≤ K → d.list ⊆ modes → width ≤ d.high - d.low →
          C₀ ≤ d.C → d.C ≤ Cmax →
          ∀ (A : Allocation d) (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
          let initial := QG.Canonical.BH.IdleLaw.entry d S
          ∃ (root : UpperLevel (d := d) initial) (N : ℕ),
            root.val = initial ∧ N + 1 ≤ root.val ∧
            ((N+1 : ℕ) : ℝ) * period d ≤
              (1 + d.ε) * l.val.2.1^3 *
                (travelTime (mainMassRate d F) (mass l.val initial / l.val.2.1) d.x₀ +
                  d.x₀^2 / debit + δ) ∧
            let t := r l.val.1 ^ (-p) * ((1/2 : ℝ) * stationaryResidenceThreshold (r l.val.1))
            t ∈ Ioc 0 1 ∧
            ∀ (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
              (ι : Type) [Fintype ι] [Nonempty ι]
              (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
              (∀ i, ‖rows i‖ = 1) →
              (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
                Real.exp ((dimension d root.val : ℝ) * t / 16) →
              let err := survivalMenuError A root (F := F) G E N levels hlevels rows
              Continuous err ∧ mixerTupleHaar (fun m : levels => dimension d m.val)
                {z | t < err z} ≤ ENNReal.ofReal (r l.val.1 ^ (-q)) := by
  obtain ⟨C₀, h⟩ := eventually_roundedReferenceFlightMenu_uniform (x := x) (F := F)
    modes ρ a x₀ H K width δ hρ ha hx₀ hx₂ hH hK hwidth hδ hp q
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨debit, hDebit, h⟩ := h Cmax hCmax
  exact ⟨debit, hDebit, h.mono fun _ hj => hj S⟩

end QG.Scalar.Microscopic
