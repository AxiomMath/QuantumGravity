import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceTraceBudget

/-! The logical first-zero test on an occupied net. Only the mesh,
root mass and count bounds enter the choice of the threshold. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection

set_option autoImplicit false
set_option maxHeartbeats 850000

/-- The upper level may come from any subsequently chosen rounded
entrance, at the same Haar cost as the survival test on its half-net. -/
theorem eventually_logical_net {ρ a γ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hγ : 0 < γ) (q : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : ScalarModel.BH.IdleLaw.Setting, s.1 = j → r s.1 / 3 ≤ s.2.1 →
      ∀ (d : Mesh s) {initial : ℕ} (A : Allocation d) (root : UpperLevel (d := d) initial)
        (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
        ρ ≤ d.rate → a * r j ≤ mass s root.val → ((root.val + 1 : ℕ) : ℝ) ≤ r j ^ (3 : ℝ) →
        d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1 →
      ∀ {F : Barrier}, (∀ (g : Gates F d) (m : ℕ), main d m ∨ lowRange d m →
        transition g m 0 ≤ Real.exp (-γ * length₂ s)) →
      ∀ {c : Constants} (x : Realized c) (H : Harmonics)
        (levels : Finset ℕ) (upper : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
        {ι : Type} [Fintype ι] [Nonempty ι] (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        let R := r s.1
        let t := stationaryResidenceThreshold R
        (∀ i, ‖rows i‖ = 1) →
        (Fintype.card ι : ℝ) ≤ (dimension d root.val : ℝ) *
          Real.exp ((dimension d root.val : ℝ) * (R ^ (-6 : ℝ) * t) / 32) →
        mixerTupleHaar (fun m : levels => dimension d m.val)
          {z | R ^ (-6 : ℝ) * t / 2 < logicalMenuError x H A root (F := F) G E levels upper rows z} ≤
          ENNReal.ofReal (R ^ (-q)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop 2,
    eventually_stationaryResidenceTrace_budget_power hγ (fraction := 1/2) (by norm_num) 3 6 (q+1),
    eventually_stationaryResidence_dimension_budget_power hρ ha zero_lt_one
      (fraction := 1/2) (by norm_num) (by norm_num) (p := 6) (by norm_num) (q+1),
    eventually_stationaryResidence_dimension_budget_power hρ ha zero_lt_one
      (fraction := 1/4) (by norm_num) (by norm_num) (p := 6) (by norm_num) (q+1)] with
    j hj htrace hhalf hquarter s hs hM d initial A root G E hd hm hc hsep F zero c x H
      levels upper ι _ _ rows R t hunit hcap
  have hR : 2 ≤ R := by simpa only [R, hs] using hj
  have hpos : 0 < R := by linarith only [hR]
  have hmass : a * r j ^ (1 : ℝ) ≤ mass s root.val := by rwa [Real.rpow_one]
  obtain ⟨_, ht, _⟩ := hhalf s hs d root.val hd hmass
  obtain ⟨_, _, hsize⟩ := hquarter s hs d root.val hd hmass
  let τ := R ^ (-6 : ℝ) * (1/2 * t)
  let D := (dimension d root.val : ℝ)
  let cost := ENNReal.ofReal (R ^ (-(q+1)))
  have hbad : mixerTupleHaar (LowerDimension root)
      {z | τ / 8 < lowerTrace x H A root (F := F) G E z} ≤ cost := by
    apply htrace s hs hM root.val (by rwa [hs]) _ (lowerTrace x H A root (F := F) G E)
    · exact Eventually.of_forall (effect_trace_lower_nonneg x H A root G E (root.val + 1))
    · exact effect_trace_lower_Haar_integrable x H A root G E hsep (root.val + 1)
    · exact effect_trace_lower_Haar_mean_le x H A root G E hsep (zero _) (root.val + 1)
  have hrows : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-D * τ / 8)) ≤ cost := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ D * Real.exp (D * (R ^ (-6 : ℝ) * t) / 32) * Real.exp (-D * τ / 8) :=
        mul_le_mul_of_nonneg_right hcap (Real.exp_nonneg _)
      _ = D * Real.exp (-D * (R ^ (-6 : ℝ) * (1/4 * t)) / 8) := by
        rw [mul_assoc, ← Real.exp_add]
        unfold τ
        congr 2
        ring
      _ ≤ _ := hsize
  rw [show R ^ (-6 : ℝ) * t / 2 = τ by unfold τ; ring]
  refine (logicalMenuError_bad_le x H A root G E levels upper hsep rows hunit
    ⟨ht.1.le, ht.2⟩ hbad hrows).trans ?_
  unfold cost
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hpos.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_add, Real.rpow_add hpos, Real.rpow_neg_one]
  have hi : R⁻¹ ≤ 1/2 := (inv_le_comm₀ hpos (by norm_num)).mpr (by simpa using hR)
  linarith only [mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hpos.le (-q))]

end QG.Scalar.Integration.RegisteredEmission
