import QG.Scalar.BlackHoles.Records.Histories.ThermalNumericalPageProfile
import QG.Scalar.BlackHoles.Records.Histories.TerminalProbability

/-! A compact live anchor supplies the classical cap and the Born event
used for all later physical entropy bounds. -/

noncomputable section
open Filter
open scoped Classical ComplexOrder

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh}

/-- The finite live-window estimate supplies a level cap at an anchor.
The full-history Born event for this cap holds on one draw for the
entire supplied finite family of normalized admitted matrices. -/
theorem eventually_centralPostLive_anchorBorn {x₀ x₁ M B η : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M) (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {k : ℕ}, k ≤ t.slots * t.rounds → thermalPrefixDate t k ≤ t.endDate →
        x₁ ≤ t.flow (thermalPrefixDate t k) →
        ∃ cap : ℕ,
          massLevel d R cap / R ≤ t.flow (thermalPrefixDate t k) + η + d.δ / R ^ 2 ∧
          pathEventWeight t (fun π => cap < prior t π k) ≤ η ∧
          ∀ {I : Type} [Fintype I] (ρ : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ),
            (∀ a, (ρ a).PosSemidef) → (∀ a, (ρ a).trace = 1) → ∀ {q : ℝ}, 0 < q →
              1 - (Fintype.card I : ℝ) * (η / q) ≤
                probabilityOf (fun z => ∀ a,
                  terminalBornEvent t z (ρ a) (fun π => cap < prior t π k) ≤ q) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    thermalNumericalRetainedWindow_eventually (F := F) hx₀ hx₁ hM hB hη] with R hR hwin
  intro s₀ t hstart hround k hk hdate hx
  let c := t.flow (thermalPrefixDate t k) + η
  let q₀ := c * R ^ 2 / d.δ
  let cap := ⌈q₀⌉₊
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have hδ := d.positive.2.1
  have hR₂ := sq_pos_of_pos hR
  have hm (s : ℕ) : massLevel d R s / R = (s : ℝ) * d.δ / R ^ 2 := by
    unfold massLevel gap
    rw [← mul_div_assoc, div_div, ← pow_two]
  have hcap₀ : c ≤ massLevel d R cap / R := by
    rw [hm]
    exact (le_div_iff₀ hR₂).mpr ((div_le_iff₀ hδ).mp (Nat.le_ceil q₀))
  have hcap₁ : massLevel d R cap / R ≤ c + d.δ / R ^ 2 := by
    rw [hm]
    apply (div_le_iff₀ hR₂).mpr
    calc
      _ ≤ (q₀ + 1) * d.δ := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (show 0 ≤ q₀ by dsimp only [q₀]; positivity)).le hδ.le
      _ = _ := by
        dsimp only [q₀]
        field_simp
  obtain ⟨radius, width, hr, _hw, hret⟩ := hwin t hstart hround hk hdate hx
  let τ : Path t := fun _ => 0
  let W := thermalWindowTest t k (thermalMassFloor d x₀ R) radius
    (thermalEntropyReference t k - width) (thermalEntropyReference t k + width)
  let E := fun π : Path t => cap < prior t π k
  have hweight : 1 - η ≤ pathEventWeight t W := by
    have hs := hret τ
    rw [thermalRetainedHistoryPaths_weight_eq t hR hk] at hs
    exact hs
  have hdisjoint (π : Path t) (hW : W π) : ¬ E π := by
    have h := massLevel_sub_thermalReference t hR k (prior t π k)
    have hle := ((le_abs_self _).trans hW.2.1).trans hr.2
    have hgap : (d.δ * (prior t π k : ℝ) - thermalPrefixReference t k) / R ^ 2 ≤ η :=
      (div_le_iff₀ hR₂).mpr hle
    have hupper : massLevel d R (prior t π k) / R ≤ c := by
      change massLevel d R (prior t π k) / R ≤ t.flow (thermalPrefixDate t k) + η
      linarith only [h, hgap]
    intro hE
    have hlt : massLevel d R cap / R < massLevel d R (prior t π k) / R := by
      rw [hm, hm]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hE) hδ) hR₂
    exact (not_lt_of_ge (hupper.trans hcap₀)) hlt
  have hbad : pathEventWeight t E ≤ η := by
    have hsum : pathEventWeight t W + pathEventWeight t E ≤ 1 := by
      unfold pathEventWeight
      rw [← Finset.sum_add_distrib, ← path_probability_sum t hR]
      refine Finset.sum_le_sum fun π _ => ?_
      by_cases hw : W π
      · simp [hw, hdisjoint π hw]
      · by_cases he : E π
        · simp [hw, he]
        · simpa only [hw, he, ite_false, zero_add] using path_probability_nonneg t hR π
    linarith only [hsum, hweight]
  refine ⟨cap, hcap₁, hbad, ?_⟩
  intro I _ ρ hρ htr q hq
  refine le_trans ?_ (terminalBornEvent_simultaneous t hR ρ hρ htr E hq)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbad hq.le)
    (Nat.cast_nonneg _)) _

end QG.Scalar.Records
