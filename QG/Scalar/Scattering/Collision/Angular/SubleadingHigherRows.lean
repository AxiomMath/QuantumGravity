import QG.Scalar.Scattering.Collision.Angular.SubleadingMarkedRows
import QG.Scalar.Scattering.Collision.Angular.SubleadingOrdinaryRows
import QG.Scalar.Scattering.Collision.Mixed.MixedTrialPrescription

/-! Summable squared-row prices for all number-changing scalar exits.
The two marked terms and the degree-five ordinary vertex share the
first outgoing occupation. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

private theorem squared_row_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : Measurable f)
    (hf : (∫⁻ q, ‖f q‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (a^2))
    (hg : (∫⁻ q, ‖g q‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (b^2)) :
    (∫⁻ q, ‖f q + g q‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal ((2*(b+a))^2) := by
  have h (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
    have hh : ‖x+y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith only [sq_nonneg (‖x‖-‖y‖)])
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh
  refine (lintegral_mono fun q => h (f q) (g q)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hm.enorm.pow_const 2)]
  refine (mul_le_mul' le_rfl (add_le_add hf hg)).trans ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg ha hb, sq_nonneg (a+b)])

def SubleadingHigherRows (c : Constants) (A : CollisionData) : Prop :=
  ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
    ∀ (ξ : ℝ) (hξ : 0 < ξ), let P := physicalRestCentre c ⟨ξ,hξ⟩
      ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
        Summable (fun n => (Fintype.card (Spins (2+n)) : ℝ) * B n) ∧
        (∑' n, (Fintype.card (Spins (2+n)) : ℝ) * B n) ≤ ξ * L ξ ∧
        ∀ (β : ℝ → ℝ) (n : ℕ), 0 < n → ∀ (i : Spins 2) (j : Spins (2+n)),
          ∀ᵐ p ∂occupationFibreMeasure 0 P,
            (∫⁻ q, ‖trialPrescribedBlock A c β 2 (2+n) p q i j‖ₑ ^ 2
              ∂occupationFibreMeasure n P) ≤ ENNReal.ofReal ((B n)^2)

set_option maxHeartbeats 1200000 in
theorem exists_subleadingHigherRows (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (A : CollisionData), (∀ d, A.R d ≤ R d) →
        A.ratio = ratio → A.Rs ≤ 1/2 → SubleadingHigherRows c A := by
  obtain ⟨R,hR,hcap',ho⟩ := exists_subleadingOrdinaryRows cap hcap
  refine ⟨R,hR,hcap',?_⟩
  intro c A hA hr hs
  obtain ⟨L,hL,hl,h⟩ := ho c A hA
  obtain ⟨M,hM,hm,hMark⟩ := exists_subleadingMarkedRows A c hr hs
  let d (n : ℕ) : ℝ := Fintype.card (Spins (2+n))
  have hd (n : ℕ) : 0 ≤ d n := Nat.cast_nonneg _
  refine ⟨fun ξ => 2 * (L ξ + d 1 * M ξ), fun ξ hξ =>
    mul_nonneg (by norm_num) (add_nonneg (hL _ hξ) (mul_nonneg (hd _) (hM _ hξ))),
    by simpa only [mul_zero,add_zero] using (hl.add (hm.const_mul (d 1))).const_mul 2, ?_⟩
  intro ξ hξ P
  obtain ⟨B,hB,hS,hcost,hrow⟩ := h ξ hξ
  let b := ξ * M ξ
  let W (n : ℕ) := 2 * (B n + if n = 1 then b else 0)
  have hb : 0 ≤ b := mul_nonneg hξ.le (hM _ hξ)
  have hsum : HasSum (fun n => d n * W n)
      (2 * ((∑' n, d n * B n) + d 1 * b)) := by
    refine ((hS.hasSum.add (hasSum_ite_eq 1 (d 1 * b))).mul_left 2).congr_fun fun n => ?_
    change d n * W n = 2*(d n * B n + (if n = 1 then d 1 * b else 0))
    unfold W
    by_cases hn : n = 1
    · subst n
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    simp only [ite_eq_right hn]
    ring
  refine ⟨W, fun n => ?_, hsum.summable, ?_, ?_⟩
  · dsimp only [W]
    split <;> positivity [hB n]
  · rw [hsum.tsum_eq]
    refine (mul_le_mul_of_nonneg_left (add_le_add_left hcost _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    dsimp only [b]
    ring
  intro β n hn i j
  match n with
  | 0 => exact False.elim ((Nat.lt_irrefl _) hn)
  | 1 =>
    filter_upwards [hMark ξ hξ i j,hrow 1 hn i j] with p hf hg
    have hp : Measurable (fun q : Shell 3 => (p,q)) := measurable_const.prodMk measurable_id
    have hmeas := (measurable_marked A c true i j).comp hp
    change (∫⁻ q, ‖marked A c true p q i j + ordinaryBlock A c p q i j‖ₑ ^ 2
      ∂occupationFibreMeasure 1 P) ≤ _
    rw [show W 1 = 2 * (B 1 + b) from rfl]
    exact squared_row_add (f := fun q => marked A c true p q i j)
      (g := fun q => ordinaryBlock A c p q i j) hb (hB 1) hmeas hf hg
  | k+2 =>
    filter_upwards [hrow (k+2) hn i j] with p hp
    have he (s : ℕ) (hs : 4 ≤ s) : trialPrescribedBlock A c β 2 s = ordinaryBlock A c := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [Nat.add_comm 4 r]
      rfl
    rw [he _ (by omega)]
    refine hp.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hB _) ?_ 2))
    dsimp only [W]
    rw [ite_eq_right (by omega : k+2 ≠ 1)]
    linarith [hB (k+2)]

end QG.Scalar.Scattering
