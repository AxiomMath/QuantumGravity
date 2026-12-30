import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledStoredInterior

/-! Stored interior readiness for the same cofinal stages as the opening selection. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalScheduledStoredInterior

open QG.Canonical.BH.IdleLaw (Feed Live)
open PhysicalInstalledStoredInterior (Stage exists_hard_with_live_interior)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}

private theorem relax_graph {d l L : ℕ} {axis : Fin d → x.H.E} {R shift ε δ : ℝ}
    (h : BodyPlacement.InteriorGraph x axis R shift ε L)
    (hl : l ≤ L) (hε : 0 ≤ ε) (hδ : ε ≤ δ) :
    BodyPlacement.InteriorGraph x axis R shift δ l := by
  intro X hX a ha
  obtain ⟨z, hz, ht⟩ := h X hX a ha
  refine ⟨z, hz, le_trans ?_ (ht.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε hδ 2)))⟩
  refine ENNReal.tsum_le_tsum fun n => lintegral_mono fun y => Finset.sum_le_sum fun σ _ => ?_
  apply ENNReal.ofReal_le_ofReal
  have hn : (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (Nat.mul_le_mul_left 2 hl)) (sq_nonneg _)

/-- At stage `k`, test the smallest mass and the largest number order and
error exponent needed through that stage. -/
def Ready (B : QG.Canonical.BH.System w f J F) (p : Body.Calibration b)
    (τ C rate nCount ext : ℝ) (bd : ℕ → ℝ) (hard : ℝ → x.H.E) (k j : ℕ) : Prop :=
  ∀ s : Live B, s.val.1 = j → ∀ m : ℕ,
    (1 / ((k : ℝ) + 1))*r j ≤ mass s.val m →
    threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
    ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s.val) (U : Stage p P τ C rate nCount ext bd hard),
      U.assembly.install.interior m (dagger b.b*mass s.val m)
        (r j^(1/4:ℝ)) (r j^(-((k:ℝ)+1))) k

/-- Choose a hard family for every fixed stage before using its readiness
in the simultaneous opening selection. -/
theorem exists_hard_with_ready (p : Body.Calibration b)
    {τ : ℝ} {C rate nCount ext : ℕ → ℝ} {bd : ℕ → ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : ∀ k, 0 < C k) (hCount : ∀ k, 0 ≤ nCount k)
    (hExt : ∀ k, 0 < ext k) (hInside : ∀ k, ext k < dagger b.b) :
    ∃ hard : ℕ → ℝ → x.H.E,
      (∀ k m, 0 < m → BodyPlacement.Hard x b m τ (C k) (hard k m)) ∧
      ∀ k, ∀ᶠ j in atTop, Ready B p τ (C k) (rate k) (nCount k) (ext k) (bd k) (hard k) k j := by
  choose hard hHard hInterior using fun k => exists_hard_with_live_interior (B := B) p
    (rate := rate k) (bd := bd k) hτ hτ' (hC k) (hCount k) (hExt k) (hInside k)
  exact ⟨hard, hHard, fun k => hInterior k _ (by positivity) _ (by positivity) k⟩

/-- On the cofinal selected stages, the matching realized feed gets the
original `Link.storedInterior` field. Early default openings need no match. -/
theorem storedInterior_of_ready
    {τ : ℝ} {C rate nCount ext : ℕ → ℝ} {bd : ℕ → ℕ → ℝ}
    {hard : ℕ → ℝ → x.H.E} {stage : ℕ → ℕ}
    {P : ∀ s : Live B, QG.Canonical.BH.IdleLaw.Opening B s.val}
    (G : ∀ s : Live B, Feed p (P s))
    (hStage : Tendsto stage atTop atTop)
    (hReady : ∀ᶠ j in atTop, Ready B p τ (C (stage j)) (rate (stage j))
      (nCount (stage j)) (ext (stage j)) (bd (stage j)) (hard (stage j)) (stage j) j)
    (hInstalled : ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
      ∃ U : Stage p (P s) τ (C (stage j)) (rate (stage j))
          (nCount (stage j)) (ext (stage j)) (bd (stage j)) (hard (stage j)),
        ∀ m, threshold s.val < mass s.val m →
          (G s).partner.axis m = U.assembly.install.axis m) :
    ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m, σ*r j ≤ mass s.val m →
        threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
        (G s).partner.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l := by
  intro σ hσ q _ l
  obtain ⟨kσ, hkσ⟩ := exists_nat_ge (σ⁻¹)
  obtain ⟨kq, hkq⟩ := exists_nat_ge q
  filter_upwards [hReady, hInstalled, hStage.eventually_ge_atTop (max (max kσ kq) l)] with j hj hIns hk
  intro s hs m hm ht hTop
  have hsσ : (1 / ((stage j : ℝ) + 1)) ≤ σ := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply (inv_le_iff_one_le_mul₀' hσ).mp
    exact hkσ.trans ((Nat.cast_le.mpr ((le_max_left kσ kq).trans ((le_max_left _ _).trans hk))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hsq : q ≤ (stage j : ℝ) + 1 :=
    hkq.trans ((Nat.cast_le.mpr ((le_max_right kσ kq).trans ((le_max_left _ _).trans hk))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hsl : l ≤ stage j := (le_max_right _ _).trans hk
  have hr : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hr' : 0 ≤ r j := zero_le_one.trans hr
  obtain ⟨U, hU⟩ := hIns s hs
  have h := hj s hs m ((mul_le_mul_of_nonneg_right hsσ hr').trans hm) ht hTop (P s) U
  unfold PartnerBody.Data.interior at h ⊢
  rw [hU m ht]
  exact relax_graph h hsl (Real.rpow_nonneg hr' _)
    (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hsq))

end QG.Scalar.Microscopic.PhysicalScheduledStoredInterior
