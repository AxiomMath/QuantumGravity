import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierStrictEnergyBudget

open Filter Set QG.ScalarModel
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A high norm can be bootstrapped on a trajectory already reached by the
low-order construction. This uses the original trajectory throughout and
works on both signed halves of its open interval. -/
theorem carrierReached_caps_of_strict_improvement {E H : ℝ → ℝ}
    {T a b a' b' : ℝ} (ha : a' < a) (hb : b' < b)
    (hE : ContinuousOn E (Ioo (-T) T)) (hH : ContinuousOn H (Ioo (-T) T))
    (hZero : E 0 < a ∧ H 0 < b)
    (hImprove : ∀ r : ℝ, 0 < r → r < T →
      (∀ x ∈ Ioo (-r) r, E x < a ∧ H x < b) →
      ∀ x ∈ Ioo (-r) r, E x ≤ a' ∧ H x ≤ b') :
    ∀ t ∈ Ioo (-T) T, E t < a ∧ H t < b := by
  intro t ht
  by_contra! hBad
  let D := Icc (-|t|) |t|
  have hD : D ⊆ Ioo (-T) T := fun x hx =>
    abs_lt.mp ((abs_le.mpr hx).trans_lt (abs_lt.mpr ht))
  let F := (D ∩ E ⁻¹' Ici a) ∪ (D ∩ H ⁻¹' Ici b)
  have hF : IsClosed F :=
    ((hE.mono hD).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      ((hH.mono hD).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hFD : F ⊆ D := union_subset inter_subset_left inter_subset_left
  have htD : t ∈ D := abs_le.mp le_rfl
  have htF : t ∈ F := by
    by_cases h : E t < a
    · exact Or.inr ⟨htD,hBad h⟩
    · exact Or.inl ⟨htD,le_of_not_gt h⟩
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc.of_isClosed_subset hF hFD).exists_isMinOn
    ⟨t,htF⟩ continuous_abs.continuousOn
  have hsD := hFD hs
  have hsT : |s| < T := abs_lt.mpr (hD hsD)
  have hs0 : 0 < |s| := abs_pos.mpr fun he => by
    subst s
    exact hs.elim (fun h => (not_le_of_gt hZero.1) h.2) (fun h => (not_le_of_gt hZero.2) h.2)
  have hsGood (x : ℝ) (hx : x ∈ Ioo (-|s|) |s|) : E x < a ∧ H x < b := by
    have hxAbs : |x| < |s| := abs_lt.mpr hx
    have hxD : x ∈ D := abs_le.mp (hxAbs.le.trans (abs_le.mpr hsD))
    exact ⟨lt_of_not_ge fun h => (not_le_of_gt hxAbs) (hmin (Or.inl ⟨hxD,h⟩)),
      lt_of_not_ge fun h => (not_le_of_gt hxAbs) (hmin (Or.inr ⟨hxD,h⟩))⟩
  let K := (D ∩ E ⁻¹' Iic a') ∩ (D ∩ H ⁻¹' Iic b')
  have hK : IsClosed K :=
    ((hE.mono hD).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
      ((hH.mono hD).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hSub : Ioo (-|s|) |s| ⊆ K := by
    intro x hx
    have hxD : x ∈ D := abs_le.mp ((abs_lt.mpr hx).le.trans (abs_le.mpr hsD))
    obtain ⟨he,hh⟩ := hImprove |s| hs0 hsT hsGood x hx
    exact ⟨⟨hxD,he⟩,⟨hxD,hh⟩⟩
  have hsCl : s ∈ closure (Ioo (-|s|) |s|) := by
    rw [closure_Ioo (ne_of_lt (by linarith))]
    exact abs_le.mp le_rfl
  have hsK := closure_minimal hSub hK hsCl
  exact hs.elim (fun h => (not_le_of_gt (hsK.1.2.trans_lt ha)) h.2)
    (fun h => (not_le_of_gt (hsK.2.2.trans_lt hb)) h.2)

/-- A fixed bootstrap cap on an already reached orbit yields every
positive scale loss once the coupled integral estimates hold below it. -/
theorem eventually_carrierReached_high_caps_of_signed_bootstrap
    {C CE CH T β : ℝ} (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH)
    (hT : 0 ≤ T) (hβ : 0 < β) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (E H : ℝ → ℝ), ContinuousOn E (Ioo (-T) T) → ContinuousOn H (Ioo (-T) T) →
      (∀ t ∈ Ioo (-T) T, 0 ≤ E t ∧ 0 ≤ H t) →
      (E 0 < cap*μ ∧ H 0 < cap*μ^2) →
      (∀ r : ℝ, 0 < r → r ≤ T →
        (∀ t ∈ Ioo (-r) r, E t < cap*μ ∧ H t < cap*μ^2) →
        ∀ t ∈ Ioo (-r) r,
          E t ≤ CE*μ + C*∫ x in Ι 0 t, (E x + Q*μ*H x) ∧
          H t ≤ CH*μ^2 + C*μ*∫ x in Ι 0 t, (E x + H x)) →
      ∀ t ∈ Ioo (-T) T, E t < S^β*μ ∧ H t < S^β*μ^2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_carrierSignedEnergy_strict_bootstrap hC hCE hCH hT
      (show (0 : ℝ) < 1/200 by norm_num),
    eventually_carrierSignedEnergy_strict_bootstrap hC hCE hCH hT hβ] with S hS hHalf hSharp
  intro Q hQ hQmax μ cap E H hE hH hNonneg hInit hSigned
  have hS₀ := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _)
    (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hCap : S^(1/200 : ℝ) < cap := Real.rpow_lt_rpow_of_exponent_lt hS (by norm_num)
  have hImprove (r : ℝ) (hr : 0 < r) (hrT : r < T)
      (hInside : ∀ t ∈ Ioo (-r) r, E t < cap*μ ∧ H t < cap*μ^2) :
      ∀ t ∈ Ioo (-r) r, E t ≤ S^(1/200 : ℝ)*μ ∧ H t ≤ S^(1/200 : ℝ)*μ^2 := by
    have hSub : Ioo (-r) r ⊆ Ioo (-T) T := fun _ ht =>
      abs_lt.mp ((abs_lt.mpr ht).trans hrT)
    have hI := hSigned r hr hrT.le hInside
    intro t ht
    obtain ⟨he,hh⟩ := hHalf Q hQ hQmax hrT.le E H (hE.mono hSub) (hH.mono hSub)
      (fun x hx => hNonneg x (hSub hx)) (fun x hx => (hI x hx).1) (fun x hx => (hI x hx).2) t ht
    exact ⟨he.le,hh.le⟩
  have hHold := carrierReached_caps_of_strict_improvement (mul_lt_mul_of_pos_right hCap hμ)
    (mul_lt_mul_of_pos_right hCap (sq_pos_of_pos hμ)) hE hH hInit hImprove
  intro t ht
  have hI := hSigned T ((abs_nonneg t).trans_lt (abs_lt.mpr ht)) le_rfl hHold
  exact hSharp Q hQ hQmax le_rfl E H hE hH hNonneg
    (fun x hx => (hI x hx).1) (fun x hx => (hI x hx).2) t ht

end QG.Scalar.Geometry.AuxiliaryPrice
