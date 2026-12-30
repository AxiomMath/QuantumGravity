import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorSpeedTailProfiles

/-! The taper is identically zero on the canonical free exterior. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Barriers

variable {d : Taper} (S : Static d)

private theorem exterior_radius_gradient {m : ℝ → ℝ} {p : Plane}
    (hx : 5 ≤ pos m p) :
    F₂ (background S m) Prod.snd p = fieldF S m p := by
  let N := fieldN S m p
  let F := fieldF S m p
  have hN : N ≠ 0 := (Real.exp_pos _).ne'
  have hmetric : background S m p = !![-N^2*F,-N;-N,0] := by
    simp [background, baseMetric, static_shift_right S hx, N, F]
  have hinv : ((background S m p)⁻¹ : QG.ScalarModel.Null.Block2) 1 1 = F := by
    rw [hmetric, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv]
    simp
    field_simp
  simpa [F₂, raised, BH.part, planeUnit, fderiv_snd, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] using hinv

/-- The (I)-profile bound leaves a uniform strict margin above the
last taper argument (1-2/(3D/4)). -/
theorem exteriorPotential_taper_margin :
    ∃ M₀ > (0:ℝ), ∀ (m : ℝ → ℝ) (p : Plane), M₀ ≤ m p.1 → d.D ≤ pos m p →
      1 - 2/(3*d.D/4) + 1/(6*d.D) ≤ F₂ (background S m) Prod.snd p ∧
      F₂ (background S m) Prod.snd p < 1 := by
  obtain ⟨C,hC,hprofiles⟩ := static_profiles_exterior_decay S
  let M₀ := 1 + 4*C
  refine ⟨M₀, by dsimp [M₀]; positivity, fun m p hm hx => ?_⟩
  let a := m p.1
  let x := pos m p
  have hD : 0 < d.D := by linarith only [d.limits.1]
  have hx₀ : 0 < x := hD.trans_le hx
  have hx₁ : 1 ≤ x := (by linarith only [d.limits.1] : 1 ≤ d.D).trans hx
  have ha₁ : 1 ≤ a := (by dsimp [M₀]; linarith only [hC] : 1 ≤ M₀).trans hm
  have ha₂ : M₀ ≤ a^2 := hm.trans (by nlinarith only [ha₁, sq_nonneg (a-1)])
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  have hI : |Iprofile S x| ≤ C := (hprofiles x hx).1.trans (div_le_self hC hx₁)
  have hi : -(1/2:ℝ) ≤ 2*Iprofile S x/a^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha₀)).2
    dsimp only [M₀] at ha₂
    linarith only [(abs_le.mp hI).1,ha₂]
  have hcollapse : 1 - 2/(3*d.D/4) + 1/(6*d.D) = 1 - (5/2)/d.D := by
    field_simp
    ring
  rw [hcollapse, exterior_radius_gradient S
    ((by linarith only [d.limits.1] : 5 ≤ d.D).trans hx)]
  change _ ≤ 1 - 2/x + 2*Iprofile S x/(a^2*x) ∧ 1 - 2/x + 2*Iprofile S x/(a^2*x) < 1
  rw [← div_div]
  constructor
  · calc
      1 - (5/2)/d.D ≤ 1 - (5/2)/x := by
        have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5/2) hD hx
        linarith
      _ = 1 - 2/x + (-(1/2:ℝ))/x := by ring
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hi hx₀.le) _
  · have hi' : 2*Iprofile S x/a^2 ≤ (1/2:ℝ) :=
      (div_le_iff₀ (sq_pos_of_pos ha₀)).2 (by
        dsimp only [M₀] at ha₂
        linarith only [(abs_le.mp hI).2,ha₂])
    have hh := (div_le_div_of_nonneg_right hi' hx₀.le).trans_lt
      (div_lt_div_of_pos_right (by norm_num : (1/2:ℝ) < 2) hx₀)
    linarith

/-- On the taper plateau even the scalar part of the canonical potential
is multiplied by zero. -/
theorem exteriorPotential_eq_zero (i : Multiplet) {m : ℝ → ℝ} {p : Plane}
    (hF : 1 - 2/(3*d.D/4) ≤ F₂ (background S m) Prod.snd p)
    (hF₁ : F₂ (background S m) Prod.snd p < 1) :
    potential d.ζ i.1 i.2 (background S m) Prod.snd p = 0 := by
  let F := F₂ (background S m) Prod.snd p
  let R := max (3*d.D/4) (2/(1-F))
  have hD : 0 < 3*d.D/4 := by linarith only [d.limits.1]
  have hR : 0 < R := hD.trans_le (le_max_left _ _)
  have h₀ : d.ζ (1 - 2/(3*d.D/4)) = 0 :=
    d.fade.2.2.2 (3*d.D/4) le_rfl
  have h₁ : d.ζ (1 - 2/R) = 0 := d.fade.2.2.2 R (le_max_left _ _)
  have hFar : F ≤ 1 - 2/R := by
    have hpos : 0 < 1-F := sub_pos.mpr hF₁
    have h : 2 ≤ R*(1-F) := (div_le_iff₀ hpos).1 (le_max_right (3*d.D/4) (2/(1-F)))
    have h' : 2/R ≤ 1-F := (div_le_iff₀ hR).2 (by rw [mul_comm]; exact h)
    linarith
  have hζ : d.ζ F = 0 := le_antisymm
    (by simpa only [h₀] using d.fade.2.1 hF)
    (by simpa only [h₁] using d.fade.2.1 hFar)
  simp [potential, show d.ζ (F₂ (background S m) Prod.snd p) = 0 from hζ]

/-- A design-dependent mass floor suffices for the exact vanishing of
every tapered mode potential throughout the physical exterior. -/
theorem exteriorPotential_vanishes :
    ∃ M₀ > (0:ℝ), ∀ (m : ℝ → ℝ) (p : Plane), M₀ ≤ m p.1 → d.D ≤ pos m p →
      ∀ i : Multiplet, potential d.ζ i.1 i.2 (background S m) Prod.snd p = 0 := by
  obtain ⟨M₀,hM₀,hmargin⟩ := exteriorPotential_taper_margin S
  refine ⟨M₀,hM₀,fun m p hm hx i => ?_⟩
  obtain ⟨hl,hu⟩ := hmargin m p hm hx
  have hD : 0 < d.D := by linarith only [d.limits.1]
  exact exteriorPotential_eq_zero S i
    ((le_add_of_nonneg_right (by positivity)).trans hl) hu

/-- The strict taper margin persists in an ambient neighborhood, even
at the moving cut where the exterior inequality is an equality. -/
theorem exteriorPotential_vanishes_near :
    ∃ M₀ > (0:ℝ), ∀ (m : ℝ → ℝ) (p : Plane), M₀ ≤ m p.1 → d.D ≤ pos m p →
      ContinuousAt m p.1 →
      ∀ᶠ q in 𝓝 p, ∀ i : Multiplet, potential d.ζ i.1 i.2 (background S m) Prod.snd q = 0 := by
  obtain ⟨M₀,hM₀,hmargin⟩ := exteriorPotential_taper_margin S
  refine ⟨M₀,hM₀,fun m p hm hx hmc => ?_⟩
  have hD : 0 < d.D := by linarith only [d.limits.1]
  have h₅ : 5 < pos m p := (by linarith only [d.limits.1] : 5 < d.D).trans_le hx
  have hc : d.collar < pos m p :=
    (by linarith only [d.limits.2.2] : d.collar < 5).trans h₅
  have ha : 0 < m p.1 := hM₀.trans_le hm
  have hpos : 0 < pos m p := hD.trans_le hx
  have hma : ContinuousAt (m ∘ Prod.fst) p := hmc.comp continuous_fst.continuousAt
  have hpc : ContinuousAt (pos m) p := continuous_snd.continuousAt.div hma ha.ne'
  have hI := ((static_Iprofile_regular S).1.continuousOn.continuousAt (Ioi_mem_nhds hc)).comp hpc
  have hFc : ContinuousAt (fieldF S m) p :=
    (continuousAt_const.sub (continuousAt_const.div hpc hpos.ne')).add
      ((continuousAt_const.mul hI).div ((hma.pow 2).mul hpc) (by dsimp; positivity))
  obtain ⟨hl,hu⟩ := hmargin m p hm hx
  rw [exterior_radius_gradient S h₅.le] at hl hu
  have hg : 1 - 2/(3*d.D/4) < fieldF S m p :=
    (lt_add_of_pos_right _ (by positivity)).trans_le hl
  filter_upwards [hpc.preimage_mem_nhds (Ioi_mem_nhds h₅),
    hFc.preimage_mem_nhds (Ioo_mem_nhds hg hu)] with q hq₅ hq i
  have hxq : 5 < pos m q := hq₅
  have hq' : fieldF S m q ∈ Ioo (1 - 2/(3*d.D/4)) 1 := hq
  apply exteriorPotential_eq_zero S i
  · rw [exterior_radius_gradient S hxq.le]
    exact hq'.1.le
  · rw [exterior_radius_gradient S hxq.le]
    exact hq'.2

end QG.Scalar.Barriers
