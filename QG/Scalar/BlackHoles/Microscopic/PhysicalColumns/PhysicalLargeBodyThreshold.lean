import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyOpening

/-! At sufficiently large dyads the prescribed bands separate and the
unused half of the momentum budget pays the hard, partner and marker legs. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalLargeBodyThreshold

open LargeBodyReads PhysicalLargeBodyOpening
open QG.Canonical.BodyPlacement (nearestScale markerBand)
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

variable {b : Radius} (p : Body.Calibration b) {τ C : ℝ}

private theorem momentum_room {m : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hC : 0 ≤ C) (ha : m/2 ≤ nearestScale m) (hpow : 6 ≤ m^τ) :
    MomentumRoom m τ C (C/2) := by
  have h1 : (nearestScale m)^(-1+τ:ℝ) ≤ (m/2)^(-1+τ:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ha (by linarith)
  have h2 : ((1/2:ℝ)^(-1+τ:ℝ)) ≤ 2 := by
    have he := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) (show (-1:ℝ) ≤ -1+τ by linarith)
    norm_num [Real.rpow_neg_one] at he
    exact he
  have h3 : (m/2)^(-1+τ:ℝ) ≤ 2*m^(-1+τ:ℝ) := by
    rw [show m/2 = (1/2:ℝ)*m by ring, Real.mul_rpow (by norm_num) hm.le]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hm.le _)
  have h4 : 6*m^(-1+τ:ℝ) ≤ m^(-1+2*τ:ℝ) := by
    calc
      6*m^(-1+τ:ℝ) ≤ m^τ * m^(-1+τ:ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hm.le _)
      _ = m^(-1+2*τ:ℝ) := by rw [← Real.rpow_add hm]; congr 1; ring
  have hx := mul_le_mul_of_nonneg_left (h1.trans h3) (show 0 ≤ C/2 by positivity)
  have hy := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C/2 by positivity)
  unfold MomentumRoom
  linarith only [hx, hy]

private theorem eventual_mass (p : Body.Calibration b) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hC : 22 ≤ C) :
    ∀ᶠ m : ℝ in atTop, 25 ≤ m ∧ soft m ⊆ Iic 1 ∧
      Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)) ∧
      MomentumRoom m τ C (C/2) := by
  filter_upwards [eventually_ge_atTop (25:ℝ),
    PhysicalFillingThreshold.eventually_room p (C := C/2) (by linarith),
    nearestScale_div_tendsto.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num),
    (tendsto_rpow_atTop hτ).eventually_ge_atTop (6:ℝ)] with m hm hroom ha hpow
  have hm₀ : 0 < m := by linarith
  have ha' : m/2 ≤ nearestScale m := by
    have h := (lt_div_iff₀ hm₀).mp ha
    linarith
  obtain ⟨q, R⟩ := hroom
  have hq : 1 ≤ PhysicalFillingGeometry.scale q := by rw [R.scale_eq]; linarith
  have hf : (PhysicalFillingGeometry.scale q)^(-1/4:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hq (show (-1/4:ℝ) ≤ 0 by norm_num)
  have hm' : (PhysicalFillingGeometry.scale q)^(-2/5:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hq (show (-2/5:ℝ) ≤ 0 by norm_num)
  refine ⟨hm, ?_, ?_, momentum_room hm₀ hτ hτ' (by linarith) ha' hpow⟩
  · rw [show soft m = Body.filling (PhysicalFillingGeometry.scale q) ∪
        markerBand (PhysicalFillingGeometry.scale q) by simp only [soft, R.scale_eq]]
    intro z hz
    exact hz.elim (fun hz => hz.2.trans hf) (fun hz => (R.bands.separates z hz).le.trans hm')
  · rw [← R.scale_eq]
    exact Set.disjoint_left.mpr fun z hz hz' => (not_lt_of_ge hz.1) (R.bands.separates z hz')

private theorem eventual_radius (hC : 0 < C) :
    ∀ᶠ R : ℝ in atTop, 1 < R^(2/5:ℝ)/C ∧ C*R^(2/5:ℝ) < R^(9/10:ℝ)/25 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 2/5 by norm_num)).eventually_gt_atTop C,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).eventually_gt_atTop (25*C)]
    with R hR hl hu
  have hr : 0 < R := zero_lt_one.trans_le hR
  have he : R^(9/10:ℝ) = R^(1/2:ℝ)*R^(2/5:ℝ) := by
    rw [← Real.rpow_add hr]
    congr 1
    norm_num
  refine ⟨(lt_div_iff₀ hC).mpr (by simpa only [one_mul] using hl), ?_⟩
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 25), he]
  have hm := mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos hr (2/5:ℝ))
  linarith only [hm]

/-- A single floor on the original opening threshold supplies geometric
separation for every pair of large levels and the combined momentum cap. -/
theorem geometry (p : Body.Calibration b) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hC : 22 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {s : IdleLaw.Setting}, M ≤ threshold s → Geometry (s := s) τ C (C/2) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventual_mass p hτ hτ' hC)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual_radius (C := C) (by linarith))
  let N' := max N 1
  let cut := max M (N'^(9/10:ℝ))
  have hN' : 0 < N' := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨cut, (Real.rpow_pos_of_pos hN' _).trans_le (le_max_right _ _), ?_⟩
  intro s hs
  have hr : 0 < r s.1 := by unfold r; positivity
  have hrs : N' ≤ r s.1 := by
    by_contra! h
    have hlt := Real.rpow_lt_rpow hr.le h (show (0:ℝ) < 9/10 by norm_num)
    exact (not_lt_of_ge ((le_max_right M (N'^(9/10:ℝ))).trans hs)) hlt
  obtain ⟨hl, hu⟩ := hN (r s.1) ((le_max_left N 1).trans hrs)
  have hmass (i : PhysicalFillingOpening.HighLevel s) := hM _ ((le_max_left M _).trans (hs.trans i.2.le))
  have hcross (i i' : PhysicalFillingOpening.HighLevel s) :
      Disjoint (soft (IdleLaw.mass s i.1)) (Body.hardBand (IdleLaw.mass s i'.1)) := by
    apply Set.disjoint_left.mpr
    intro z hsoft hhard
    have hz : z ≤ 1 := (hmass i).2.1 hsoft
    have hh := hhard.1
    linarith only [hz, hh, (hmass i').1]
  refine ⟨?_, hcross, fun i => (hmass i).2.2.2⟩
  intro i
  refine ⟨(hmass i).2.2.1, hcross i i, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro z hz hp
    exact (not_lt_of_ge ((hmass i).2.1 hz)) (hl.trans_le hp.1)
  · apply Set.disjoint_left.mpr
    intro z hz hp
    have ht : threshold s / 25 < IdleLaw.mass s i.1 / 25 := by linarith only [i.2]
    exact (not_lt_of_ge hp.2) ((hu.trans ht).trans hz.1)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

/-- On every sufficiently late original opening, a supplied physical partner
family gives the actual LargeAxes with literal support and exact Gram. -/
theorem late_opening (hτ : 0 < τ) (hτ' : τ ≤ 1) (hC : 22 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {s : IdleLaw.Setting} (P : QG.Canonical.BH.IdleLaw.Opening B s),
      0 < spacing s → M ≤ threshold s → Stored P p τ C →
      Nonempty (PhysicalBodyAxes.LargeAxes P p τ C) := by
  obtain ⟨M₁, hp₁, h₁⟩ := geometry p hτ hτ' hC
  obtain ⟨M₂, _, h₂⟩ :=
    PhysicalLargeBodyOpening.opening_families (p := p) (B := B) (x := x) hC
  refine ⟨max M₁ M₂, hp₁.trans_le (le_max_left _ _), ?_⟩
  intro s P hs hM T
  exact h₂ P τ hs ((le_max_right _ _).trans hM) (h₁ ((le_max_left _ _).trans hM)) T

end QG.Scalar.Microscopic.PhysicalLargeBodyThreshold
