import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectral
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The bounded upper injection lifted through the three-particle velocity chart. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Recognition

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants}

/-- The literal chart supplier. Its range is the full velocity L² space over the
mass-cut Fock sector, and its initial projection is the occupation-three mass cut. -/
structure VelocityChart (x : Realized c) (massFloor : ℝ) where
  chart : x.H.E →L[ℂ] Lp x.H.E 2 velocityMeasure
  chartNorm : ∀ v, ‖chart v‖ = ‖numberAt x 3 (massCut x massFloor v)‖
  chartRange : ∀ f : Lp x.H.E 2 velocityMeasure,
    (∀ᵐ u ∂velocityMeasure, massCut x massFloor (f u) = f u) ↔ ∃ v, chart v = f
  chartCharge : ∀ B, MeasurableSet B → ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.F.charge.P B v) u = x.F.charge.P B (chart v u)
  chartBoost : ∀ A : Lorentz, ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.F.boost A v) u = x.F.boost A (chart v (A.L.symm (velocityFour u)).2)
  chartParity : ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.θ.boundary.symmetry.sign v) u = x.θ.boundary.symmetry.sign (chart v u)
  chartReversal : ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.θ.boundary.symmetry.mate v) u = x.θ.boundary.symmetry.mate (chart v (-u))

variable (x : Realized c) (massFloor : ℝ)

private theorem charge_commute (A B : Set Four) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Commute (x.F.charge.P A) (x.F.charge.P B) := by
  show x.F.charge.P A * x.F.charge.P B = x.F.charge.P B * x.F.charge.P A
  rw [← x.F.charge.inter _ _ hA hB, ← x.F.charge.inter _ _ hB hA, Set.inter_comm]

private theorem charge_energy_bound_commute (B : Set Four) (hB : MeasurableSet B)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (x.F.charge.P B) (x.F.energy.bounded f) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.charge.P B (x.F.energy.bounded f v) = x.F.energy.bounded f (x.F.charge.P B v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles B hB n (x.F.energy.bounded f v), x.F.particles B hB n v,
    fock_energy_bounded_wave x.F hf n v,
    fock_energy_bounded_wave x.F hf n (x.F.charge.P B v)] with k h₁ h₂ h₃ h₄
  by_cases hk : freeTotal c.hbar k ∈ B
  · simp only [h₁, h₂, h₃, h₄, hk, ite_true]
  · simp only [h₁, h₂, h₄, hk, ite_false, smul_zero]

private theorem numberAt_charge_commute (i : ℕ) (B : Set Four) (hB : MeasurableSet B) :
    Commute (numberAt x i) (x.F.charge.P B) := by
  apply ContinuousLinearMap.ext
  intro v
  change numberAt x i (x.F.charge.P B v) = x.F.charge.P B (numberAt x i v)
  apply wave_extensionality x.F
  intro n
  have hc (w : x.H.E) := x.F.count {(i : ℝ)} (measurableSet_singleton _) n w
  filter_upwards [hc (x.F.charge.P B v), hc v,
    x.F.particles B hB n (numberAt x i v), x.F.particles B hB n v] with k h₁ h₂ h₃ h₄
  change x.F.wave n (numberAt x i _) k = _ at h₁
  change x.F.wave n (numberAt x i _) k = _ at h₂
  rw [h₁, h₃, h₂, h₄]
  split_ifs <;> rfl

def threeCut : Op x.H := numberAt x 3 * massCut x massFloor

theorem threeCut_count (v : x.H.E) :
    numberAt x 3 (threeCut x massFloor v) = threeCut x massFloor v := by
  have hn : numberAt x 3 * numberAt x 3 = numberAt x 3 := by
    unfold numberAt
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), Set.inter_self]
  change ((numberAt x 3) * ((numberAt x 3) * massCut x massFloor)) v = _
  rw [← mul_assoc, hn]
  rfl

theorem threeCut_projection : IsProjection (threeCut x massFloor) := by
  have hm := massEvent_measurable (c := c) massFloor
  have hc := numberAt_charge_commute x 3 (massEvent (c := c) massFloor) hm
  have hn : numberAt x 3 * numberAt x 3 = numberAt x 3 := by
    unfold numberAt
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), Set.inter_self]
  have hM : massCut x massFloor * massCut x massFloor = massCut x massFloor := by
    change x.F.charge.P (massEvent (c := c) massFloor) *
      x.F.charge.P (massEvent (c := c) massFloor) = _
    rw [← x.F.charge.inter _ _ hm hm, Set.inter_self]
    rfl
  refine ⟨?_, ?_⟩
  · change star (x.F.number.P {(3 : ℝ)} * x.F.charge.P (massEvent (c := c) massFloor)) = _
    rw [star_mul, (x.F.charge.symm _ hm).star_eq,
      (x.F.number.symm _ (measurableSet_singleton (3 : ℝ))).star_eq]
    exact hc.eq.symm
  · change (numberAt x 3 * massCut x massFloor) * (numberAt x 3 * massCut x massFloor) = _
    have hh : Commute (numberAt x 3) (massCut x massFloor) := hc
    rw [mul_assoc, ← mul_assoc (massCut x massFloor), ← hh.eq, mul_assoc (numberAt x 3),
      hM, ← mul_assoc, hn]
    rfl

theorem threeCut_charge_commute (B : Set Four) (hB : MeasurableSet B) :
    Commute (threeCut x massFloor) (x.F.charge.P B) :=
  (numberAt_charge_commute x 3 B hB).mul_left
    (charge_commute x (massEvent (c := c) massFloor) B
      (massEvent_measurable (c := c) massFloor) hB)

variable {x massFloor} (K : VelocityChart x massFloor)

theorem chart_threeCut (v : x.H.E) :
    K.chart (threeCut x massFloor v) = K.chart v := by
  have hp : threeCut x massFloor (threeCut x massFloor v) = threeCut x massFloor v :=
    DFunLike.congr_fun (threeCut_projection x massFloor).2 v
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, K.chartNorm]
  change ‖threeCut x massFloor (threeCut x massFloor v - v)‖ = 0
  rw [map_sub, hp, sub_self, norm_zero]

theorem chart_eq_of_fixed {v w : x.H.E}
    (hv : threeCut x massFloor v = v) (hw : threeCut x massFloor w = w)
    (h : K.chart v = K.chart w) : v = w := by
  have hz : ‖K.chart (v-w)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [K.chartNorm] at hz
  change ‖threeCut x massFloor (v-w)‖ = 0 at hz
  rwa [map_sub, hv, hw, norm_eq_zero, sub_eq_zero] at hz

variable (high : ℝ) (W : AnnularProfile) (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C)
  (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ high)

private theorem spectralSection_mass (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, massCut x massFloor (spectralSection x massFloor high W C hC starts v u) =
      spectralSection x massFloor high W C hC starts v u := by
  filter_upwards [spectralSection_ae x massFloor high W C hC starts v] with u hu
  have hc := charge_energy_bound_commute x (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor) (weightBorel_of_bound W C hC c.mass u)
  have h := DFunLike.congr_fun hc.eq (sourceCut x massFloor high v)
  change massCut x massFloor (x.F.energy.bounded _ (sourceCut x massFloor high v)) =
    x.F.energy.bounded _ (massCut x massFloor (sourceCut x massFloor high v)) at h
  rw [hu, h, sourceCut_mass_fixed]

private def chartPreimage (v : x.H.E) : x.H.E :=
  Classical.choose ((K.chartRange _).mp (spectralSection_mass high W C hC starts v))

private theorem chartPreimage_eq (v : x.H.E) :
    K.chart (chartPreimage K high W C hC starts v) = spectralSection x massFloor high W C hC starts v :=
  Classical.choose_spec ((K.chartRange _).mp (spectralSection_mass high W C hC starts v))

private def value (v : x.H.E) : x.H.E :=
  threeCut x massFloor (chartPreimage K high W C hC starts v)

theorem value_fixed (v : x.H.E) :
    threeCut x massFloor (value K high W C hC starts v) = value K high W C hC starts v :=
  DFunLike.congr_fun (threeCut_projection x massFloor).2 _

theorem chart_value (v : x.H.E) :
    K.chart (value K high W C hC starts v) = spectralSection x massFloor high W C hC starts v :=
  (chart_threeCut K _).trans (chartPreimage_eq K high W C hC starts v)

theorem value_weighted (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, K.chart (value K high W C hC starts v) u =
      x.F.energy.bounded (fun e => (W.atEnergy (e / c.mass) u : ℂ))
        (sourceCut x massFloor high v) := by
  rw [chart_value]
  exact spectralSection_ae x massFloor high W C hC starts v

theorem value_norm (v : x.H.E) : ‖value K high W C hC starts v‖ = ‖sourceCut x massFloor high v‖ := by
  rw [← value_fixed K high W C hC starts v]
  change ‖numberAt x 3 (massCut x massFloor (value K high W C hC starts v))‖ = _
  rw [← K.chartNorm, chart_value, spectralSection_norm]

/-- The unique vector in the chart's occupation-three initial space with the
specified cutoff and annular spectral multiplication. -/
def injectionMap : Op x.H := by
  let v := value K high W C hC starts
  let L : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := v
      map_add' := fun a b => by
        apply chart_eq_of_fixed K (value_fixed K high W C hC starts _)
        · rw [map_add, value_fixed, value_fixed]
        rw [map_add]
        apply Lp.ext
        filter_upwards [value_weighted K high W C hC starts (a+b),
          value_weighted K high W C hC starts a, value_weighted K high W C hC starts b,
          Lp.coeFn_add (K.chart (v a)) (K.chart (v b))] with u huv hua hub hsum
        change K.chart (v _) u = _ at huv hua hub
        rw [huv, hsum, Pi.add_apply, hua, hub, map_add, map_add]
      map_smul' := fun z a => by
        apply chart_eq_of_fixed K (value_fixed K high W C hC starts _)
        · simp only [RingHom.id_apply, map_smul]
          exact congrArg (z • ·) (value_fixed K high W C hC starts a)
        simp only [RingHom.id_apply, map_smul]
        apply Lp.ext
        filter_upwards [value_weighted K high W C hC starts (z • a),
          value_weighted K high W C hC starts a, Lp.coeFn_smul z (K.chart (v a))] with u huv hua hs
        change K.chart (v _) u = _ at huv hua
        rw [huv, hs, Pi.smul_apply, hua, map_smul, map_smul] }
  exact L.mkContinuous 1 fun a => by
    change ‖value K high W C hC starts a‖ ≤ 1 * ‖a‖
    rw [value_norm, one_mul]
    exact ((sourceCut x massFloor high).le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (sourceCut_norm_le_one x massFloor high))

theorem injectionMap_metric :
    (injectionMap K high W C hC starts).adjoint * injectionMap K high W C hC starts =
      massCut x massFloor * upperCut x high := by
  let J := injectionMap K high W C hC starts
  let Q := sourceCut x massFloor high
  have hQ := sourceCut_projection x massFloor high
  apply operatorDiag
  intro v
  change ⟪v, J.adjoint (J v)⟫_ℂ = ⟪v, Q v⟫_ℂ
  have hq : Q (Q v) = Q v := DFunLike.congr_fun hQ.2 v
  have hself := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ.1 v (Q v)
  change ⟪Q v, Q v⟫_ℂ = ⟪v, Q (Q v)⟫_ℂ at hself
  rw [hq] at hself
  rw [ContinuousLinearMap.adjoint_inner_right, ← hself, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  exact congrArg (fun t : ℝ => (t : ℂ)^2) (value_norm K high W C hC starts v)

theorem injectionMap_three : numberAt x 3 * injectionMap K high W C hC starts =
    injectionMap K high W C hC starts := by
  ext v
  change numberAt x 3 (value K high W C hC starts v) = _
  exact threeCut_count x massFloor _

theorem injectionMap_charge (B : Set Four) (hB : MeasurableSet B) :
    Commute (injectionMap K high W C hC starts) (x.F.charge.P B) := by
  apply ContinuousLinearMap.ext
  intro v
  let P := x.F.charge.P B
  let j := value K high W C hC starts
  let Q := sourceCut x massFloor high
  change j (P v) = P (j v)
  apply chart_eq_of_fixed K (value_fixed K high W C hC starts _)
  · rw [show threeCut x massFloor (P (j v)) = P (threeCut x massFloor (j v)) from
      DFunLike.congr_fun (threeCut_charge_commute x massFloor B hB).eq _, value_fixed]
  apply Lp.ext
  filter_upwards [K.chartCharge B hB (j v), value_weighted K high W C hC starts v,
    value_weighted K high W C hC starts (P v)] with u hu h₁ h₂
  have hc : Commute Q P := by
    change Commute (sourceCut x massFloor high) _
    rw [sourceCut_charge]
    apply charge_commute
    · exact (massEvent_measurable (c := c) massFloor).inter
        (measurable_fst (highEvent_measurable (c := c) high))
    · exact hB
  have hq : Q (P v) = P (Q v) := DFunLike.congr_fun hc.eq v
  have he := charge_energy_bound_commute x B hB (weightBorel_of_bound W C hC c.mass u)
  rw [h₂, hu, h₁, hq]
  exact (DFunLike.congr_fun he.eq (Q v)).symm

end QG.Scalar.Scattering.AnnularFrame
