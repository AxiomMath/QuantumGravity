import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockPrefixAlgebra
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingRadial

/-! Exact radial generator columns and energy caps for the closing clock. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private closing_energy_column closing_apply_graphControl
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private rareReturn_lower_displacement rareReturn_lower_preserves_below
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction

variable {c : Constants} {x : Realized c}

/-- The physical prefix floor, a ceiling transfer for the installed
splitting rotation, and the fixed outer floor place the low input in
any prescribed positive radial interval. -/
theorem rareReturn_closing_radial_entered_cap (P Z O : Unitary x.H x.H)
    {d₀ d₁ A B : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hA : 0 < A) (hB : 0 < B)
    (hPrefix : ∀ v, boundedEnergy x d₀ v → P v = v)
    (hSplit : ∀ d > (0 : ℝ), ∀ v, boundedEnergy x d v → boundedEnergy x (A*d) (Z v))
    (hOuter : ∀ v, boundedEnergy x d₁ v → O v = v) :
    ∃ d > (0 : ℝ), ∀ v, boundedEnergy x d v → boundedEnergy x (B/2) (O (Z (P v))) := by
  let d := min d₀ (min d₁ (B/2) / A)
  have hd : 0 < d := lt_min hd₀ (div_pos (lt_min hd₁ (by positivity)) hA)
  have hdA : A*d ≤ min d₁ (B/2) := by
    rw [mul_comm, ← le_div_iff₀ hA]
    exact min_le_right _ _
  refine ⟨d, hd, fun v hv => ?_⟩
  rw [hPrefix v (boundedEnergy_mono (min_le_left _ _) hv)]
  have hz := hSplit d hd v hv
  rw [hOuter _ (boundedEnergy_mono (hdA.trans (min_le_left _ _)) hz)]
  exact boundedEnergy_mono (hdA.trans (min_le_right _ _)) hz

/-- A cap transfer cancels the low incident input in the strict high
radial projection. -/
theorem rareReturn_closing_radial_high_input_eq (V : Unitary x.H x.H) {d B : ℝ}
    (hCap : ∀ v, boundedEnergy x d v → boundedEnergy x B (V v)) (u : x.H.E) :
    x.F.energy.P (Ioi B) (V u) = x.F.energy.P (Ioi B) (V (x.F.energy.P (Ioi d) u)) := by
  let E := x.F.energy
  let u₀ := E.P (Iic d) u
  let u₁ := E.P (Ioi d) u
  have h₀ : boundedEnergy x d u₀ := by
    change (E.P (Iic d) * E.P (Iic d)) u = u₀
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hLow := hCap u₀ h₀
  have hZero : E.P (Ioi B) (V u₀) = 0 := by
    have h := response_projection_complement (x := x) (Iic B) measurableSet_Iic (V u₀)
    rw [compl_Iic, show E.P (Iic B) (V u₀) = V u₀ from hLow] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hU : u₀ + u₁ = u := by
    simpa only [u₀, u₁, compl_Iic] using
      response_projection_complement (x := x) (Iic d) measurableSet_Iic u
  conv_lhs => rw [← hU]
  rw [map_add, map_add, hZero, zero_add]

/-- A spectral projection of a graph-controlled output uses the same
input order and coefficient as the map itself. -/
theorem rareReturn_closing_radial_projected_input (V : Unitary x.H x.H)
    (hV : GraphControl x.F.energy V) {I : Set ℝ} (hI : MeasurableSet I) {p : ℝ} (hp : 0 ≤ p) :
    ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ {u z : x.H.E},
      Graph (x.F.energy.power k) u z →
      x.F.energy.graphBound p (x.F.energy.P I (V u)) (C*‖z‖) := by
  let E := x.F.energy
  obtain ⟨q, C, _, hC, hVq⟩ := hV p hp
  obtain ⟨k, hk⟩ := exists_nat_ge q
  refine ⟨k, C, hC, fun {u z} hz => ?_⟩
  obtain ⟨y, hy, hyN⟩ := powerMono (freeOrbit x.F c.quantum).positive hk hz
  obtain ⟨w, hw, hwN⟩ := closing_apply_graphControl hVq hy
  refine ⟨E.P I w, projectionGraph hI (powerMeas p) hw, ?_⟩
  exact (reached_projection_contract E hI w).trans
    (hwN.trans (mul_le_mul_of_nonneg_left hyN hC.le))

/-- The genuine column of the installed radial conjugate on an
energy-graph input. Its image under the final radial factor is the
ordinary energy commutator, with a fixed unscaled graph loss. -/
theorem rareReturn_closing_radial_column (R : Unitary x.H x.H)
    (hR : GraphControl x.F.energy R) {p : ℝ} (hp : 0 ≤ p) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {v z : x.H.E},
      let E := x.F.energy
      let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
      Graph (E.power q) v z →
      ∃ y k, Graph E.operator v y ∧ Graph Hₚ.operator v (y+k) ∧
        E.graphBound p (R k) (C*‖z‖) := by
  let E := x.F.energy
  let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
  have hE := (freeOrbit x.F c.quantum).positive
  have hTransport : Transported Hₚ E R := by
    simpa only [Hₚ, LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried R.symm E)
  obtain ⟨a, A, ha, hA, hR₀⟩ := hR p hp
  obtain ⟨b, B, hb, hB, hR₁⟩ := hR (p+1) (by positivity)
  let q := max (a+1) b
  refine ⟨q, hb.trans (le_max_right _ _), 2*(A+B), by positivity, ?_⟩
  intro v z _ _ hz
  obtain ⟨a₁, ha₁, ha₁N⟩ := powerMono hE (le_max_left (a+1) b) hz
  obtain ⟨y, hy, y₁, hy₁, hy₁N⟩ := closing_energy_column hE ha ha₁
  obtain ⟨w, hw, hwN⟩ := closing_apply_graphControl hR₀ hy₁
  obtain ⟨b₁, hb₁, hb₁N⟩ := powerMono hE (le_max_right (a+1) b) hz
  obtain ⟨u, hu, huN⟩ := closing_apply_graphControl hR₁ hb₁
  obtain ⟨s, hs, s₁, hs₁, hs₁N⟩ := closing_energy_column hE hp hu
  let k := R.symm s - y
  have hk : R k = s - R y := by
    simp only [k, map_sub, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨y, k, hy, ?_, s₁-w, ?_, ?_⟩
  · apply (transportGraph hTransport freqMeas _ _).mpr
    rw [map_add, hk, add_sub_cancel]
    exact hs
  · rw [hk]
    exact graphSub hs₁ hw
  · calc
      ‖s₁-w‖ ≤ ‖s₁‖ + ‖w‖ := norm_sub_le ..
      _ ≤ 2*(B*‖z‖) + A*(2*‖z‖) :=
        add_le_add (hs₁N.trans (mul_le_mul_of_nonneg_left
          (huN.trans (mul_le_mul_of_nonneg_left hb₁N hB.le)) (by norm_num)))
          (hwN.trans (mul_le_mul_of_nonneg_left
            (hy₁N.trans (mul_le_mul_of_nonneg_left ha₁N (by norm_num))) hA.le))
      _ = 2*(A+B)*‖z‖ := by ring

/-- On the exact reducing interval, the maximal graph of the fitted
radial conjugate reads the installed lower insertion after hard shift.
The applied graph column itself stays in the interval. -/
theorem rareReturn_closing_radial_lower_readback {f : Factors x} {p : Packets x}
    {A : CollisionData} (R : Canonical.RadialProduct.Data p A f) {v z : x.H.E}
    (hv : x.F.energy.P (Iio (c.mass * R.M.B)) v = v) :
    let E := x.F.energy
    let Y := R.low.apply
    let Hₚ : Spectrum x.H := (Witness.carriedPVM f.radial.symm E).spectral
    Graph Hₚ.operator v z ↔ Graph E.operator (Y v) (Y z) := by
  intro E Y Hₚ
  let I := Iio (c.mass * R.M.B)
  have hTransport : Transported Hₚ E f.radial := by
    simpa only [Hₚ, LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried f.radial.symm E)
  have hY {u : x.H.E} (hu : E.P I u = u) : E.P I (Y u) = Y u :=
    rareReturn_lower_preserves_below Y (rareReturn_lower_displacement R) hu
  have hYinv {u : x.H.E} (hu : E.P I u = u) : E.P I (Y.symm u) = Y.symm u :=
    rareReturn_lower_preserves_below Y.symm
      (lowerClock_displacement_symm _ (rareReturn_lower_displacement R)) hu
  have hR {u : x.H.E} (hu : E.P I u = u) : E.P I (f.radial u) = f.radial u := by
    rw [rareReturn_radial_eq_lower R hu]
    exact hY hu
  have hRinv {u : x.H.E} (hu : E.P I u = u) : E.P I (f.radial.symm u) = f.radial.symm u := by
    rw [rareReturn_radial_symm_eq_lower R hu]
    exact hYinv hu
  have hColumn (V : Unitary x.H x.H) (hV : E.P I (V v) = V v)
      (hInv : ∀ {u : x.H.E}, E.P I u = u → E.P I (V.symm u) = V.symm u)
      (h : Graph E.operator (V v) (V z)) : E.P I z = z := by
    have hp := projectionGraph (measurableSet_Iio (a := c.mass * R.M.B)) freqMeas h
    change Graph E.operator (E.P I (V v)) (E.P I (V z)) at hp
    rw [hV] at hp
    have hz := hInv (graphUnique hp h)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hz
  constructor
  · intro h
    have hb := (transportGraph hTransport freqMeas _ _).mp h
    have hz := hColumn f.radial (hR hv) hRinv hb
    rw [rareReturn_radial_eq_lower R hv, rareReturn_radial_eq_lower R hz] at hb
    exact hb
  · intro h
    have hz := hColumn Y (hY hv) hYinv h
    apply (transportGraph hTransport freqMeas _ _).mpr
    rw [rareReturn_radial_eq_lower R hv, rareReturn_radial_eq_lower R hz]
    exact h

/-- Assemble the two exact input projections of the radial conjugate.
The carried radial error is the sum of the carried columns. -/
theorem rareReturn_closing_radial_join (R : Unitary x.H x.H) (Q : Op x.H)
    {B p K₀ K₁ : ℝ} {v y₀ y₁ k₀ k₁ : x.H.E} :
    let E := x.F.energy
    let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
    let v₀ := E.P (Iic B) v
    let v₁ := E.P (Ioi B) v
    Graph E.operator v₀ y₀ → Graph E.operator v₁ y₁ →
    Graph Hₚ.operator v₀ (y₀+k₀) → Graph Hₚ.operator v₁ (y₁+k₁) →
    E.graphBound p (Q k₀) K₀ → E.graphBound p (Q k₁) K₁ →
    Graph E.operator v (y₀+y₁) ∧ Graph Hₚ.operator v ((y₀+y₁)+(k₀+k₁)) ∧
      E.graphBound p (Q (k₀+k₁)) (K₀+K₁) := by
  intro E Hₚ v₀ v₁ hy₀ hy₁ hk₀ hk₁ h₀ h₁
  have hV : v₀+v₁ = v := by
    simpa only [v₀, v₁, compl_Iic] using
      response_projection_complement (x := x) (Iic B) measurableSet_Iic v
  have hy := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hy₀) (graphMem.mp hy₁))
  have hk := graphMem.mpr (Hₚ.operator.graph.add_mem (graphMem.mp hk₀) (graphMem.mp hk₁))
  rw [hV] at hy hk
  rw [add_add_add_comm] at hk
  obtain ⟨z₀,hz₀,hz₀N⟩ := h₀
  obtain ⟨z₁,hz₁,hz₁N⟩ := h₁
  refine ⟨hy,hk,z₀+z₁,?_,(norm_add_le _ _).trans (add_le_add hz₀N hz₁N)⟩
  rw [map_add]
  exact graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hz₀) (graphMem.mp hz₁))

end QG.Scalar.Fields
