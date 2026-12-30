import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGauge
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddGauge
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularChart

/-! Local gauge invariance at the actual pivots of the signed background. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null (Diamond Bondi tangentBlock tangentMix Strict)
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

private theorem seedMaster_marked_pivots
    (hS : Strict (P.realize hχ hz) C positive)
    (hv : positive = false → z = 0 ∧ θ.1 = 0)
    {r : ℝ} (hr : r ∈ Ioc 0 P.rim) :
    (positive = false → P.fields.φ =ᶠ[𝓝 (0,r)] 0) ∧
    (positive = true → ∃ L : SeedMasterLowChart P, (0,r) ∈ L.positive) := by
  constructor
  · intro h
    obtain ⟨rfl,_⟩ := hv h
    obtain ⟨δ,hδ,_,hFlat,_⟩ := P.vacuum_incoming
    have h₀ : (0,r) ∈ Ioo (-δ) δ ×ˢ (P.S ∩ Ioi 0) :=
      ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,P.arc (Ioc_subset_Icc_self hr),hr.1⟩
    filter_upwards [(isOpen_Ioo.prod (P.open_s.inter isOpen_Ioi)).mem_nhds h₀] with p hp
    exact (hFlat p.1 hp.1 p.2 hp.2.1 (le_of_lt hp.2.2)).2.2.2
  · rintro rfl
    obtain ⟨L⟩ := P.seedMaster_lowChart hχ hz hS
    exact ⟨L,L.marked hr⟩

/-- At a regular sphere the three Bondi rows and a Cartesian Lie germ
force the vanishing of every normalized master on a quotient neighborhood. -/
theorem seedMasterBondiWave_zero_of_lie
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (positive : Bool) (H : Harmonics) {ξ : Four → Four} :
    let d := P.realize hχ hz
    a ∈ d.patch → (positive = false → P.fields.φ =ᶠ[𝓝 a] 0) →
    (positive = true → ∃ L : SeedMasterLowChart P, a ∈ L.positive) →
    Bondi d v.1 → (∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap d.q a n.val)) →
    (∀ n : Angle, ∀ᶠ q in 𝓝 (radialMap d.q a n.val),
      v.1 q = lie d.g ξ q ∧ v.2 q = fderiv ℝ d.field q (ξ q)) →
    ∀ j, seedMasterBondiWave P hχ hz positive H v j =ᶠ[𝓝 a] 0 := by
  intro d ha hFlat hCurved hb hξ hLie j
  have hRay := seedMaster_sphere_eventually ha (Q := fun p =>
      ContDiffAt ℝ 2 ξ p ∧ ∀ᶠ q in 𝓝 p,
        v.1 q = lie d.g ξ q ∧ v.2 q = fderiv ℝ d.field q (ξ q))
    fun n => ((hξ n).eventually (by decide)).and (hLie n).eventually_nhds
  have hPivots : ∀ᶠ p in 𝓝 a, (positive = false → P.fields.φ =ᶠ[𝓝 p] 0) ∧
      (positive = true → ∃ L : SeedMasterLowChart P, p ∈ L.positive) := by
    cases positive
    · exact (hFlat rfl).eventually_nhds.mono fun _ h => ⟨fun _ => h,by simp⟩
    · obtain ⟨L,hL⟩ := hCurved rfl
      have hO : IsOpen L.positive := L.open_u.prod (L.open_i.inter isOpen_Ioi)
      exact (hO.eventually_mem hL).mono fun _ h => ⟨by simp,fun _ => ⟨L,h⟩⟩
  filter_upwards [d.chart.1.mem_nhds ha,hPivots,hRay] with p hp hZ h
  have hn (n : Angle) := mem_sphere_zero_iff_norm.mp n.property
  have hB := (d.chart.1.eventually_mem hp).mono fun q hq (n : Angle) => hb q hq n.val (hn n)
  by_cases ho : j.type = .odd
  · rw [seedMasterBondiWave,ite_eq_left ho]
    exact P.seedMasterOddField_zero_of_lie hχ hz hp (fun n => (h n).1)
      (fun n => (h n).2.mono fun _ h => h.1) (hB.mono fun _ h n => (h n).2.1) H j ho
  have hNear := seedMasterLocalLie_of_germs d hp (W := v)
    (fun n => (h n).1) (fun n => (h n).2) hB
  apply P.seedMaster_localGaugeWave hχ hz positive H j ho hNear
  · exact fun h => ⟨0,hZ.1 h.1⟩
  · intro hf hd
    obtain ⟨L,hL⟩ := hZ.2 (Bool.eq_true_of_not_eq_false (fun h => hf ⟨h,by omega⟩))
    exact L.g_ne hL
  · intro hf hd
    by_cases hh : 2 ≤ j.degree
    · exact isUnit_iff_ne_zero.mpr (P.seedMaster_det_pos hχ hz
        (lt_of_lt_of_le (by norm_num : (2:ℝ) < 6) (seedMasterEven_angular_ge hh)) hp).ne'
    obtain ⟨L,hL⟩ := hZ.2 (Bool.eq_true_of_not_eq_false (fun h => hf ⟨h,by omega⟩))
    rw [show angular j = 2 by norm_num [angular,show j.degree = 1 by omega]]
    exact L.det_unit hL

/-- A zero perturbation at the marked sphere before the move gives zero
master germs after any regular Bondi move. -/
theorem seedMasterMove_wave_zero_of_germ
    (hS : Strict (P.realize hχ hz) C positive) (hv : positive = false → z = 0 ∧ θ.1 = 0)
    (V : SeedMasterMove P hχ hz w) (H : Harmonics) {r : ℝ} (hr : r ∈ Ioc 0 P.rim)
    (hZero : ∀ n : Angle, Fields.ZeroPerturbationGerm w (radialMap P.q (0,r) n.val)) :
    ∀ j, V.wave positive H j =ᶠ[𝓝 (0,r)] 0 := by
  let d := P.realize hχ hz
  have hp := d.chart.2.1 hr
  obtain ⟨hF,hC⟩ := seedMaster_marked_pivots hS hv hr
  rw [seedMasterBondiWave_move]
  refine seedMasterBondiWave_zero_of_lie P hχ hz positive H hp hF hC V.bondi
    (fun n => V.gauge.1 _ hp _ (mem_sphere_zero_iff_norm.mp n.property) 2) ?_
  intro n
  filter_upwards [(hZero n).1,(hZero n).2] with q hm hφ
  simp [movePoints,hm,hφ]

end QG.Scalar.Measurements.Stations
