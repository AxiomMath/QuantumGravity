import QG.Geometry.Constraints.GaugeSolve
import QG.Geometry.Constraints.GaugeParity

/-! One choice of the lapse and shift corrections, their parity,
and identification of the higher-order solutions on test planes. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

def einsteinGauge (c : Constants) (s : ℕ) : GaugeLift (einsteinGerm c s) :=
  Classical.choice (gauge_lift _)

def multipliers (c : Constants) (z : Label) : Potentials :=
  readPotential ((einsteinGauge c 5).correction (includeLabel 5 z))

variable {c : Constants} {s : ℕ}

theorem multipliers_origin (c : Constants) :
    (multipliers c 0).u = 0 ∧ (multipliers c 0).Y = 0 := by
  simp only [multipliers, map_zero, GaugeLift.correction_zero, readPotential,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  exact ⟨rfl, rfl⟩

theorem multipliers_radius (C : Chart c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ C.radius ∧ ∀ z, smallData ε z →
      (∀ x, 0 < 1 + (multipliers c z).u x) ∧
      (∀ w : Unknown 5, PreservesGauge c (fields z) (C.solve z) (readPotential w) ↔
        w = (einsteinGauge c 5).correction (includeLabel 5 z)) := by
  let S := einsteinGerm c 5
  let G := einsteinGauge c 5
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((S.near le_rfl C.radii.2).and (G.lapse_positive.and G.unique))
  refine ⟨min r C.radius, lt_min hr C.radii.1, min_le_right _ _, fun z hz => ?_⟩
  have hZ := (lt_min_iff.mp (smallData_include hz)).1
  obtain ⟨hh, hp, hu⟩ := h (y := includeLabel 5 z) (by rwa [dist_zero_right])
  obtain ⟨hb, hn, hc⟩ := hh z rfl
  have hsmall : smallData C.radius z := hz.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have he := (C.branch z hsmall).2.2.2 _ hb hn hc
  rw [readData_include] at hu
  rw [← he]
  exact ⟨hp, hu (fields_tt z)⟩

def Parity.unknown : Parity → Unknown s → Unknown s
  | .reversal, u => (u.1, -u.2)
  | .scalar, u => u

theorem Parity.read_unknown (e : Parity) (u : Unknown s) :
    readPotential (e.unknown u) = e.potentials (readPotential u) := by
  cases e
  · simp only [unknown, potentials, readPotential, Pi.neg_apply, map_neg]
    rfl
  · rfl

theorem multipliers_parity (C : Chart c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, smallData ε z → ∀ e : Parity,
      multipliers c (e.act z) = e.potentials (multipliers c z) := by
  obtain ⟨r, hr, hle, h⟩ := multipliers_radius C
  refine ⟨r, hr, fun z hz e => ?_⟩
  have hu : PreservesGauge c (fields z) (C.solve z) (multipliers c z) :=
    (h z hz).2 _ |>.mpr rfl
  have he := e.preserves hu
  rw [← e.solve C (hz.trans_le (ENNReal.ofReal_le_ofReal hle)), multipliers,
    ← e.read_unknown] at he
  have he' := ((h _ ((e.small z).mpr hz)).2 _).mp he
  rw [multipliers, ← he', e.read_unknown]
  rfl

/-- The neighborhood can depend on the plane and on the requested order. -/
theorem analytic_multipliers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Chart c) (L : E →ₗ[ℝ] Label) (s : ℕ) (hs : 5 ≤ s) :
    ∃ A : E → Unknown s, A 0 = 0 ∧ AnalyticAt ℝ A 0 ∧
      HasFDerivAt A (0 : E →L[ℝ] Unknown s) 0 ∧
      ∀ᶠ y in 𝓝 0, readPotential (A y) = multipliers c (L y) ∧
        PreservesGauge c (fields (L y)) (C.solve (L y)) (readPotential (A y)) := by
  let S := einsteinGerm c s
  let G := einsteinGauge c s
  let B := includeLabel s ∘L L.toContinuousLinearMap
  let A := G.correction ∘ B
  have ht := B.continuous.tendsto' 0 0 (map_zero B)
  refine ⟨A, by simp [A, G.correction_zero],
    G.correction_analytic.comp_of_eq (B.analyticAt _) (map_zero B), ?_, ?_⟩
  · have hd : HasFDerivAt G.correction (0 : FreeData s →L[ℝ] Unknown s) (B 0) := by
      rw [map_zero]
      exact G.correction_flat
    simpa only [ContinuousLinearMap.zero_comp] using hd.comp 0 B.hasFDerivAt
  · obtain ⟨r, hr, _, h⟩ := multipliers_radius C
    filter_upwards [ht.eventually G.unique, S.agrees C hs L, smallData_plane L hr]
      with y hy he hy'
    have ht' : readData (B y) = fields (L y) := readData_include s (L y)
    have hw : readPotential (S.solve (B y)) = C.solve (L y) := he
    have hp : PreservesGauge c (fields (L y)) (C.solve (L y)) (readPotential (A y)) := by
      rw [← ht', ← hw]
      exact (hy (ht' ▸ fields_tt (L y)) _).mpr rfl
    have hr' := ((h _ hy').2 (reduceOrder s (A y))).mp (by rwa [read_reduceOrder hs])
    exact ⟨(read_reduceOrder hs _).symm.trans (congrArg readPotential hr'), hp⟩

end QG.Geometry
