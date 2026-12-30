import QG.Scalar.Measurements.Stations.Waves.StationWaveCutVelocity
import QG.Scalar.Measurements.Stations.Waves.StationWaveExtend
import QG.Scalar.Measurements.Stations.Waves.StationWavePaths

/-! Consecutive path energies including the last prescribed jet. -/

open Set Filter MeasureTheory QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Extend the paths on all harmonics of the actual trace list. The new
velocity uses the same field and the same differentiated cut energies. -/
theorem StationTraceJets.paths {d N : ℕ} {a b B H r : ℝ} {u v : ℝ × ℝ → ℝ}
    {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
    {A : Fin (d+1+1) → ℕ → ℝ} {mass : ModeIndex → ℝ} {G : Profile} {F : ℕ → Profile}
    (h : StationTraceJets I X Z p (d+1) N H A mass G F)
    (hB : 1 ≤ B) (hX : B⁻¹ ≤ X I.A) (hr : 0 ≤ r) (hR : X I.B ≤ r)
    (hBox : StationWaveControl b a B (d+1) u v)
    {Y : ModeIndex → ℝ × ℝ → ℝ} {U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hY : ∀ m, StationWaveEvolution b a r d (stationWavePotential id u v m)
      (Y m) (fun i => F i m) (U m)) :
    ∃ W : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ),
      (∀ m, ∀ j ≤ d+1, W m j = U m j) ∧
      ∀ m, StationWavePaths b a r (d+1) u v m (Y m) (fun i => F i m) (W m) := by
  have hs (m : ModeIndex) (x : ℝ) (hx : r < x) : F (d+1) m x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm =>
      hx.not_ge ((((h.face m).regular (d+1) le_rfl).2 hm).2.le.trans hR)
  choose W hW hJet using fun m => (hY m).extend hr (hs m)
  refine ⟨W,hW,fun m => ⟨(hY m).field,fun j hj => (hJet m j hj).1,
    fun j hj => (hJet m j hj).2.1,fun j hj => (hJet m j hj.le).2.2 hj,?_⟩⟩
  intro j hj s hs
  have ht : s ∈ Ico a b := ⟨hs.1.le,hs.2.trans_le (sub_le_self b hr)⟩
  exact h.velocity hB hX hBox le_rfl (hY m).field ht hj
    ((hJet m j (hj.trans (Nat.le_succ _))).2.1 s hs)
    ((hJet m (j+1) (Nat.succ_le_succ hj)).2.1 s hs)

end QG.Scalar.Measurements.Stations
