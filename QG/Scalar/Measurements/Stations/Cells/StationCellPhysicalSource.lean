import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTime

/-! The zero-extended residual in physical conformal time. -/

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The change to characteristic coordinates preserves compact supports. -/
def stationCellShear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv := fun z => by simp
  right_inv := fun z => by simp
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

/-- Pull back the zero extension by the change of variables `(s,x) ↦ (s+x,x)`. -/
noncomputable def stationCellPhysicalSource (b : ℝ) (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  stationCellZeroTime b g (z.1+z.2,z.2)

theorem stationCellPhysicalSource_jet {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {b : ℝ} {d : ℕ}
    (hz : ∀ j < d, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ∀ j < d,
      let G := fun z : ℝ × ℝ => iteratedDeriv j (fun t => stationCellPhysicalSource b g (t,z.2)) z.1
      (∀ s x, G (s,x) = if s+x < b then iteratedDeriv j (fun t => g (t,x)) (s+x) else 0) ∧
      Continuous G ∧ tsupport G ⊆ {z | (z.1+z.2,z.2) ∈ tsupport g ∧ z.1+z.2 ≤ b} ∧
      HasCompactSupport G ∧ MemLp G 2 volume ∧
      (j+1 < d → ∀ x s, HasDerivAt (fun t => G (t,x))
        (iteratedDeriv (j+1) (fun y => stationCellPhysicalSource b g (y,x)) s) s) := by
  have hShift (n : ℕ) (s x : ℝ) :
      iteratedDeriv n (fun t => stationCellPhysicalSource b g (t,x)) s =
        iteratedDeriv n (fun t => stationCellZeroTime b g (t,x)) (s+x) :=
    congrFun (iteratedDeriv_comp_add_const n (fun t => stationCellZeroTime b g (t,x)) x) s
  intro j hj G
  let J (z : ℝ × ℝ) := iteratedDeriv j (fun t => stationCellZeroTime b g (t,z.2)) z.1
  obtain ⟨hJ, hContinuous, hSupport, hCompact, _, hDerivative⟩ :=
    stationCellZeroTime_jet hg hc hz j hj
  have hG : G = J ∘ stationCellShear := funext fun ⟨s,x⟩ => hShift j s x
  have hGContinuous : Continuous G := hG.symm ▸ hContinuous.comp stationCellShear.continuous
  have hGSupport : tsupport G = stationCellShear ⁻¹' tsupport J := by
    rw [hG,tsupport_comp_eq_preimage]
  have hGCompact : HasCompactSupport G := hG.symm ▸ hCompact.comp_homeomorph stationCellShear
  refine ⟨?_, hGContinuous, fun _ hzG => hSupport (hGSupport.le hzG), hGCompact,
    hGContinuous.memLp_of_hasCompactSupport hGCompact, ?_⟩
  · intro s x
    exact (hShift j s x).trans (congrFun hJ (s+x,x))
  · intro hNext x s
    rw [hG, hShift]
    exact (hDerivative hNext x (s+x)).comp_add_const s x


end QG.Scalar.Measurements.Stations
