import QG.Scalar.Measurements.NullFaces.Curvature.StationMasterDensity
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeOnly
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource

/-! Compact-source approximation of a smooth probe supported at one odd mode. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private smoothList_finite from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Compact reads supported at the prescribed odd mode converge to the smooth target in energy. -/
theorem stationProbeApprox {C : ℝ} (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true → StationConeControl D →
    ∀ (W : StationEnergyFamily D true) (H : Harmonics)
      (U : ∀ J : StationCompactSource D, SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab)),
      (∀ J, W.read H J.val = (U J).read H) →
      ∀ m : ModeIndex, m.type = .odd →
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 D.B →
        let F : Profile := fun j => if j = m then f else 0
        ∃ (hF : energyDomain true (P.realize hχ hz).B F)
          (J : ℕ → StationCompactSource (P.realize hχ hz)),
          (∀ n j, j ≠ m → W.read H (J n).val j = 0) ∧
          Tendsto (fun n => faceEnergy (W.read_energy H (J n))) atTop (𝓝 (faceEnergy hF)) := by
  intro D hStrict hCone W H U hRead m hm f hf hSuppF F
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hFOnly (j : ModeIndex) (hj : j ≠ m) : F j = 0 := ite_eq_right hj
  have hFFin : (Function.support F).Finite := by
    refine (finite_singleton m).subset fun j hj => mem_singleton_iff.mpr ?_
    exact Classical.byContradiction fun hne => hj (hFOnly j hne)
  have hFm : F m = f := ite_eq_left rfl
  have hSmooth : smoothList F (Ioo 0 D.B) := by
    refine smoothList_finite {m} (fun j hj => hFOnly j (by simpa using hj)) ?_ ?_
    · intro j
      by_cases hj : j = m
      · rw [hj, hFm]
        exact hf
      · rw [hFOnly j hj]
        exact contDiff_const
    · intro j
      by_cases hj : j = m
      · rw [hj, hFm]
        exact hSuppF
      · simp [hFOnly j hj]
  have hF := faceEnergyDomain_smooth (positive := true) hB hSmooth
  obtain ⟨g, hgFin, hg, hSuppG, hTrace⟩ := seedMaster_arealTarget P hχ hz F hFFin hSmooth
  have hGOnly (j : ModeIndex) (hj : j ≠ m) : g j = 0 := by
    funext r
    by_cases hr : r ∈ Icc 0 P.rim
    · simpa only [hFOnly j hj, Pi.zero_apply] using hTrace j r hr
    · exact Function.notMem_support.mp fun h =>
        hr (Ioo_subset_Icc_self (hSuppG j (subset_tsupport _ h)))
  obtain ⟨tLift, htLift, hLift⟩ := stationMaster_graphLift P hχ hz hStrict (by simp) hCone
  obtain ⟨tApprox, htApprox, hApprox⟩ := seedMaster_graphApprox P hχ hz hStrict (by simp)
  obtain ⟨tOdd, htOdd, hOdd⟩ := seedMaster_graphOddOnly P hχ hz hStrict
  obtain ⟨L, hL, hEstimate⟩ := hApprox F hF g hgFin hg hSuppG hTrace
  let t := min tLift (min tApprox tOdd)
  have ht : 0 < t := lt_min htLift (lt_min htApprox htOdd)
  have htL : t ≤ tLift := min_le_left _ _
  have htA : t ≤ tApprox := (min_le_right _ _).trans (min_le_left _ _)
  have htO : t ≤ tOdd := (min_le_right _ _).trans (min_le_right _ _)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hSeq (n : ℕ) : ∃ J : StationCompactSource D,
      (∀ j, j ≠ m → W.read H J.val j = 0) ∧
      dist (faceEnergy (W.read_energy H J)) (faceEnergy hF) ^ 2 ≤ ε n ^ 2 := by
    let s := min t (ε n ^ 2 / (L + 1))
    have hL1 : 0 < L + 1 := by linarith
    have hε : 0 < ε n := by dsimp [ε]; positivity
    have hs : 0 < s := lt_min ht (div_pos (pow_pos hε _) hL1)
    have hst : s ≤ t := min_le_left _ _
    have hBound : s * (L + 1) ≤ ε n ^ 2 := (le_div_iff₀ hL1).mp (min_le_right _ _)
    have hSmall : L * s ≤ ε n ^ 2 := by linarith
    obtain ⟨J, hJ⟩ := hLift s ⟨hs, hst.trans htL⟩ g hgFin hg hSuppG W.toStationEquatorFamily H
    obtain ⟨hR, hA, _⟩ := W.green J.slab
    have hU := W.read_energy H J
    rw [hRead J] at hU
    have hData := hJ (U J)
    refine ⟨J, ?_, ?_⟩
    · rw [hRead J]
      exact hOdd s ⟨hs, hst.trans htO⟩ hR hA (U J) H hU m hm g hGOnly hData
    · rw [faceEnergy_dist_sq hB, hRead J]
      exact (hEstimate s ⟨hs, hst.trans htA⟩ hR hA (U J) H hU hData).trans hSmall
  let J (n : ℕ) := Classical.choose (hSeq n)
  refine ⟨hF, J, fun n => (Classical.choose_spec (hSeq n)).1,
    tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  exact le_of_sq_le_sq (Classical.choose_spec (hSeq n)).2 (by positivity)

end QG.Scalar.Measurements.Stations
