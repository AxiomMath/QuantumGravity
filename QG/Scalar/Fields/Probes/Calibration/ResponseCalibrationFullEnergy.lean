import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPrintedBracket
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph
import QG.Spectral.Forms

/-! Remove the common bounded compression in the installed Einstein commutator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay QG.Spectral
open private entryCommutatorValue from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTablePrice
open private spinMassDensity sectorAnnularBudget from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTableLaboratoryPrice

/-- Finite first energy moments on the original momentum lists follow from
the free spectral square-root graph, with no separate sector hypothesis. -/
theorem responseCalibration_firstMoment_of_rootGraph {c : Constants} (x : Realized c)
    {v z : x.H.E} (hv : Graph x.F.energy.root v z) :
    (∀ m, Integrable (fun k : Shell m => (freeTotal c.hbar k).1 * spinMassDensity x v m k) volume) ∧
    HasSum (fun m => ∫ k : Shell m, (freeTotal c.hbar k).1 * spinMassDensity x v m k) (‖z‖^2) := by
  have hw := (fock_energy_graph_wave x.F radMeas v z).mp hv
  have hA (m : ℕ) : (fun k : Shell m => (freeTotal c.hbar k).1 * spinMassDensity x v m k)
      =ᵐ[volume] spinMassDensity x z m := by
    filter_upwards [hw m] with k hk
    have he : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg _)
    unfold spinMassDensity
    rw [hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, norm_smul, mul_pow, radSq he]
  refine ⟨fun m => (sectorMass_integrable (x.F.valid m z)).congr (hA m).symm, ?_⟩
  refine (fock_sector_diagonal_hasSum x.F z).congr_fun fun m => ?_
  rw [sectorInner_diag_re]
  exact integral_congr_ae (hA m)

/-- The bounded commutator cuts converge on the vectors and on their
free-energy images in the maximal operator graph. -/
theorem responseCalibration_freeEnergyCut_limits {c : Constants} (x : Realized c)
    {v z : x.H.E} (hv : Graph x.F.energy.operator v z) :
    (Tendsto (fun n : ℕ => x.F.energy.P (Icc 0 (n : ℝ)) v) atTop (𝓝 v)) ∧
      Tendsto (fun n : ℕ => x.F.energy.P (Icc 0 (n : ℝ))
        (x.F.energy.bounded (responseCalibrationRowEnergySymbol n) v)) atTop (𝓝 z) := by
  let A := x.F.energy
  have hA : A.nonnegative := (freeOrbit x.F c.quantum).positive
  have hBand (u : x.H.E) (n : ℕ) : ∀ᵐ e ∂A.law u,
      e ∈ Icc 0 (n : ℝ) ↔ e ∈ Recognition.band freq n := by
    filter_upwards [positiveAE hA u] with e he
    simp [Recognition.band, freq, he, abs_of_nonneg he]
  have hp (u : x.H.E) (n : ℕ) : A.P (Icc 0 (n : ℝ)) u = A.P (Recognition.band freq n) u := by
    rw [← boundedInd A measurableSet_Icc, ← boundedInd A (bandMeas freqMeas n)]
    apply boundedCongr A (indBB measurableSet_Icc) (indBB (bandMeas freqMeas n))
    filter_upwards [hBand u n] with e heq
    by_cases h : e ∈ Icc 0 (n : ℝ)
    · simp [ind, h, heq.mp h]
    · have hb : e ∉ Recognition.band freq n := mt heq.mpr h
      simp [ind, h, hb]
  have htr (u : x.H.E) : Tendsto (fun n : ℕ => A.P (Icc 0 (n : ℝ)) u) atTop (𝓝 u) :=
    (bandLimit A freqMeas u).congr fun n => (hp u n).symm
  refine ⟨htr v, (htr z).congr fun n => ?_⟩
  have he (n : ℕ) : A.bounded (responseCalibrationRowEnergySymbol n) v = A.bounded (Recognition.cut freq n) v := by
    apply boundedCongr A (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg n)) (cutBB freqMeas n)
    filter_upwards [hBand v n] with e heq
    by_cases h : e ∈ Icc 0 (n : ℝ)
    · simp [responseCalibrationRowEnergySymbol, Recognition.cut, freq, h, heq.mp h]
    · have hb : e ∉ Recognition.band freq n := mt heq.mpr h
      simp [responseCalibrationRowEnergySymbol, Recognition.cut, h, hb]
  have hg := (graphBandIff A freqMeas).mp hv n
  change A.P (Icc 0 (n : ℝ)) z =
    A.P (Icc 0 (n : ℝ)) (A.bounded (responseCalibrationRowEnergySymbol n) v)
  rw [he n, hg, ← hp z n, ← mul_apply_eq_comp,
    ← A.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]

/-- Same stage threshold and laboratory price, now on the actual physical
free-energy operator domain. The commutator is read as a form on the
two graph vectors, using only boundedness of the installed dyad. -/
theorem einsteinTable_commutator_fullEnergy_laboratory_le (c : Constants) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (j : ℕ) (L : ℕ → ℝ) (hL : ∀ i, 0 < L i),
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (d : ℕ), r₀ ≤ (2 : ℝ)^d →
        ∀ (x : Realized c) (W : Windows) (start cap : ℝ), 0 ≤ cap →
        ∀ (_hl : Late c W d) (_hj : W.stage ((2 : ℝ)^d) = j)
          (v w zv zw : x.H.E), Graph x.F.energy.operator v zv → Graph x.F.energy.operator w zw →
        let r := (2 : ℝ)^d
        let T := atScale x W start cap d (einsteinTable c L hL (W.stage r))
        ‖⟪zw,T v⟫_ℂ - ⟪w,T zv⟫_ℂ‖ ≤ K *
          ((∑' m, sectorAnnularBudget x W start cap d v m) +
            ∑' m, sectorAnnularBudget x W start cap d w m) := by
  obtain ⟨K, hK, hTable⟩ := einsteinTable_gated_commutator_laboratory_le c
  refine ⟨K, hK, fun j L hL => ?_⟩
  obtain ⟨r₀, hr₀, hPrice⟩ := hTable j L hL
  refine ⟨r₀, hr₀, fun d hd x W start cap hcap hl hj v w zv zw hv hw => ?_⟩
  intro r T
  have hA := (freeOrbit x.F c.quantum).positive
  have hMoment (y : x.H.E) (hy : y ∈ x.F.energy.operator.domain) :=
    responseCalibration_firstMoment_of_rootGraph x
      (show Graph x.F.energy.root y (x.F.energy.root ⟨y, operatorToRoot hA hy⟩) from
        ⟨operatorToRoot hA hy, rfl⟩)
  have hy (y : x.H.E) (hy : y ∈ ({v,w} : Finset x.H.E)) : y ∈ x.F.energy.operator.domain := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hv.choose
    · exact hw.choose
  obtain ⟨hvP, hvE⟩ := responseCalibration_freeEnergyCut_limits x hv
  obtain ⟨hwP, hwE⟩ := responseCalibration_freeEnergyCut_limits x hw
  have ht := (hwE.inner (𝕜 := ℂ) ((T.continuous.tendsto v).comp hvP)).sub
    (hwP.inner (𝕜 := ℂ) ((T.continuous.tendsto zv).comp hvE))
  apply le_of_tendsto ht.norm
  exact Eventually.of_forall fun (n : ℕ) =>
    hPrice d hd x W start cap n hcap (Nat.cast_nonneg n) hl hj v w
      (fun y hy' => (hMoment y (hy y hy')).1)
      (fun y hy' => (hMoment y (hy y hy')).2.summable)

end QG.Scalar.Scattering.ParticleCalibration
