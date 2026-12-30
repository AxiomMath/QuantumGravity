import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedOccupationCapture
import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Powers

/-! Screened symmetric realization and the ordinary-energy graph of the
actual projected marked wave. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Boson QG.Spectral
open scoped Classical
set_option maxHeartbeats 800000

namespace QG.Scalar.Laboratory

open QG.Scalar.Microscopic (visitSectors)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector chart read)
open QG.Scalar.Binding.PressureFillingTensorRead (positionHilbert productWave)
open QG.Scalar.Binding.PressureFillingOneParticle (screened physicalAmp physicalAmp_valid momentumAmp)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (BandWord positionClosure positionSynthesis
  workingBand workingBand_screened momentumProduct chart_momentumProduct physicalBandFilter
  physicalBandFilter_is_angular physicalMemMomentumClosure_allScreened)
open QG.Scalar.Binding.PressureFillingFixedDegreeRead (read_norm_eq_of_wave_off)
open QG.Scalar.Scattering (ordered_symmetrize)
open QG.Scalar.Binding (vacancyFock_singleSector)
open private sectorRep sectorRep_memLp from QG.Boson.Completion
open private ambient_eq ambientWave_rep from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private chartIsometry momentumClosure momentumSynthesis momentumSector orderedWave physicalSource
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private orderedWave_rep from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
open private dialOrderedSpace_closed dialOrdered_congr from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private oneDateSymmetrize_congr from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

private theorem oneDateMomentumProduct_mem {B : QG.Scalar.Binding.PressureFillingClosedTensorRead.Band}
    (hB : ∀ v ∈ B, v ∈ screened) {a : ℝ} (ha : 0 < a) {n : ℕ}
    (q : BandWord B n) : momentumProduct hB ha q ∈ momentumClosure ha n := by
  let f : Fin n → screened := fun j => ⟨q j, hB (q j) (q j).property⟩
  apply (LinearMap.range (momentumSynthesis ha n)).le_topologicalClosure
  exact ⟨Finsupp.single f 1, by simp [momentumSynthesis, f, momentumProduct]⟩

private theorem angular_product_rep {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) {n : ℕ}
    (q : BandWord (workingBand K l u) n) :
    ∀ᵐ k : Shell n ∂volume,
      sectorRep (momentumProduct (workingBand_screened K l u) ha q) k ≠ 0 →
        ∀ j, ‖(a / K) • k j‖ ∈ Icc l u := by
  let f : Fin n → screened := fun j => ⟨q j, (q j).property.1⟩
  let L := a / (2 * Real.pi)
  have hL : L ≠ 0 := by positivity
  have hEq (p : Space3) : (K / (2 * Real.pi))⁻¹ • (L • p) = (a / K) • p := by
    rw [smul_smul]
    congr 1
    dsimp [L]
    field_simp [Real.pi_ne_zero, hK.ne']
  have hLeg (j : Fin n) : ∀ᵐ p ∂volume, ‖(a / K) • p‖ ∉ Icc l u →
      physicalSource a (f j) p = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae
      (q j).property.2] with p hp hOut
    have hh := hp (by simpa only [Function.comp_apply, hEq] using hOut)
    funext i
    change (L ^ (3 / 2 : ℝ) : ℝ) * momentumAmp (q j) (L • p) i = 0
    rw [hh, Pi.zero_apply, mul_zero]
  have hEval (j : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).ae (hLeg j)
  have hRep :
      sectorRep (momentumProduct (workingBand_screened K l u) ha q) =ᵐ[volume]
        productSector (fun j => physicalSource a (f j)) :=
    orderedWave_rep _ _
  filter_upwards [hRep, ae_all_iff.mpr hEval] with k hk hEval hNZ j
  by_contra hOut
  apply hNZ
  rw [hk]
  funext σ
  exact Finset.prod_eq_zero (Finset.mem_univ j) (congrFun (hEval j hOut) (σ j))

private theorem oneDateMomentumProduct_fix {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K)
    {n : ℕ} (q : BandWord (workingBand K l u) n) :
    physicalBandFilter a K l u n (momentumProduct (workingBand_screened K l u) ha q) =
      momentumProduct (workingBand_screened K l u) ha q := by
  let w := momentumProduct (workingBand_screened K l u) ha q
  apply Lp.ext
  filter_upwards [physicalBandFilter_is_angular hK n w, angular_product_rep ha hK q] with k hk hBand
  rw [hk]
  by_cases h : k ∈ {k : Shell n | ∀ j, ‖(a / K) • k j‖ ∈ Icc l u}
  · exact indicator_of_mem h _
  · have hZero : sectorRep w k = 0 := by
      by_contra hNZ
      exact h (hBand hNZ)
    exact (indicator_of_notMem h _).trans (WithLp.ofLp_injective 2 hZero).symm

private def screenedBandMomentum {a K l u : ℝ} (ha : 0 < a) (n : ℕ) :
    Submodule ℂ (PositionSector n) :=
  (momentumClosure ha n ⊓ dialOrderedSpace n) ⊓
    (physicalBandFilter a K l u n - ContinuousLinearMap.id ℂ (PositionSector n)).toLinearMap.ker

private theorem screenedBandMomentum_mem {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K)
    {n : ℕ} (q : BandWord (workingBand K l u) n) :
    momentumProduct (workingBand_screened K l u) ha q ∈ screenedBandMomentum (K := K) (l := l) (u := u) ha n := by
  let f : Fin n → screened := fun j => ⟨q j, (q j).property.1⟩
  have hRep :
      sectorRep (momentumProduct (workingBand_screened K l u) ha q) =ᵐ[volume]
        productSector (fun j => physicalSource a (f j)) :=
    orderedWave_rep _ _
  refine ⟨⟨oneDateMomentumProduct_mem (workingBand_screened K l u) ha q, ?_⟩, ?_⟩
  · exact dialOrdered_congr hRep.symm (product_screen fun j => physicalAmp_valid ha (f j))
  · change physicalBandFilter a K l u n (momentumProduct (workingBand_screened K l u) ha q) -
      momentumProduct (workingBand_screened K l u) ha q = 0
    exact sub_eq_zero.mpr (oneDateMomentumProduct_fix ha hK q)

private theorem screenedBandMomentum_closed {a K l u : ℝ} (ha : 0 < a) (n : ℕ) :
    IsClosed (screenedBandMomentum (K := K) (l := l) (u := u) ha n : Set (PositionSector n)) :=
  (((LinearMap.range (momentumSynthesis ha n)).isClosed_topologicalClosure).inter
    (dialOrderedSpace_closed n)).inter
      ((physicalBandFilter a K l u n - ContinuousLinearMap.id ℂ (PositionSector n)).isClosed_ker)

private theorem chart_surj_workingBand {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K)
    {n : ℕ} {y : PositionSector n} (hy : y ∈ positionClosure (workingBand K l u) n) :
    ∃ w ∈ screenedBandMomentum (K := K) (l := l) (u := u) ha n, chart ha n w = y := by
  let M := screenedBandMomentum (K := K) (l := l) (u := u) ha n
  let hM : M ≤ momentumClosure ha n := fun _ hw => hw.1.1
  let : CompleteSpace M := (screenedBandMomentum_closed ha n).completeSpace_coe
  let U : M →ₗᵢ[ℂ] PositionSector n := (chartIsometry ha n).comp ({ toLinearMap := Submodule.inclusion hM, norm_map' := fun _ => rfl })
  have hU (w : M) : U w = chart ha n (w : PositionSector n) := by
    change chartIsometry ha n ⟨w, hM w.property⟩ =
      chartIsometry ha n ((momentumClosure ha n).orthogonalProjectionOnto w)
    exact congrArg (chartIsometry ha n) (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨w, hM w.property⟩ : momentumClosure ha n)).symm
  have hr : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
  have hGen (q : BandWord (workingBand K l u) n) : productWave (fun j => q j) ∈ Set.range U := by
    refine ⟨⟨momentumProduct (workingBand_screened K l u) ha q, screenedBandMomentum_mem ha hK q⟩, ?_⟩
    rw [hU]
    exact chart_momentumProduct (workingBand_screened K l u) ha q
  have hm : y ∈ Set.range U := by
    apply closure_minimal _ hr hy
    rintro _ ⟨z, rfl⟩
    change positionSynthesis (workingBand K l u) n z ∈ U.toLinearMap.range
    simp only [positionSynthesis, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hGen q)
  obtain ⟨w, hw⟩ := hm
  exact ⟨w, w.property, (hU w).symm.trans hw⟩

private theorem oneDatePhysicalMomentum_mem {c : Constants} (x : Realized c)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (v : x.H.E) :
    momentumSector (visitSectors x) n v ∈ momentumClosure ha n :=
  physicalMemMomentumClosure_allScreened x ha n v

private theorem oneDatePhysicalSector_rep {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    sectorRep (momentumSector (visitSectors x) n v) =ᵐ[volume] x.F.wave n v :=
  ambientWave_rep _ ((x.F.valid n v).1)

private theorem oneDateRead_symmetrize {c : Constants} (x : Realized c)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (v : x.H.E) :
    oneDatePositionSymmetrize n (read x ha n v) = read x ha n v := by
  let w := momentumSector (visitSectors x) n v
  have hRep : sectorRep (oneDatePositionSymmetrize n w) =ᵐ[volume]
      symmetrize (x.F.wave n v) :=
    (oneDatePositionSymmetrize_rep w).trans (oneDateSymmetrize_congr (oneDatePhysicalSector_rep x n v))
  have hSym : symmetrize (x.F.wave n v) =ᵐ[volume] x.F.wave n v := by
    filter_upwards [ae_all_iff.mpr (x.F.valid n v).2.1] with k hk
    funext σ
    simp only [symmetrize, hk, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_ne_zero n))
  have h : oneDatePositionSymmetrize n w = w :=
    ambient_eq (hRep.trans (hSym.trans (oneDatePhysicalSector_rep x n v).symm))
  change oneDatePositionSymmetrize n (chart ha n w) = chart ha n w
  rw [← oneDateChart_symmetrize ha (oneDatePhysicalMomentum_mem x ha n v), h]

/-- A symmetric position wave in the closed common working band has an
actual screened Fock realization in that degree and that physical annulus. -/
theorem oneDatePhysical_of_symmetric_workingBand {c : Constants} (x : Realized c)
    {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) {n : ℕ}
    {y : PositionSector n} (hy : y ∈ positionClosure (workingBand K l u) n)
    (hSym : oneDatePositionSymmetrize n y = y) :
    ∃ v : x.H.E, read x ha n v = y ∧
      (∀ j, j ≠ n → x.F.wave j v =ᵐ[volume] 0) ∧
      (∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n, x.F.wave n v k σ ≠ 0 →
        ∀ j, ‖(a / K) • k j‖ ∈ Icc l u) := by
  obtain ⟨w, hw, hChart⟩ := chart_surj_workingBand ha hK hy
  have hOrdered : Ordered (sectorRep w) := ⟨sectorRep_memLp w, hw.1.2⟩
  obtain ⟨v, hv, hoff⟩ := vacancyFock_singleSector x.F (ordered_symmetrize hOrdered)
  refine ⟨v, ?_, hoff, ?_⟩
  · have hRep : momentumSector (visitSectors x) n v = oneDatePositionSymmetrize n w :=
      ambient_eq ((oneDatePhysicalSector_rep x n v).trans (hv.trans (oneDatePositionSymmetrize_rep w).symm))
    change chart ha n (momentumSector (visitSectors x) n v) = y
    rw [hRep, oneDateChart_symmetrize ha hw.1.1, hChart, hSym]
  · have hW : physicalBandFilter a K l u n w = w := sub_eq_zero.mp hw.2
    let A := {k : Shell n | ∀ j, ‖(a / K) • k j‖ ∈ Icc l u}
    have hOut : ∀ᵐ k : Shell n ∂volume, k ∉ A → sectorRep w k = 0 := by
      filter_upwards [physicalBandFilter_is_angular hK n w] with k hk h
      rw [hW, indicator_of_notMem h] at hk
      exact congrArg WithLp.ofLp hk
    have hPerm (π : Equiv.Perm (Fin n)) :=
      (shell_perm_preserving π).quasiMeasurePreserving.ae hOut
    filter_upwards [ae_all_iff.mpr hPerm, hv] with k hk hv σ hNZ
    by_contra h
    have hAll (π : Equiv.Perm (Fin n)) : sectorRep w (k ∘ π) = 0 := hk π fun hπ =>
      h (fun j => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hπ (π.symm j))
    apply hNZ
    rw [hv]
    simp [symmetrize, hAll]

/-- A screened band-valued one-particle retention yields a physical
projection of the original wave with exactly its ordered projected read. -/
theorem oneDatePhysical_positionPower {c : Constants} (x : Realized c)
    {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) {n : ℕ} (v : x.H.E)
    (P : Op positionHilbert) (hP : ∀ q, P q ∈ workingBand K l u) :
    ∃ w : x.H.E, read x ha n w = oneDatePositionPower P n (read x ha n v) ∧
      (∀ j, j ≠ n → x.F.wave j w =ᵐ[volume] 0) ∧
      (∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n, x.F.wave n w k σ ≠ 0 →
        ∀ j, ‖(a / K) • k j‖ ∈ Icc l u) :=
  oneDatePhysical_of_symmetric_workingBand x ha hK
    (oneDatePositionPower_mem_positionClosure P _ hP n (read x ha n v))
    (by rw [← oneDatePositionPower_symmetrize, oneDateRead_symmetrize])

/-- The given wider annulus covers the actual correlated copy-false marker
when it covers the three original scalar bump supports in the same chart. -/
theorem oneDateMarkerPhysical_commonBand {c : Constants} (x : Realized c)
    {a K l u A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ)
    (hWidth : ρ ≤ (20 * A ^ (3 / 4 : ℝ))⁻¹)
    (hBand : ∀ p : Space3, BH.Body.marker A false (BH.frequency c p) ≠ 0 →
      ‖(a / K) • p‖ ∈ Icc l u) {v : x.H.E}
    (hv : x.F.wave 3 v =ᵐ[volume] oneDateMarkerPhysical c A ρ) :
    ∀ᵐ k : Shell 3 ∂volume, ∀ σ : Spins 3, x.F.wave 3 v k σ ≠ 0 →
      ∀ j, ‖(a / K) • k j‖ ∈ Icc l u := by
  filter_upwards [hv] with k hk σ hNZ j
  rw [hk] at hNZ
  exact hBand _ ((oneDateMarkerPhysical_support c hA hρ hWidth hNZ).2.2 j)


end QG.Scalar.Laboratory
