import QG.Boson.Spatial
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyAnalysis
import QG.Scalar.Integration.ClockLines.RegisteredPutAdjoint

/-! The original band analysis is off the vacuum under spatial translation covariance. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Recognition

set_option autoImplicit false

variable {c : Constants} {J : ℝ} {s : Schedule}

private theorem compression_vacuum {x : Realized c} (d : Canonical.BH.Compression x J s) :
    d.P x.o = 0 := by
  have hbase : 0 < d.guard.base :=
    (show 0 < 2 * r s.floor by unfold r; positivity).trans_le d.guard.high.2.1
  have hguard (k : Shell 0) : ¬ Guard.sharp c s d.guard.base J k := by
    intro hk
    have h := hk.1
    simp only [Guard.A, sumEnergy, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hbase.not_ge h
  have hzero : x.F.wave 0 (d.P x.o) =ᵐ[volume] 0 := by
    filter_upwards [d.projected.2.2.2.2 x.o 0, d.guard.region.2.2 x.o 0] with k hp hg
    rw [hp, hg, ite_eq_right (hguard k), ite_self, Pi.zero_apply]
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at hzero
  have hpair : ⟪d.P x.o, x.o⟫_ℂ = 0 := by
    have hv : x.o = x.F.o := x.Q.vacuum
    rw [hv, inner_empty x.F _ _ (fun _ => vacuum_positive x.F)]
    rw [← hv, congrFun hzero default]
    simp
  have hp : d.P (d.P x.o) = d.P x.o := DFunLike.congr_fun d.projected.2.1 x.o
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← d.P.adjoint_inner_left, d.projected.1.adjoint_eq, hp]
  exact hpair

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- When every spatial translation commutes with the band analysis,
its full image satisfies the off-vacuum premise of the raw row laws. -/
theorem lineAnalyse_vacuum_orthogonal (d : Canonical.BH.Compression X J s)
    (j : ℕ) (Z : ℝ → Spectrum completedHilbert) (b z : ℝ)
    (hcomm : ∀ Y : Space3, Commute (Canonical.SpatialInput.translate X Y)
      (lineAnalyse s j d.C (Canonical.BH.bandProject d j) Z b z))
    (u : completedHilbert.E) :
    ⟪(X).o, lineAnalyse s j d.C (Canonical.BH.bandProject d j) Z b z u⟫_ℂ = 0 := by
  let o : completedHilbert.E := (X).o
  let E : Op completedHilbert := Canonical.BH.bandProject d j
  let A : Op completedHilbert := lineAnalyse (H := completedHilbert) s j d.C E Z b z
  let T : Space3 → Op completedHilbert := Canonical.SpatialInput.translate X
  have hBand0 : E o = 0 := by
    change d.C.P _ (d.P (X).o) = 0
    rw [compression_vacuum d, map_zero]
  have hA0 : A o = 0 := by
    simp only [A, lineAnalyse, mul_apply_eq_comp, hBand0, map_zero]
  have hT0 (Y : Space3) : T Y o = o := by
    change Canonical.SpatialInput.translate X Y (X).o = (X).o
    rw [show (X).o = (X).F.o from (X).Q.vacuum]
    exact vacuum_character (X).F _
  have hAdj (Y : Space3) : Commute (T Y) A.adjoint := by
    have hc : T (-Y) * A = A * T (-Y) := (hcomm (-Y)).eq
    have h := congrArg (star : Op completedHilbert → Op completedHilbert) hc
    rw [star_mul, star_mul] at h
    change A.adjoint * (T (-Y)).adjoint = (T (-Y)).adjoint * A.adjoint at h
    have hneg : (T (-Y)).adjoint = T Y := by
      change (Canonical.SpatialInput.translate X (-Y)).adjoint = Canonical.SpatialInput.translate X Y
      rw [lineTranslate_adjoint, neg_neg]
    rw [hneg] at h
    exact h.symm
  have hfixed (Y : Space3) : T Y (A.adjoint o) = A.adjoint o := by
    have h := DFunLike.congr_fun (hAdj Y).eq o
    change T Y (A.adjoint o) = A.adjoint (T Y o) at h
    rwa [hT0] at h
  have hl : c.length ≠ 0 := by
    unfold Constants.length
    exact (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  have heigen (Y : Space3) : ∃ a : ℂ,
      (completedSectors.fock c.hbar).charge.bounded (character c.hbar (0, Y)) (A.adjoint o) =
        a • A.adjoint o := by
    refine ⟨1, ?_⟩
    have h := hfixed (c.length⁻¹ • Y)
    change (completedSectors.fock c.hbar).charge.bounded
      (character c.hbar (0, c.length • (c.length⁻¹ • Y))) (A.adjoint o) = A.adjoint o at h
    rw [smul_inv_smul₀ hl] at h
    simpa only [one_smul] using h
  have hv := completedSectors.spatial_eigenvector c.quantum (A.adjoint o) heigen
  have ho : (completedSectors.fock c.hbar).o = o := (X).Q.vacuum.symm
  rw [ho] at hv
  have hcoeff : ⟪o, A.adjoint o⟫_ℂ = 0 := by
    rw [A.adjoint_inner_right, hA0, inner_zero_left]
  have hz : A.adjoint o = 0 := hv.trans (by rw [hcoeff, zero_smul])
  change ⟪o, A u⟫_ℂ = 0
  rw [← A.adjoint_inner_left, hz, inner_zero_left]

end QG.Scalar.Integration.RegisteredClockBlocks
