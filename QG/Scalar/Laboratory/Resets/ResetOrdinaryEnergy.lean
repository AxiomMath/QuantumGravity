import QG.Scalar.Laboratory.Resets.ResetOrdinaryCylinder
import QG.Scalar.Laboratory.Resets.CylinderEnergy
import QG.Recognition.Blocks

/-! The uncompressed physical energy form on the original Schrödinger
prefix and the exact vacuum spectator. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson Oscillator Approximation Recognition

open private fieldPrefix_character from QG.Scalar.Laboratory.Resets.ResetOrdinaryCylinder
open private coordinateTest coordinateTest_char coordinateChar_total fockTest
  cylinderVacuumEmbedding cylinderVacuumEmbedding_test from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private weightedCylinderEnergy from QG.Scalar.Laboratory.Resets.CylinderEnergy

variable {H K : Hilbert} {n : ℕ} (S : Sectors H) (b : WhiteBasis)
  (F : Split (oscillatorSpace n) K H)
  (hF : ∀ z : PhaseSpace n, F.left.pull
    (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
      unitaryOp (S.displacement (resetPlaneAmplitude b z)))
  (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac)

include hF hv in
private theorem resetOrdinary_vacuumEmbedding (u : (oscillatorSpace n).E) :
    F.pair u v = cylinderVacuumEmbedding S b n u := by
  have he : pairWith F v = (cylinderVacuumEmbedding S b n).toContinuousLinearMap := by
    apply onTotal (coordinateChar_total n)
    intro a
    change F.pair (coordinateTest ⟨gaussChar a, gaussBB a⟩) v =
      cylinderVacuumEmbedding S b n (coordinateTest ⟨gaussChar a, gaussBB a⟩)
    rw [cylinderVacuumEmbedding_test, coordinateTest_char]
    unfold fockTest
    rw [← hv, fieldPrefix_character S b F hF]
  exact DFunLike.congr_fun he u

include hF hv in
/-- The physical free-energy form of any Schwartz input in the full
ordinary finite factor has the exact weighted lowering Gram, with the
same vacuum spectator. This statement covers the lowerings of arbitrary
prefix wave functions, including non-Gaussian ones. -/
theorem resetOrdinary_energy_form {hbar : ℝ} (hh : 0 ≤ hbar)
    (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (Removal.dm 1))
    (f : SchwartzMap (Coord n) ℂ) :
    let x := F.pair (f.toLp 2 volume) v
    let u (i : Fin n) := F.pair (Complex.I • normalizedLower i f) v
    (S.fock hbar).energy.form x x
      (∑ i, ∑ j, cylinderEnergyGram b hbar i j * ⟪u i, u j⟫_ℂ) := by
  dsimp only
  have hx := resetOrdinary_vacuumEmbedding S b F hF v hv
    (show (oscillatorSpace n).E from f.toLp 2 volume)
  rw [hx]
  simp_rw [resetOrdinary_vacuumEmbedding S b F hF v hv]
  exact weightedCylinderEnergy S b hh he f

open Spectral

private theorem resetCost_le_form {H : Hilbert} {A : Spectrum H} (ha : A.nonnegative)
    {u : H.E} {z : ℂ} (hz : A.form u u z) {d : ℝ} (hd : 0 ≤ d) :
    (ev u (A.bounded (cost d))).re ≤ z.re := by
  obtain ⟨a,b,ha',hb',hab⟩ := hz
  rw [graphUnique hb' ha'] at hab
  have hn : ‖a‖ ^ 2 = (⟪a, a⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) (x := a)
  rw [← hab, ← hn, rootMoment ha ha', ev, costDiag A hd]
  have hi : Integrable (fun e => e) (A.law u) := (rootDom ha u).mp ha'.choose
  let := A.finite u
  have hc := clipInt (A.law u) hd
  exact integral_mono_ae hc hi ((positiveAE ha u).mono fun e he => clipLtId he d)

private theorem resetFieldRead_columns {H M Y : Hilbert} (J : Split H M Y)
    {I : Type*} [Fintype I] (u : I → H.E) (v : I → M.E) (hv : Orthonormal ℂ v)
    (A : Op H) :
    ev (∑ j, J.pair (u j) (v j)) (J.left.pull A) = ∑ j, ev (u j) A := by
  classical
  simp only [ev, map_sum, J.first, sum_inner, inner_sum, J.inner,
    orthonormal_iff_ite.mp hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

include hF hv in
/-- On the original field-memory carrier, a finite orthonormal column
expansion with Schwartz field columns has its actual truncated field
mean bounded by their summed physical lowering Gram. The estimate is
uniform in the truncation and keeps every off-diagonal energy weight
inside each field column. -/
theorem resetOrdinary_jointEnergy {M Y : Hilbert} (J : Split H M Y)
    {hbar : ℝ} (hh : 0 ≤ hbar) (ha : (S.fock hbar).energy.nonnegative)
    (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (Removal.dm 1))
    {I : Type*} [Fintype I] (f : I → SchwartzMap (Coord n) ℂ) (w : I → M.E)
    (hw : Orthonormal ℂ w) {d : ℝ} (hd : 0 ≤ d) :
    let x := ∑ j, J.pair (F.pair ((f j).toLp 2 volume) v) (w j)
    let u (j : I) (i : Fin n) := F.pair (Complex.I • normalizedLower i (f j)) v
    (ev x (J.left.pull ((S.fock hbar).energy.bounded (cost d)))).re ≤
      ∑ j, (∑ i, ∑ k, cylinderEnergyGram b hbar i k * ⟪u j i, u j k⟫_ℂ).re := by
  dsimp only
  rw [resetFieldRead_columns J _ w hw, Complex.re_sum]
  exact Finset.sum_le_sum fun j _ =>
    resetCost_le_form ha (resetOrdinary_energy_form S b F hF v hv hh he (f j)) hd

end QG.Scalar.Laboratory
