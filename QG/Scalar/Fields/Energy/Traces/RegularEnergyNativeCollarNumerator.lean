import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarJets

/-! Action and tapered free prices on the recentered Fourier energy collar. -/

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff InnerProductSpace Nat

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture
open ScalarModel.BH (Schedule units)
open private compactScale_inv compactScale_pos taperedDilatedEnergy
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private coefficientSynthesis linear_iteratedFDeriv_high_zero
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCoordinatePrice
open private taperedDilatedEnergy_energy_le fixedAnnulusRate_nonneg
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private nativeCollar_weighted_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local instance : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal

variable {s : Schedule} {j : ℕ}

/-- Derivative base for composing a finite phase chart with the original
quadratic preparation at order three. -/
def nativeCollarActionBase {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (s : Schedule) (j : ℕ) (H M : ℝ) : ℝ :=
  max 1 (nativeCollarPreparationPrice D s j H M * (1 + M))

def nativeCollarNumeratorPrice {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (s : Schedule) (j : ℕ) (H C M : ℝ) (m : ℕ) : ℝ :=
  H * ((m ! : ℝ) * C * nativeCollarActionBase D s j H M ^ m) +
    (2 : ℝ) ^ m * (2 * max 1 M) ^ 2

/-- In the energy coordinates the tapered free term is the square of the
norm of a linear map of norm at most two, independent of the mesh. -/
theorem nativeCollar_free_jets (S : Stage s j) :
    let E (p : NativeCollarEnergySpace S) :=
      regularEnergyNativeFree S (amplitude S (nativeCollarDecode S p))
    ContDiff ℝ ∞ E ∧
      ∀ n p (M : ℝ), ‖p‖ ≤ M →
        ‖iteratedFDeriv ℝ n E p‖ ≤ (2 : ℝ) ^ n * (2 * max 1 M) ^ 2 := by
  intro E
  let U := (taperedDilatedEnergy S 1).comp ((coefficientSynthesis S).comp (nativeCollarDecode S).toLinearMap)
  have hT (p : NativeCollarEnergySpace S) :
      X 0 (U p) ∧ xNorm 0 (U p) ≤ 2 * ‖p‖ := by
    obtain ⟨hX, hN⟩ := taperedDilatedEnergy_energy_le S (L := 1) (by norm_num)
      (nativeCollar_mesh_energy_le S (nativeCollarDecode S p) 0).1
    have hEq : nativeCollarEnergyCoordinates S (nativeCollarDecode S p) = p :=
      (nativeCollarEnergyCoordinates S).apply_symm_apply p
    rw [← nativeCollarEnergyCoordinates_norm, hEq] at hN
    refine ⟨hX, ?_⟩
    change xNorm 0 (taperedDilatedEnergy S 1 (amplitude S (nativeCollarDecode S p))) ≤ _
    simpa only [pow_zero, mul_one] using hN
  have hA (p : NativeCollarEnergySpace S) : Amplitude (U p) := by
    have hEq : xWeight 0 (U p) = U p := by funext k; simp [xWeight, weightedAmp]
    exact hEq ▸ (hT p).1
  let A : NativeCollarEnergySpace S →ₗ[ℝ] RealFrameAmbient :=
    { toFun := fun p => ampLp (U p)
      map_add' := fun p q => by rw [map_add, ampLp_add (hA p) (hA q)]
      map_smul' := fun t p => by
        change ampLp (U (t • p)) = t • ampLp (U p)
        rw [map_smul]
        change ampLp ((t : ℂ) • U p) = (t : ℂ) • ampLp (U p)
        exact ampLp_smul (t : ℂ) (hA p) }
  have hNorm (p : NativeCollarEnergySpace S) : ‖A p‖ ≤ 2 * ‖p‖ := by
    change ‖ampLp (U p)‖ ≤ _
    rw [ampLp_norm (hA p), ← xNorm_zero_eq_normAmp]
    exact (hT p).2
  let L := A.mkContinuous 2 hNorm
  have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hNorm
  have hEq (p : NativeCollarEnergySpace S) : E p = ‖L p‖ ^ 2 := by
    change normAmp (toEnergy units (weightedAmp (amplitude S (nativeCollarDecode S p))
      fun k => S.taper ‖k‖)) ^ 2 = ‖ampLp (U p)‖ ^ 2
    rw [ampLp_norm (hA p)]
    congr 2
    change _ = taperedDilatedEnergy S 1 (amplitude S (nativeCollarDecode S p))
    funext k c
    simp [taperedDilatedEnergy, dilatedEnergy]
  refine ⟨by rw [show E = fun p => ‖L p‖ ^ 2 from funext hEq]; exact L.contDiff.norm_sq ℝ, ?_⟩
  intro n p M hp
  let B := 2 * max 1 M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLin (m : ℕ) : ‖iteratedFDeriv ℝ m L p‖ ≤ B := by
    match m with
    | 0 =>
      rw [norm_iteratedFDeriv_zero]
      exact (hNorm p).trans (mul_le_mul_of_nonneg_left (hp.trans (le_max_right _ _)) (by norm_num))
    | 1 =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact hL.trans (le_mul_of_one_le_right (by norm_num) (le_max_left _ _))
    | m + 2 => rw [linear_iteratedFDeriv_high_zero L p (by omega)]; exact hB
  have hInner : E = fun p => innerSL ℝ (L p) (L p) := by
    funext p
    rw [hEq, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hInner]
  have hProduct := (innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (L.contDiff (n := (n : ℕ∞ω))) L.contDiff p le_rfl (norm_innerSL_le ℝ)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B ^ 2 := by
      refine hProduct.trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hLin i) (hLin (n - i))
        (ContinuousMultilinearMap.opNorm_nonneg _) hB) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ n * B ^ 2 := by
      rw [← Finset.sum_mul]
      exact congrArg (· * B ^ 2) (by exact_mod_cast Nat.sum_range_choose n)

theorem nativeCollar_numerator_jets {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (n : ℕ) (S : Stage s j) {lo hi H ε C M L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo)
    (F : Amp → ℝ) (hPhase : NativeCollarPhaseCover a n H ε C S D F)
    (hM : 2 ≤ M) (hH : 1 ≤ H) (p : NativeCollarEnergySpace S) (hp : ‖p‖ ≤ M)
    (i : Bool) (t : regularEnergyActivationDates a n i) (x : Space3) (hL : L⁻¹ ∈ Icc H⁻¹ H)
    (hNear : xNorm 6 (nativeCollarPrepared S D L x (nativeCollarDecode S p) -
      (a.ref i).evolution.y t) < ε) :
    let G (p : NativeCollarEnergySpace S) := F (amplitude S (nativeCollarDecode S p)) -
      regularEnergyNativeFree S (amplitude S (nativeCollarDecode S p))
    ContDiffAt ℝ 3 G p ∧
      ∀ m ≤ 3, ‖iteratedFDeriv ℝ m G p‖ ≤ nativeCollarNumeratorPrice D s j H C M m := by
  intro G
  obtain ⟨τ, ρ, f, _, hf, hpBall, hPrice, hF⟩ := hPhase i t L x hL _ hNear
  let c := coordinates 6 ((a.ref i).evolution.y τ)
  let η (q : NativeCollarEnergySpace S) := coordinates 6 (nativeCollarPrepared S D L x (nativeCollarDecode S q)) - c
  let B := nativeCollarActionBase D s j H M
  let I := η ⁻¹' ball 0 ρ
  obtain ⟨hη, hFirst, hSecond, hThird⟩ := nativeCollar_prepared_jets S D hlo hH hL hM x c
  have hI : IsOpen I := isOpen_ball.preimage hη.continuous
  have hpI : p ∈ I := hpBall
  have hη₃ : ContDiff ℝ 3 η := hη.of_le (by simp)
  have hMap : MapsTo η I (ball 0 ρ) := fun _ h => h
  have hComp := (hf.comp hη₃.contDiffOn hMap).contDiffAt (hI.mem_nhds hpI)
  let T : ℝ →L[ℝ] ℝ := L • ContinuousLinearMap.id ℝ ℝ
  have hLp := inv_pos.mp (compactScale_pos hH hL)
  have hLcap : L ≤ H := by simpa only [inv_inv] using (compactScale_inv hH hL).2
  have hT : ‖T‖ ≤ H := by
    rw [norm_smul, Real.norm_of_nonneg hLp.le]
    exact (mul_le_of_le_one_right hLp.le ContinuousLinearMap.norm_id_le).trans hLcap
  let A (q : NativeCollarEnergySpace S) := F (amplitude S (nativeCollarDecode S q))
  have hGerm : A =ᶠ[𝓝 p] T ∘ (f ∘ η) := (nativeCollarDecode S).continuous.continuousAt.eventually hF
  have hA : ContDiffAt ℝ 3 A p :=
    (T.contDiff.contDiffAt.comp p hComp).congr_of_eventuallyEq hGerm
  obtain ⟨hE, hEjet⟩ := nativeCollar_free_jets S
  have hE₃ := hE.of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)
  refine ⟨hA.sub hE₃.contDiffAt, fun m hm => ?_⟩
  have hηJet (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k η I p‖ ≤ B ^ k := by
    rw [iteratedFDerivWithin_of_isOpen k hI hpI]
    have hB : 1 ≤ B := le_max_left _ _
    have hBase : nativeCollarPreparationPrice D s j H M ≤ B := by
      have hn : 0 ≤ nativeCollarPreparationPrice D s j H M := by
        unfold nativeCollarPreparationPrice nativeCollarEnergyWeight
        positivity [fixedAnnulusRate_nonneg D 6, zero_le_one.trans hH, show 0 ≤ M by linarith]
      exact (le_mul_of_one_le_right hn (by linarith)).trans (le_max_right _ _)
    have hk₃ := hkm.trans hm
    interval_cases k
    · rw [norm_iteratedFDeriv_one, pow_one]
      exact (hFirst p hp).trans (le_max_right _ _)
    · exact (hSecond p).trans (hBase.trans (le_self_pow₀ hB (by norm_num)))
    · rw [hThird p]
      positivity
  have hFJet (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k f (ball 0 ρ) (η p)‖ ≤ C := by
    rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hpBall]
    exact hPrice k (hk.trans hm) _ hpBall
  have hChain := norm_iteratedFDerivWithin_comp_le hf hη₃.contDiffOn (n := m) (by exact_mod_cast hm)
    isOpen_ball.uniqueDiffOn hI.uniqueDiffOn hMap hpI hFJet hηJet
  rw [iteratedFDerivWithin_of_isOpen m hI hpI] at hChain
  change ‖iteratedFDeriv ℝ m (A - _) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hA.of_le (by exact_mod_cast hm)) ((hE₃.contDiffAt).of_le
    (by exact_mod_cast hm)), (hGerm.iteratedFDeriv ℝ m).eq_of_nhds]
  exact (norm_sub_le _ _).trans (add_le_add
    ((T.norm_iteratedFDeriv_comp_left hComp (by exact_mod_cast hm)).trans
      (mul_le_mul hT hChain (norm_nonneg _) (zero_le_one.trans hH))) (hEjet m p M hp))

end QG.Scalar.Fields
