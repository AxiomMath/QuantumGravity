import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarPhaseThrough
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarNumerator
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

variable {s : Schedule} {j : ℕ}

private theorem nativeCollar_iterated_jet_zero_above_three
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y}
    (hThird : ∀ p, ‖iteratedFDeriv ℝ 3 f p‖ = 0) :
    ∀ m ≥ 3, ∀ p, ‖iteratedFDeriv ℝ m f p‖ = 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hThird
  | succ m hm ih =>
    intro p
    have hZero : iteratedFDeriv ℝ m f = 0 := by
      funext q
      exact norm_eq_zero.mp (ih q)
    have hConst : fderiv ℝ (fun _ : E => (0 : E [×m]→L[ℝ] Y)) p = 0 :=
      (hasFDerivAt_const (0 : E [×m]→L[ℝ] Y) p).fderiv
    have hJet : iteratedFDeriv ℝ (m + 1) f p = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      rw [iteratedFDeriv_succ_apply_left, hZero]
      change (fderiv ℝ (fun _ : E => (0 : E [×m]→L[ℝ] Y)) p) (v 0) _ = _
      rw [hConst, zero_apply]
      rfl
    rw [hJet, norm_zero]

/-- The compact phase chart supplies the entire finite jet envelope in the
native Fourier energy norm. The quadratic preparation costs only its first
two nonconstant derivatives. -/
theorem nativeCollar_numerator_jetsThrough (order : ℕ) {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (n : ℕ) (S : Stage s j) {lo hi H ε C M L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo)
    (F : Amp → ℝ) (hPhase : NativeCollarPhaseCoverThrough order a n H ε C S D F)
    (hM : 2 ≤ M) (hH : 1 ≤ H) (p : NativeCollarEnergySpace S) (hp : ‖p‖ ≤ M)
    (i : Bool) (t : regularEnergyActivationDates a n i) (x : Space3) (hL : L⁻¹ ∈ Icc H⁻¹ H)
    (hNear : xNorm 6 (nativeCollarPrepared S D L x (nativeCollarDecode S p) -
      (a.ref i).evolution.y t) < ε) :
    let G (p : NativeCollarEnergySpace S) := F (amplitude S (nativeCollarDecode S p)) -
      regularEnergyNativeFree S (amplitude S (nativeCollarDecode S p))
    ContDiffAt ℝ order G p ∧
      ∀ m ≤ order, ‖iteratedFDeriv ℝ m G p‖ ≤ nativeCollarNumeratorPrice D s j H C M m := by
  intro G
  obtain ⟨τ, ρ, f, _, hf, hpBall, hPrice, hF⟩ := hPhase i t L x hL _ hNear
  let c := coordinates 6 ((a.ref i).evolution.y τ)
  let η (q : NativeCollarEnergySpace S) := coordinates 6 (nativeCollarPrepared S D L x (nativeCollarDecode S q)) - c
  let B := nativeCollarActionBase D s j H M
  let I := η ⁻¹' ball 0 ρ
  obtain ⟨hη, hFirst, hSecond, hThird⟩ := nativeCollar_prepared_jets S D hlo hH hL hM x c
  have hI : IsOpen I := isOpen_ball.preimage hη.continuous
  have hpI : p ∈ I := hpBall
  have hηOrder : ContDiff ℝ order η := hη.of_le (by simp)
  have hMap : MapsTo η I (ball 0 ρ) := fun _ h => h
  have hComp := (hf.comp hηOrder.contDiffOn hMap).contDiffAt (hI.mem_nhds hpI)
  let T : ℝ →L[ℝ] ℝ := L • ContinuousLinearMap.id ℝ ℝ
  have hLp := inv_pos.mp (compactScale_pos hH hL)
  have hLcap : L ≤ H := by simpa only [inv_inv] using (compactScale_inv hH hL).2
  have hT : ‖T‖ ≤ H := by
    rw [norm_smul, Real.norm_of_nonneg hLp.le]
    exact (mul_le_of_le_one_right hLp.le ContinuousLinearMap.norm_id_le).trans hLcap
  let A (q : NativeCollarEnergySpace S) := F (amplitude S (nativeCollarDecode S q))
  have hGerm : A =ᶠ[𝓝 p] T ∘ (f ∘ η) := (nativeCollarDecode S).continuous.continuousAt.eventually hF
  have hA : ContDiffAt ℝ order A p :=
    (T.contDiff.contDiffAt.comp p hComp).congr_of_eventuallyEq hGerm
  obtain ⟨hE, hEjet⟩ := nativeCollar_free_jets S
  have hEOrder := hE.of_le (show (order : ℕ∞ω) ≤ ∞ by simp)
  refine ⟨hA.sub hEOrder.contDiffAt, fun m hm => ?_⟩
  have hηJet (k : ℕ) (hk : 1 ≤ k) (_hkm : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k η I p‖ ≤ B ^ k := by
    rw [iteratedFDerivWithin_of_isOpen k hI hpI]
    have hB : 1 ≤ B := le_max_left _ _
    have hBase : nativeCollarPreparationPrice D s j H M ≤ B := by
      have hn : 0 ≤ nativeCollarPreparationPrice D s j H M := by
        unfold nativeCollarPreparationPrice nativeCollarEnergyWeight
        positivity [fixedAnnulusRate_nonneg D 6, zero_le_one.trans hH, show 0 ≤ M by linarith]
      exact (le_mul_of_one_le_right hn (by linarith)).trans (le_max_right _ _)
    by_cases hk₁ : k = 1
    · subst k
      rw [norm_iteratedFDeriv_one, pow_one]
      exact (hFirst p hp).trans (le_max_right _ _)
    by_cases hk₂ : k = 2
    · subst k
      exact (hSecond p).trans (hBase.trans (le_self_pow₀ hB (by norm_num)))
    rw [nativeCollar_iterated_jet_zero_above_three hThird k (by omega) p]
    positivity
  have hFJet (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k f (ball 0 ρ) (η p)‖ ≤ C := by
    rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hpBall]
    exact hPrice k (hk.trans hm) _ hpBall
  have hChain := norm_iteratedFDerivWithin_comp_le hf hηOrder.contDiffOn (n := m) (by exact_mod_cast hm)
    isOpen_ball.uniqueDiffOn hI.uniqueDiffOn hMap hpI hFJet hηJet
  rw [iteratedFDerivWithin_of_isOpen m hI hpI] at hChain
  change ‖iteratedFDeriv ℝ m (A - _) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hA.of_le (by exact_mod_cast hm)) ((hEOrder.contDiffAt).of_le
    (by exact_mod_cast hm)), (hGerm.iteratedFDeriv ℝ m).eq_of_nhds]
  exact (norm_sub_le _ _).trans (add_le_add
    ((T.norm_iteratedFDeriv_comp_left hComp (by exact_mod_cast hm)).trans
      (mul_le_mul hT hChain (norm_nonneg _) (zero_le_one.trans hH))) (hEjet m p M hp))

end QG.Scalar.Fields
