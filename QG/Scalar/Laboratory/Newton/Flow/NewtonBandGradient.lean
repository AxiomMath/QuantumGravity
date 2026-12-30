import QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyTruncation
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassCut

/-! Low and high parts of the physical gradient of a finite band energy. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Fields Scattering Canonical Canonical.RadialDelay Geometry.Dirichlet
open Canonical.CellRegion Canonical.CellFrame
open private positionBump_abs_le_one edgeTaper_measurable edgePrimeTaper_measurable edgeTaper_zero
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialWeakPhasePair_left_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private abbrev E := ↥freeSpace

/-- The cutoff part of the physical gradient only depends on the free
energy and cutoff state. -/
theorem newton_band_gradient_low (N : ℕ) {F : E → ℝ} (hf : NewtonKernelPair F)
    {Φ : ℝ → E → ℝ} (split : ∀ z, F z = Φ (strongFree z) (newtonCut N z))
    {z w : E} (hMass : strongFree z = strongFree w) (hCut : newtonCut N z = newtonCut N w) :
    newtonCut N (newtonGradient F z) = newtonCut N (newtonGradient F w) := by
  have hEq : (fun v => F (z + newtonCut N v)) = fun v => F (w + newtonCut N v) := by
    funext v
    rw [split (z + newtonCut N v), split (w + newtonCut N v),
      newton_strongFree_add_cut_eq N v hMass hCut, map_add, map_add, hCut]
  have hShift (y : E) : HasFDerivAt (fun v => F (y + newtonCut N v))
      ((trialWeakPhasePair (newtonGradient F y)).comp (newtonCut N)) (0 : E) := by
    have hAt : HasFDerivAt F (trialWeakPhasePair (newtonGradient F y)) (y + newtonCut N 0) := by
      simpa only [map_zero, add_zero] using hf y
    exact hAt.comp 0 ((newtonCut N).hasFDerivAt.const_add y)
  have hz := hShift z
  rw [hEq] at hz
  apply trialWeakPhasePair_left_injective
  intro v
  simpa only [newtonCut_pair, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (hz.unique (hShift w)) v

/-- The gradient on the complementary band is a scalar multiple of
the state on that band, with coefficient the free-energy derivative. -/
theorem newton_band_gradient_high (N : ℕ) {F : E → ℝ} (hf : NewtonKernelPair F)
    {Φ : ℝ → E → ℝ} (split : ∀ z, F z = Φ (strongFree z) (newtonCut N z))
    (hΦ : ∀ x, Differentiable ℝ (fun e => Φ e x)) (z : E) :
    newtonGradient F z - newtonCut N (newtonGradient F z) =
      deriv (fun e => Φ e (newtonCut N z)) (strongFree z) • (z - newtonCut N z) := by
  let C := ContinuousLinearMap.id ℝ E - newtonCut N
  let A (v : E) := z + C v
  have hC (v : E) : C v = v - newtonCut N v := rfl
  have hA : HasFDerivAt A C (0 : E) := C.hasFDerivAt.const_add z
  have hA₀ : A 0 = z := by simp only [A, map_zero, add_zero]
  have hACut (v : E) : newtonCut N (A v) = newtonCut N z := by
    simp only [A, hC, map_add, map_sub, newtonCut_idem, sub_self, add_zero]
  have hEq : F ∘ A = (fun e => Φ e (newtonCut N z)) ∘ (strongFree ∘ A) := by
    funext v
    simp only [Function.comp_apply, split (A v), hACut]
  have hFree : HasFDerivAt strongFree (trialWeakPhasePair z) (A 0) := by
    simpa only [hA₀] using strongFree_hasFDerivAt z
  have hEnergy := hFree.comp 0 hA
  have hScalar := ((hΦ (newtonCut N z) (strongFree z)).hasDerivAt).comp_hasFDerivAt_of_eq
    0 hEnergy (by simp only [Function.comp_apply, hA₀])
  have hAt : HasFDerivAt F (trialWeakPhasePair (newtonGradient F z)) (A 0) := by
    simpa only [hA₀] using hf z
  have hF := hAt.comp 0 hA
  rw [hEq] at hF
  apply trialWeakPhasePair_left_injective
  intro v
  simpa only [ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, smul_eq_mul, hC, map_sub, map_smul, newtonCut_pair] using
    DFunLike.congr_fun (hF.unique hScalar) v

private theorem band_edge_continuous (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b ℓ : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ) ^ 18) (hℓ : 0 < ℓ) (q : ℝ) :
    Continuous (fun z => newtonPhysicalEdge c a hj hb hbj hℓ z q) := by
  by_cases hq : 1 ≤ q
  · let η (z : Space3) := trialPositionBump (ℓ⁻¹ • z)
    let θ (k : Space3) := trialThetaAtLowerEdge trialProfiles j q (omega c 1 k)
    let θ' (k : Space3) := trialPrimeThetaAtLowerEdge j q (omega c 1 k)
    let T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
    -- Absorb the window scale into the bump to use the center bounds at unit scale.
    let U : TrialEinsteinCenterOperators η θ θ' 1 (2 * bandScale j ^ 16 / c.length) :=
      { wave := T.wave
        localize := T.localize
        wave_apply := T.wave_apply
        localize_apply := by
          intro z y hy
          simpa only [η, inv_one, one_smul] using T.localize_apply z hy }
    have hη : ContDiff ℝ 2 η := (trialPositionBump_contDiff 2).comp (contDiff_id.const_smul _)
    have hηc : HasCompactSupport η := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (2 * ℓ))
      intro z hz
      apply mem_closedBall_zero_iff.mpr
      by_contra! hFar
      refine hz (trialPositionBump_zero ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ hℓ).mpr hFar.le
    have hη₀ : ∀ z, |η z| ≤ 1 := fun z => positionBump_abs_le_one _
    have hθ : Measurable θ := edgeTaper_measurable c trialProfiles j
    have hθ₁ (k : Space3) : θ k ∈ Set.Icc 0 1 :=
      trialThetaAtLowerEdge_range trialProfiles j q (omega c 1 k)
    have hθR := edgeTaper_zero c trialProfiles j hj hq
    have hθ' : Measurable θ' := edgePrimeTaper_measurable c j
    have hθ'₁ (k : Space3) : θ' k ∈ Set.Icc 0 1 :=
      trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
    have hMass : Continuous (trialEinsteinCenterMass T c (j ^ 4 - 2) (trialOrderedStageBeta a j)) :=
      newton_center_continuity c hη hηc hη₀ U le_rfl hθ hθ₁ hθR hθ' hθ'₁ _ _
    have hGram {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ M) :
        Continuous (newtonCenterGram T hw hW) :=
      newtonCenterGram_continuous U hw hW hη hηc hη₀ le_rfl hθ hθ₁ hθR hθ' hθ'₁
    let w (k : Space3) := trialReserveWeight j b (omega c 1 k)
    have hw : Measurable w :=
      (trialReserveWeight_measurable j b).comp trialOmega_continuous.measurable
    have hW (k : Space3) : |w k| ≤ b⁻¹ := by
      have h := trialReserveWeight_bound hj hb hbj (omega c 1 k)
      exact (abs_of_nonneg h.1).trans_le h.2
    simp only [newtonPhysicalEdge, dite_eq_left hq]
    exact hMass.prodMk
      ((hGram (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le)).prodMk
        (hGram hw hW))
  · simp only [newtonPhysicalEdge, dite_eq_right hq]
    exact continuous_const

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

private theorem band_middle_continuous (j : {j : ℕ // P.first ≤ j}) :
    Continuous (newtonPhysicalMiddle d P j) := by
  let edge := newtonPhysicalEdge c a (P.start.trans j.property) (P.lower j j.property)
    (P.upper j j.property) (P.widths j j.property)
  let copy (q : ℝ) (z : E) := newtonPlateauCopy c a j (P.words j).saturation (edge z q)
  have hCopy (q : ℝ) : Continuous (copy q) := by
    have hEdge : Continuous (fun z => edge z q) :=
      band_edge_continuous c a (P.start.trans j.property) (P.lower j j.property)
        (P.upper j j.property) (P.widths j j.property) q
    dsimp only [copy, newtonPlateauCopy]
    exact continuous_const.mul ((((P.words j).saturation.continuous.comp hEdge.fst).sub
      (continuous_const.mul hEdge.snd.fst)).sub hEdge.snd.snd)
  exact (hCopy 1).add (continuous_const.mul ((hCopy 1).sub (hCopy 2)))

/-- The finite band energy is differentiable in its scalar variable, and
the resulting derivative is continuous jointly in the scalar and phase. -/
theorem newton_band_energy_scalar {L : ℝ} (hL : 0 < L) (I : Finset ℕ) :
    (∀ z : E, Differentiable ℝ (fun e => newtonBandEnergy d P hL I e z)) ∧
      Continuous (fun p : ℝ × E => deriv (fun e => newtonBandEnergy d P hL I e p.2) p.1) := by
  let p (i : ℕ) (e : ℝ) := scale i / L * newtonMassCut c a (L / scale i * e)
  have hp (i : ℕ) : ContDiff ℝ 2 (p i) :=
    contDiff_const.mul
      ((newton_mass_cut_smooth c a 2).comp (contDiff_const.mul contDiff_id))
  let middle (i : ℕ) (hi : m ≤ i) (z : E) :=
    let j := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    newtonPhysicalMiddle d P j (D z)
  let row (i : ℕ) (e : ℝ) (z : E) := if hi : m ≤ i then p i e * middle i hi z else 0
  let rate (i : ℕ) (e : ℝ) (z : E) := if hi : m ≤ i then deriv (p i) e * middle i hi z else 0
  have hDeriv (e : ℝ) (z : E) : HasDerivAt (fun u => newtonBandEnergy d P hL I u z)
      (1 + ∑ i ∈ I, rate i e z) e := by
    have hRow (i : ℕ) : HasDerivAt (fun u => row i u z) (rate i e z) e := by
      by_cases hi : m ≤ i
      · simpa only [row, rate, dite_eq_left hi] using
          (((hp i).differentiable (by norm_num) e).hasDerivAt.mul_const (middle i hi z))
      · simpa only [row, rate, dite_eq_right hi] using hasDerivAt_const e (0 : ℝ)
    exact (hasDerivAt_id' e).add (HasDerivAt.fun_sum (u := I) fun i _ => hRow i)
  refine ⟨fun z e => (hDeriv e z).differentiableAt, ?_⟩
  have hRate (i : ℕ) : Continuous (fun q : ℝ × E => rate i q.1 q.2) := by
    by_cases hi : m ≤ i
    · let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i), (P.onset i hi).choose⟩
      let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
      have hc : Continuous (middle i hi) := (band_middle_continuous d P j).comp D.continuous
      simpa only [rate, dite_eq_left hi, Pi.mul_def, Function.comp_def] using
        (((hp i).continuous_deriv (by norm_num)).comp continuous_fst).mul (hc.comp continuous_snd)
    · simp only [rate, dite_eq_right hi]
      exact continuous_const
  exact ((continuous_const : Continuous (fun _ : ℝ × E => (1 : ℝ))).add
    (continuous_finsetSum I fun i _ => hRate i)).congr fun q => (hDeriv q.1 q.2).deriv.symm

/-- The scalar multiplying the high gradient is continuous for the
actual finite band energy at any cutoff. -/
theorem newton_band_gradient_scalar_continuous {L : ℝ} (hL : 0 < L) (I : Finset ℕ) (N : ℕ) :
    Continuous (fun z : E =>
      deriv (fun e => newtonBandEnergy d P hL I e (newtonCut N z)) (strongFree z)) := by
  have hFree : Continuous strongFree :=
    continuous_iff_continuousAt.mpr fun z => (strongFree_hasFDerivAt z).continuousAt
  have hInput : Continuous (fun z : E => (strongFree z, newtonCut N z)) :=
    hFree.prodMk (newtonCut N).continuous
  have hComp := (newton_band_energy_scalar d P hL I).2.comp hInput
  simpa only [Function.comp_def] using hComp

end QG.Scalar.Laboratory
