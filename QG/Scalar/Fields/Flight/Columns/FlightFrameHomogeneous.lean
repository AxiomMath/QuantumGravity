import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumJet

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate



def FlightFrameHomogeneous (d : ℝ) (a : Space3 → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ k : Space3, k ≠ 0 → a (r • k) = (r^d : ℝ) • a k

theorem FlightFrameHomogeneous.momentumJet {d : ℝ} {a : Space3 → ℂ}
    (h : FlightFrameHomogeneous d a) (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (j : ℕ) (v : Fin j → Axis) :
    FlightFrameHomogeneous (d-j) (flightFrameMomentumJet a j v) := by
  intro r hr k hk
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  let s : Set Space3 := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  have hLk : L k ∈ s := smul_ne_zero hr.ne' hk
  have hSmoothAt (x : Space3) (hx : x ∈ s) : ContDiffAt ℝ (j : ℕ∞ω) a x :=
    ((ha x hx).contDiffAt (hs.mem_nhds hx)).of_le (by simp)
  have hChain := L.iteratedFDerivWithin_comp_right ha hs.uniqueDiffOn
    (hs.preimage L.continuous).uniqueDiffOn (x := k) hLk (i := j) (by simp)
  have hEq : a ∘ L =ᶠ[nhds k] fun x => (r ^ d : ℝ) • a x :=
    (eventually_ne_nhds hk).mono fun x hx => h r hr x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hs.preimage L.continuous).uniqueDiffOn
      ((hSmoothAt (L k) hLk).comp k L.contDiff.contDiffAt) (show k ∈ L ⁻¹' s from hLk),
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hSmoothAt (L k) hLk) hLk,
    (hEq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply' (hSmoothAt k hk)] at hChain
  let w (i : Fin j) := axis (v i)
  have hScaled : r ^ j • iteratedFDeriv ℝ j a (r • k) w =
      (r ^ d : ℝ) • iteratedFDeriv ℝ j a k w := by
    calc
      _ = ((iteratedFDeriv ℝ j a (L k)).compContinuousLinearMap (fun _ => L)) w := by
        symm
        simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L, smul_apply,
          ContinuousLinearMap.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ j a (L k)).map_smul_univ (fun _ => r) w
      _ = _ := DFunLike.congr_fun hChain.symm w
  have hJet : iteratedFDeriv ℝ j a (r • k) w =
      (r ^ (d - (j : ℝ)) : ℝ) • iteratedFDeriv ℝ j a k w := by
    rw [Real.rpow_sub hr, Real.rpow_natCast]
    calc
      _ = (r ^ j)⁻¹ • (r ^ j • iteratedFDeriv ℝ j a (r • k) w) :=
        (inv_smul_smul₀ (pow_ne_zero _ hr.ne') _).symm
      _ = _ := by rw [hScaled, smul_smul, div_eq_mul_inv, mul_comm]
  change (-Complex.I)^j * ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a (r • k) w) =
    (r ^ (d - (j : ℝ)) : ℝ) • ((-Complex.I)^j * ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a k w))
  rw [hJet]
  simp only [Complex.real_smul]
  ring

theorem flight_frame_jet_smooth {a : Space3 → ℂ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (j : ℕ) (v : Fin j → Axis) :
    ContDiffOn ℝ ∞ (flightFrameMomentumJet a j v) {0}ᶜ := by
  have hs : IsOpen ({0}ᶜ : Set Space3) := isOpen_compl_singleton
  have hDerivative : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j a) {0}ᶜ := by
    intro k hk
    have hAt := (ha k hk).contDiffAt (hs.mem_nhds hk)
    exact (hAt.iteratedFDeriv_right (m := ∞) (by simp)).contDiffWithinAt
  let evaluate := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space3) ℂ
    (fun i => axis (v i))
  have hEvaluate : ContDiffOn ℝ ∞ (fun k => iteratedFDeriv ℝ j a k (fun i => axis (v i))) {0}ᶜ :=
    evaluate.contDiff.comp_contDiffOn hDerivative
  unfold flightFrameMomentumJet
  exact (contDiffOn_const (c := (-Complex.I)^j)).mul
    (hEvaluate.const_smul (j.factorial : ℝ)⁻¹)

end QG.Scalar.Fields
