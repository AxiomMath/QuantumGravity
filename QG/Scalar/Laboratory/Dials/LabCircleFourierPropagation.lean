import QG.Scalar.Laboratory.Dials.LabCircleComparison
import QG.Scalar.Laboratory.Dials.LabCirclePotentialRows

/-! Uniform physical clock propagation on the closed dated interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing ContinuousLinearMap
open ScalarModel.Lab (Ordinary Means Step Frequency)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

open private labCircle_rescale_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircleComparison

local instance labPropagationPositivePeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

theorem labDialProjection_contract {r : ℕ} (B : DialBank x r) : ‖B.Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have hQ : B.Q (B.Q v) = B.Q v := DFunLike.congr_fun B.finite.2.1 v
  have h : ‖B.Q v‖ ^ 2 ≤ ‖v‖ * ‖B.Q v‖ := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right,
      B.finite.1.adjoint_eq, hQ]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hz : ‖B.Q v‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    simpa only [pow_two] using h

/-- Integrate the original residual at the chosen cutoff. Both Haar
projection bounds are tested on every intermediate date. -/
theorem labCircle_liftPacket_of_stock {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (s : Preset) {v : ℝ → x.H.E} (hv : Continuous v)
    {r : ℕ} {η : ℝ}
    (hFourier : ∀ z : Icc (-S) (4*S), let f := labCircleProfileLp P hS hv z
      ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f - f‖ ≤ η) :
    ∀ (B : DialBank x r) (d : Op x.H)
      (_hd : blockClock B C d s) (hD : IsSelfAdjoint d),
      (∀ z : Icc (-S) (4*S), let f := labCircleProfileLp P hS hv z; ‖f - B.Q.compLp f‖ ≤ η) →
      ∀ (a b : ℝ), -S ≤ a → b ≤ 4*S → a ≤ b →
        let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
        ‖u b - faceClippedUnitary ((-S⁻¹ : ℝ) • d)
          (labCircle_rescale_selfAdjoint hD _) (b-a) (u a)‖ ≤
            8 * ‖labCirclePotentialMap C‖ * η * (b-a) / (S * C.weight r) := by
  intro B d hd hD hStock a b ha hb hab
  dsimp only
  apply (labCircle_liftPacket_compare P hS B s hd hD hv ha hb hab).trans
  let K := (4 / C.weight r) * ‖labCirclePotentialMap C‖
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (by norm_num) hd.2.1.le) (norm_nonneg _)
  let e (z : ℝ) := ∑ k, B.V s k (labCircleColumnError P B.Q z v k)
  have hR (z : ℝ) (hz : z ∈ Ι a b) : ‖‖e z‖‖ ≤ K * (η+η) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [uIoc_of_le hab] at hz
    let u : Icc (-S) (4*S) := ⟨z, ha.trans hz.1.le, hz.2.trans hb⟩
    exact (labCircleColumnError_le P hS hv u B (labDialProjection_contract B) s hd.2.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hStock u) (by rw [norm_sub_rev]; exact hFourier u)) hK)
  have hint : (∫ z in a..b, ‖e z‖) ≤ K * (η+η) * (b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hR
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h)
  change S⁻¹ * (∫ z in a..b, ‖e z‖) ≤ _
  calc
    _ ≤ S⁻¹ * (K * (η+η) * (b-a)) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hS.le)
    _ = _ := by dsimp [K]; field_simp; ring

/-- With one sufficiently large Fourier cutoff on the reached profile,
every finite installed stock with the stated Haar L² approximation gives
a uniform comparison for every pair of dates in the active interval. -/
theorem labCircle_liftPacket_eventually_of_stock {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (s : Preset) {v : ℝ → x.H.E} (hv : Continuous v)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ (B : DialBank x r) (d : Op x.H)
      (_hd : blockClock B C d s) (hD : IsSelfAdjoint d),
      (∀ z : Icc (-S) (4*S), let f := labCircleProfileLp P hS hv z; ‖f - B.Q.compLp f‖ ≤ η) →
      ∀ (a b : ℝ), -S ≤ a → b ≤ 4*S → a ≤ b →
        let u (z : ℝ) := liftPacket B C s z (fun θ => P.U θ z (v θ))
        ‖u b - faceClippedUnitary ((-S⁻¹ : ℝ) • d)
          (labCircle_rescale_selfAdjoint hD _) (b-a) (u a)‖ ≤
            8 * ‖labCirclePotentialMap C‖ * η * (b-a) / (S * C.weight r) := by
  filter_upwards [labCircleProfile_fourier_eventually P hS hv hη] with r hr B d hd hD hStock a b ha hb hab

  exact labCircle_liftPacket_of_stock P hS s hv (fun z => (hr z).le)
    B d hd hD hStock a b ha hb hab

end QG.Scalar.Laboratory
