import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCoordinateJets

/-! The affine exterior slab used by the signed physical energy. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge

/-- The same reduced carrier on the preimage of its open time slab. -/
theorem carrierExteriorZoom_slab {c : Constants} {F : Development} {I : Set ℝ}
    {n : ℕ∞ω} {r : ℝ} (hr : r ≠ 0) (x : Space3) {ε : ℝ}
    (hg : ∀ i j, ContDiffOn ℝ n (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3)))
    (hφ : ContDiffOn ℝ n F.2 (I ×ˢ (univ : Set Space3)))
    (hSym : ∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm)
    (hGauge : ∀ p : Four, p.1 ∈ I → waveGauge F.1 p)
    (hEq : ∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p)
    (hSmall : ∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) :
    let Z := carrierExteriorZoom F r x
    let J := (fun t : ℝ => r * t) ⁻¹' I
    let O := J ×ˢ (univ : Set Space3)
    (∀ i j, ContDiffOn ℝ n (fun p => Z.1 p i j) O) ∧
    ContDiffOn ℝ n Z.2 O ∧
    (∀ p ∈ O, (Z.1 p).IsSymm) ∧
    (∀ p ∈ O, waveGauge Z.1 p) ∧
    (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) ∧
    (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) := by
  intro Z J O
  let m (p : Four) : Four := (0,x) + r • p
  have hTime (p : Four) (hp : p ∈ O) : (m p).1 ∈ I := by
    have ht : r * p.1 ∈ I := hp.1
    simpa [m] using ht
  have hMap : MapsTo m O (I ×ˢ (univ : Set Space3)) := fun p hp => ⟨hTime p hp,mem_univ _⟩
  have hm : ContDiff ℝ n m := by
    exact contDiff_const.add (contDiff_id.const_smul r)
  exact ⟨fun i j => (hg i j).comp hm.contDiffOn hMap,hφ.comp hm.contDiffOn hMap,
    fun p hp => hSym (m p) (hTime p hp),
    fun p hp => waveGauge_carrierExteriorZoom F r x p (hGauge (m p) (hTime p hp)),
    fun p hp => reducedEinsteinScalar_carrierExteriorZoom hr x p (hEq (m p) (hTime p hp)),
    fun p hp => by
      convert hSmall (m p) (hTime p hp) using 2
      funext j
      cases j <;> rfl⟩

/-- Pull all ordered coordinate derivatives through the same affine chart. -/
theorem exteriorD4Word_carrierExteriorZoom (F : Development) {r : ℝ} (hr : r ≠ 0)
    (x y : Space3) (t : ℝ) (j : ReducedComponent) (L : List Index) :
    exteriorD4Word L (carrierField (carrierExteriorZoom F r x) j) (t,y) =
      r ^ L.length * exteriorD4Word L (carrierField F j) (r*t,x+r • y) := by
  have hF : carrierField (carrierExteriorZoom F r x) j =
      fun p => carrierField F j ((0,x) + r • p) := by cases j <;> rfl
  rw [hF, exteriorD4Word_affine _ hr]
  rw [show (0,x) + r • ((t,y) : Four) = (r*t,x+r • y) by ext <;> simp]

/-- The common sign interval in exterior time lies inside the same physical slab. -/
theorem carrierExteriorZoom_signed_interval {I : Set ℝ} {r : ℝ} (hr : 0 < r)
    {τ t : ℝ} (hI : Icc (min τ t) (max τ t) ⊆ I) :
    Icc (min (τ/r) (t/r)) (max (τ/r) (t/r)) ⊆ (fun s : ℝ => r*s) ⁻¹' I := by
  intro s hs
  change r*s ∈ I
  apply hI
  have hMin : min (τ/r) (t/r) = min τ t / r := by
    rcases le_total τ t with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hr.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hr.le)]
  have hMax : max (τ/r) (t/r) = max τ t / r := by
    rcases le_total τ t with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hr.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hr.le)]
  rw [mem_Icc,hMin,hMax] at hs
  exact ⟨by simpa [mul_comm r] using (div_le_iff₀ hr).mp hs.1,
    by simpa [mul_comm r] using (le_div_iff₀ hr).mp hs.2⟩

/-- A fixed physical ball has comparable radii at the centre and throughout the ball. -/
theorem carrierExterior_radius_le_of_mem_closedBall {x y : Space3} {R : ℝ}
    (hR : 0 ≤ R) (hy : y ∈ Metric.closedBall (0 : Space3) R) :
    1 + ‖x‖ ≤ (1 + R) * (1 + ‖x + y‖) := by
  have hy' : ‖y‖ ≤ R := by simpa using hy
  have hx : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by
    simpa using norm_sub_le (x+y) y
  nlinarith only [hx,hy',mul_nonneg hR (norm_nonneg (x+y))]

/-- The physical weight is at least half the zoom radius on the rescaled half-ball. -/
theorem carrierExterior_radius_le_zoom (x y : Space3) (hy : ‖y‖ ≤ (1/2 : ℝ)) :
    (1 + ‖x‖) / 2 ≤ 1 + ‖x + (1 + ‖x‖) • y‖ := by
  have h := norm_sub_le (x + (1 + ‖x‖) • y) ((1 + ‖x‖) • y)
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1 + ‖x‖)]

end QG.Scalar.Geometry.AuxiliaryPrice
