import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Geometry.Flow.EnergyCoercive

/-! The signed port velocity measures the stationary energy Hessian.
The two constants precede the choice of prior, scale and frame. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem stationInverseVelocity_skew (F : EinsteinFlow c) (y : Amp) (R : ℝ → Tangent)
    (t : ℝ) {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f))
    (hy : inBall F.gradient.radius (F.flow y t)) :
    let q := coordinates 2 (toEnergy c f)
    2 * (pairAmp ((R t).inverse f) (stationInverseVelocity F y R t f)).im =
      c.hbar⁻¹ * fderiv ℝ (fderiv ℝ F.base.e) (coordinates 2 (F.flow y t)) q q := by
  let v := toEnergy c f
  let Q := toAmp c (vectorField (F.gradient.linearization (F.flow y t) v))
  have hQ : Amplitude Q := amplitude_velocity c (F.gradient.linearization_X _ _)
  have he : toAmp c v =ᵐ[volume] f := QG.Scalar.Fields.toAmp_toEnergy c f
  dsimp only
  rw [F.gradient.hessian_eq hy (hs 2) (hs 2)]
  change 2 * (pairAmp ((R t).inverse f) (-(R t).inverse Q)).im = _
  rw [← neg_one_smul ℝ ((R t).inverse Q), pairRealRight, Complex.im_ofReal_mul, neg_one_mul,
    stationInverse_pair (R t) hf (mapValid (R t).continuous.2 hQ),
    realFrame_pair_congr he.symm ((R t).onto Q hQ).1]
  unfold Q
  rw [toAmp_pair_vectorField_im]
  unfold v
  ring

private theorem stationHessian_constants (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.gradient.radius ∧ ∃ A > 0,
    ∀ y, SmoothEnergy y → xNorm 6 y < d → ∀ v, SmoothEnergy v →
      normAmp v ^ 2 ≤ fderiv ℝ (fderiv ℝ F.base.e) (coordinates 2 y)
        (coordinates 2 v) (coordinates 2 v) ∧
      normAmp (toAmp c (vectorField (F.gradient.linearization y v))) ^ 2 ≤
        A * (normAmp v * xNorm 1 v) := by
  obtain ⟨r₀,hr₀,hg,hco⟩ := F.gradient.hessian_coercive
  obtain ⟨r,hr,_,hb⟩ := pilotHessian_orderOne F.gradient
  obtain ⟨A,hA,h⟩ := hb r hr.le
  have hq := c.quantum
  refine ⟨min r₀ r,lt_min hr₀ hr,(min_le_left ..).trans hg,c.hbar⁻¹*(4*A^2),
    by positivity,fun y hy hsize v hv => ?_⟩
  have hy₂ := (lower_X (show 2 ≤ 6 by decide) (hy 6)).2.trans_lt hsize
  have hy₃ := (lower_X (show 3 ≤ 6 by decide) (hy 6)).2.trans (hsize.le.trans (min_le_right ..))
  have h₀ : inBall r₀ y := ⟨hy 2,hy₂.trans_le (min_le_left ..)⟩
  have h₁ : inBall r y := ⟨hy 2,hy₂.trans_le (min_le_right ..)⟩
  obtain ⟨hV,hW⟩ := h h₁ hy hy₃ hv
  refine ⟨(hco y h₀ v (hv 2)).1,(pilotHamiltonianVelocity_sq (c := c)
    (F.gradient.linearization_X _ _)).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hV hW (xNorm_nonneg _ _)
    (mul_nonneg hA.le (Real.sqrt_nonneg _))) (inv_nonneg.mpr hq.le)).trans_eq (by ring)

theorem stationPrior_growth (hF : QG.Scalar.Integration.PilotBounds F e S) {z : Label} {T t δ : ℝ}
    (hReg : Canonical.Regular e [(z,T)]) (ht : t ∈ Icc 0 T)
    (hδ : 0 < δ) (hs : xNorm 6 (energyData c z) ≤ δ) :
    SmoothEnergy (F.flow (energyData c z) t) ∧
      xNorm 6 (F.flow (energyData c z) t) ≤ F.growth * δ := by
  obtain ⟨hz,u,hu,hsize,hT⟩ :=
    QG.Scalar.Fields.regular_restart e hReg (i := 0) (by simp)
  simp only [Canonical.restart, List.take_zero, Canonical.follow, List.foldl_nil,
    List.getElem?_cons_zero, Option.getD_some, zero_add, waitTime,
    abs_of_nonneg (ht.1.trans ht.2)] at hz hsize hT
  have hv : min u δ ∈ Ioc (0:ℝ) F.size :=
    ⟨lt_min hu.1 hδ,(min_le_left ..).trans (hu.2.trans hF.size)⟩
  have h := F.dynamics hz (le_min hsize hs) hv
  have ht' : |t| ≤ F.time / min u δ := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (hT.trans ((div_le_div_of_nonneg_right hF.time hu.1.le).trans
      (div_le_div_of_nonneg_left F.sizes.2.1.le hv.1 (min_le_left ..))))
  have hg := zero_le_one.trans (F.bound_ge_one.trans F.sizes.2.2.1)
  exact ⟨(h.1.2 _ (abs_le.mp ht')).2.1,(h.2.2 t ht').1.trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) hg)⟩

/-- Quantities needed at the reference member of each battery. The
energy norm and the first moment are those of the fixed held column. -/
theorem stationHessian_bounds (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
      ∀ t ∈ Icc 0 P.time, ∀ f, Amplitude f → SmoothEnergy (toEnergy c f) →
        let y := energyData c (P.z θ.val)
        let R := fun s => S [(P.z θ.val,s)]
        let v := stationInverseVelocity F y R t f
        let q := toEnergy c f
        c.hbar⁻¹ * normAmp q ^ 2 ≤ 2 * (pairAmp ((R t).inverse f) v).im ∧
          normAmp v ^ 2 ≤ M * (normAmp q * xNorm 1 q) := by
  obtain ⟨d,hd,hdG,A,hA,h⟩ := stationHessian_constants F
  obtain ⟨B,hB,htan⟩ := stationPrior_transport hF
  have hB₀ := zero_lt_one.trans_le hB
  have hg := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let δ := (d/2)/F.growth
  have hδ : 0 < δ := div_pos (half_pos hd) hg
  refine ⟨δ,hδ,B^2*A,by positivity,?_⟩
  intro χ b H P θ hs t ht f hf hf' y R v q
  obtain ⟨hy,hsize⟩ := stationPrior_growth hF (stationPrior_regular θ) ht hδ hs
  have hsmall : xNorm 6 (F.flow y t) < d := by
    rw [show F.growth * δ = d/2 by unfold δ; field_simp] at hsize
    exact hsize.trans_lt (half_lt_self hd)
  have hbase : inBall F.gradient.radius (F.flow y t) :=
    ⟨hy 2,((lower_X (show 2 ≤ 6 by decide) (hy 6)).2.trans_lt hsmall).trans_le hdG⟩
  obtain ⟨hpos,hub⟩ := h _ hy hsmall q hf'
  constructor
  · rw [show v = stationInverseVelocity F y R t f from rfl,
      stationInverseVelocity_skew F y R t hf hf' hbase]
    exact mul_le_mul_of_nonneg_left hpos (inv_nonneg.mpr c.quantum.le)
  let Q := toAmp c (vectorField (F.gradient.linearization (F.flow y t) q))
  have hQ : Amplitude Q := amplitude_velocity c (F.gradient.linearization_X _ _)
  have hn : normAmp v ≤ B * normAmp Q := by
    have hv := mapValid (R t).continuous.2 hQ
    change normAmp (-(R t).inverse Q) ≤ _
    rw [← ampLp_norm (amplitude_neg hv), ampLp_neg hv, norm_neg, ampLp_norm hv]
    exact (((htan θ).1 t ht).1.2 Q hQ).2
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hub (sq_nonneg _)

end QG.Scalar.Measurements.Stations
