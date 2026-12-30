import QG.Scalar.Dynamics.Einstein.MovingFrames.AnnularSlope
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleResidual
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

/-! From the comoving Taylor estimate on each incident ball to the
slope and residual bounds on the closed incident cap. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_residual_add from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false

/-- The quadratic fit determines the physical slope on each incident
annulus. The first and divided second bounds sum at their own orders. -/
theorem response_comoving_annuli {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks)
    (D : ℝ → x.H.E → x.H.E) {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hD : SlopeAt w s L (D L))
    (hFit : ∀ R : ℝ, 1 ≤ R → R ≤ L → ∀ v : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, r ≤ 2*R) →
      ∃ d, ‖d‖ ≤ C*R*‖v‖ ∧ ∀ b : ℝ, |b| * L ≤ 1 →
        ‖quantumResponse w s L b v - quantumResponse w s L 0 v - b • d‖ ≤
          C*b^2*L*R^(3/2 : ℝ)*‖v‖) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ∀ v : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ L^(9/10 : ℝ)) →
      (∀ y, Graph (x.F.energy.power 1) v y →
        ‖D L v‖ ≤ annularLoss (L^(9/10 : ℝ))*C*‖y‖) ∧
      (∀ b : ℝ, b ≠ 0 → |b| * L ≤ 1 → ∀ y, Graph (x.F.energy.power (3/2)) v y →
        ‖Canonical.residual w e s D L b v‖ ≤
          annularLoss (L^(9/10 : ℝ))*(C+‖k‖)*L*‖y‖) := by
  intro k
  let E := x.F.energy
  let cap := L^(9/10 : ℝ)
  let dom := (E.power (23/15 : ℝ)).domain
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hLp := zero_lt_one.trans_le hL
  have hCap : 1 ≤ cap := Real.one_le_rpow hL (by norm_num)
  have hCapL : cap ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (9/10 : ℝ) ≤ 1)
  have hDom (u : x.H.E) (hu : ∀ᵐ r ∂E.law u, r ≤ cap) : u ∈ dom := by
    obtain ⟨y, hy, _⟩ := positivePower_of_upper_support E hE
      (by norm_num : (0 : ℝ) ≤ 23/15) (zero_le_one.trans hCap) hu
    exact hy.choose
  have hNear : ∀ᶠ b in 𝓝 (0 : ℝ), |b| * L ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.mpr hLp)] with b hb
    have h : |b| < 1 / L := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hb
    exact (le_div_iff₀ hLp).mp h.le
  have hTaylor (R : ℝ) (hR : 1 ≤ R) (hRc : R ≤ cap) (u : x.H.E) (hu : u ∈ dom)
      (hUpper : ∀ᵐ r ∂E.law u, r ≤ 2*R) :
      ‖D L u‖ ≤ C*R*‖u‖ ∧ ∀ b : ℝ, |b| * L ≤ 1 →
        ‖quantumResponse w s L b u - quantumResponse w s L 0 u - b • D L u‖ ≤
          C*b^2*L*R^(3/2 : ℝ)*‖u‖ := by
    let O (b : ℝ) := quantumResponse w s L b u
    obtain ⟨d, hd, hFit⟩ := hFit R hR (hRc.trans hCapL) u hUpper
    have hDeriv : HasDerivAt O d 0 := by
      have hBig : (fun b : ℝ => O b - O 0 - b • d) =O[𝓝 (0 : ℝ)] (fun b => b^2) := by
        refine Asymptotics.IsBigO.of_bound (C*L*R^(3/2 : ℝ)*‖u‖) ?_
        filter_upwards [hNear] with b hb
        rw [Real.norm_of_nonneg (sq_nonneg b)]
        exact (hFit b hb).trans_eq (by ring)
      have hLittle := hBig.trans_isLittleO (by
        simpa only [pow_one] using
          (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)))
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simpa only [zero_add] using hLittle
    have hdEq : d = D L u := hDeriv.unique (hD u hu)
    exact ⟨hdEq ▸ hd, hdEq ▸ hFit⟩
  intro v hv
  constructor
  · intro y hy
    apply response_slope_annuli w s (D L) hL hC hD ?_ hv hy
    intro R hR hRc u hu
    exact (hTaylor R hR hRc u (hDom u (hu.mono fun _ hr => hr.2.2))
      (hu.mono fun _ hr => hr.2.1)).1
  intro b hb hSmall y hy
  let P (u : x.H.E) (a : ℝ) : Prop :=
    u ∈ dom ∧ ‖Canonical.residual w e s D L b u‖ ≤ a
  have hMono (u : x.H.E) : Monotone (P u) :=
    fun _ _ hle hu => ⟨hu.1, hu.2.trans hle⟩
  have hAdd (u v : x.H.E) (a z : ℝ) (hu : P u a) (hv : P v z) :
      P (u + v) (a + z) := by
    refine ⟨dom.add_mem hu.1 hv.1, ?_⟩
    rw [response_residual_add w e s D hD hu.1 hv.1]
    exact (norm_add_le _ _).trans (add_le_add hu.2 hv.2)
  have hBand (R : ℝ) (hR : 1 ≤ R) (hRc : R ≤ cap) (u : x.H.E)
      (hu : ∀ᵐ r ∂E.law u, r ∈ (Set.univ : Set ℝ) ∧ R ≤ 1+r ∧ r ≤ 2*R ∧ r ≤ cap) :
      P u (((C+‖k‖)*L)*R^(3/2 : ℝ)*‖u‖) := by
    have huD := hDom u (hu.mono fun _ hr => hr.2.2.2)
    refine ⟨huD, ?_⟩
    let O (t : ℝ) := quantumResponse w s L t u
    have hRem := (hTaylor R hR hRc u huD (hu.mono fun _ hr => hr.2.2.1)).2 b hSmall
    have h₂ : 0 < b^2 := sq_pos_of_ne_zero hb
    have hQuantum : ‖(b^2)⁻¹ • (O b - O 0 - b • D L u)‖ ≤ C*L*R^(3/2 : ℝ)*‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h₂.le)]
      calc
        _ ≤ (b^2)⁻¹ * (C*b^2*L*R^(3/2 : ℝ)*‖u‖) := mul_le_mul_of_nonneg_left hRem (by positivity)
        _ = _ := by
          rw [show (b^2)⁻¹ * (C*b^2*L*R^(3/2 : ℝ)*‖u‖) =
            ((b^2)⁻¹ * b^2) * (C*L*R^(3/2 : ℝ)*‖u‖) by ring, inv_mul_cancel₀ h₂.ne', one_mul]
    have hProduct : 1 ≤ L*R^(3/2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hR (by norm_num))
    change ‖(b^2)⁻¹ • (O b - O 0 - b • D L u) - k • u‖ ≤ _
    calc
      _ ≤ C*L*R^(3/2 : ℝ)*‖u‖ + ‖k‖*‖u‖ :=
        (norm_sub_le _ _).trans (add_le_add hQuantum (by rw [norm_smul]))
      _ ≤ C*L*R^(3/2 : ℝ)*‖u‖ + (‖k‖*(L*R^(3/2 : ℝ)))*‖u‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (norm_nonneg _) hProduct) (norm_nonneg _))
      _ = _ := by ring
  have hPrice : 0 ≤ (C+‖k‖)*L := mul_nonneg (add_nonneg hC (norm_nonneg _)) hLp.le
  have hSum := response_annular_order E hE (p := 3/2) (by norm_num) hPrice hCap
    Set.univ P hMono hAdd hBand (hv.mono fun r hr => ⟨Set.mem_univ r, hr⟩) hy
  exact hSum.2.trans_eq (by ring)

end QG.Scalar.Fields
