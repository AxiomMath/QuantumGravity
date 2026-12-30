import QG.Scalar.Geometry.Radial.Evolution.RadialAnnularPhaseReading
import QG.Scalar.Geometry.Flow.ScaleInterpolation

/-! The physical difference on the original buffered launch and the
fixed-date annular readout from its quadratic linearization error. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem weighted_pair_adjacent (m : ℕ) (y : Amp) :
    pairAmp (xWeight (m+1) y) (xWeight (m+1) y) =
      pairAmp (xWeight m y) (xWeight (m+2) y) := by
  apply integral_congr_ae
  refine .of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, show m+2 = (m+1)+1 from rfl, pow_succ, Complex.ofReal_mul]
  ring

/-- Adjacent-order interpolation in the original physical Fourier energy
norm has constant one. -/
theorem radial_forward_xNorm_adjacent (m : ℕ) {y : Amp} (hy : SmoothEnergy y) :
    xNorm (m+1) y ^ 2 ≤ xNorm m y * xNorm (m+2) y := by
  have h := (Complex.abs_re_le_norm _).trans (pair_bound (hy m) (hy (m+2)))
  rw [← weighted_pair_adjacent, pair_norm_sq (hy (m+1)), ← Complex.ofReal_pow,
    Complex.ofReal_re, abs_of_nonneg (sq_nonneg _)] at h
  exact h

/-- The actual fixed-launch nonlinear increment from the radial centre.
Signed time zero is at the entrance date `a`. -/
def radialForwardDifference (A : Canonical.BH.Continuation g J)
    (a : ℝ) (b : Amp) (z s : ℝ) : Amp :=
  A.flow a (a+s) (ray (A.y a) b z) - A.y (a+s)

/-- On every compact signed interval the literal launch has a common
smooth slab and an order-six buffer. Its signed initial increment is the
original entrance direction in the physical a.e. class. -/
theorem radial_forward_buffered_difference (A : Canonical.BH.Continuation g J)
    (a T : ℝ) (hT : 0 ≤ T) {b : Amp} (hb : SmoothEnergy (toEnergy units b)) :
    ∃ ρ > (0 : ℝ), ∃ I : Set ℝ, IsOpen I ∧ OrdConnected I ∧ Icc (a-T) (a+T) ⊆ I ∧
      (∀ s ∈ I, radialForwardDifference A a b 0 (s-a) =ᵐ[volume] 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℝ),
        slab I A.y ρ (fun s => A.flow a s (ray (A.y a) b z)) A.solve ∧
        radialForwardDifference A a b z 0 =ᵐ[volume] z • toEnergy units b ∧
        ∀ s ∈ Icc (-T) T, SmoothEnergy (radialForwardDifference A a b z s) ∧
          xNorm 6 (radialForwardDifference A a b z s) < ρ := by
  let K := Icc (a-T) (a+T)
  have ha : a ∈ K := ⟨sub_le_self _ hT, le_add_of_nonneg_right hT⟩
  obtain ⟨I, hI, hOrd, hKI, _, _, _, ρ, hρ, ε, hε, _, _, _, _, hMove⟩ :=
    A.moves K isCompact_Icc
  obtain ⟨hCentre, _, _, hLaunch, _⟩ := hMove a ha
  refine ⟨ρ, hρ, I, hI, hOrd, hKI, ?_, ?_⟩
  · intro s hs
    unfold radialForwardDifference
    rw [show a + (s-a) = s by ring]
    simpa only [ray, zero_smul, add_zero, sub_self] using
      (hCentre s hs).sub (EventuallyEq.rfl (f := A.y s))
  · have hCont : Continuous (fun z : ℝ => |z| * xNorm 6 (toEnergy units b)) :=
      continuous_abs.mul continuous_const
    filter_upwards [hCont.continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 (toEnergy units b) < ε by simpa using hε)] with z hz
    have hAdmissible : admissible (A.y a) ε (ray (A.y a) b z) := by
      refine ⟨fun m => x_add ((A.lift a).2.1 m) (x_smul z (hb m)), ?_⟩
      simpa only [ray, add_sub_cancel_left, xNorm_smul z (hb 6)] using hz
    obtain ⟨hInitial, hSlab⟩ := hLaunch _ hAdmissible
    refine ⟨hSlab, ?_, fun s hs => ?_⟩
    · simpa only [radialForwardDifference, add_zero, ray, add_sub_cancel_left] using
        hInitial.sub (EventuallyEq.rfl (f := A.y a))
    · have hsI : a+s ∈ I := hKI ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hY := (hSlab.2 (a+s) hsI).1
      exact ⟨fun m => x_sub (hY.1 m) ((A.lift (a+s)).2.1 m), hY.2⟩

set_option maxHeartbeats 1200000 in
/-- A quadratic order-three comparison at the actual endpoint gives its
completed energy derivative in the literal entrance parameter. -/
theorem radial_forward_phase_derivative_of_quadratic_error
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b w : Amp}
    (hb : SmoothEnergy (toEnergy units b)) (hw : SmoothEnergy w)
    {C : ℝ} (_hC : 0 ≤ C)
    (hError : ∀ᶠ z in 𝓝[≠] (0 : ℝ),
      xNorm 3 (radialForwardDifference A a b z (d-a) - z • w) ≤ C * |z| ^ 2) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 w) 0 := by
  let T := |d-a|
  have hT : 0 ≤ T := abs_nonneg _
  have hd := abs_le.mp (show |d-a| ≤ T from le_rfl)
  obtain ⟨ρ, _, I, _, _, hI, hCentre, hBuffered⟩ :=
    radial_forward_buffered_difference A a T hT hb
  have hdI : d ∈ I := hI ⟨by linarith [hd.1], by linarith [hd.2]⟩
  let f (z : ℝ) := A.flow a d (ray (A.y a) b z)
  have h0 : f 0 =ᵐ[volume] A.y d := by
    have h := hCentre d hdI
    rw [radialForwardDifference, show a + (d-a) = d by ring] at h
    exact h.mono fun k hk => sub_eq_zero.mp hk
  have hf : ∀ᶠ z in 𝓝 (0 : ℝ), SmoothEnergy (f z) :=
    hBuffered.mono fun z hz => ((hz.1.2 d hdI).1).1
  have hCoord : coordinates 3 (f 0) = coordinates 3 (A.y d) :=
    SmallBranch.coordinates_congr (hf.self_of_nhds 3) ((A.lift d).2.1 3) h0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  change Tendsto (fun z : ℝ => z⁻¹ • (coordinates 3 (f (0 + z)) - coordinates 3 (f 0)))
    (𝓝[≠] 0) (𝓝 (coordinates 3 w))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hSmall : Tendsto (fun z : ℝ => C * |z|) (𝓝[≠] 0) (𝓝 0) := by
    have hCont : Continuous (fun z : ℝ => C * |z|) := continuous_const.mul continuous_abs
    have h := hCont.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact (by simpa only [abs_zero, mul_zero] using h :
      Tendsto (fun z : ℝ => C * |z|) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hSmall
  have hNonzero : ∀ᶠ z in 𝓝[≠] (0 : ℝ), z ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hError, nhdsWithin_le_nhds hf, hNonzero] with z hE hF hz
  let e := f z - A.y d - z • w
  have he : X 3 e := x_sub (x_sub (hF 3) ((A.lift d).2.1 3)) (x_smul z (hw 3))
  have hE' : xNorm 3 e ≤ C * |z| ^ 2 := by
    simpa only [radialForwardDifference, show a + (d-a) = d by ring, e, f] using hE
  have hEq : coordinates 3 (z⁻¹ • e) =
      z⁻¹ • (coordinates 3 (f z) - coordinates 3 (f 0)) - coordinates 3 w := by
    rw [coordinates_smul _ he, show e = (f z - A.y d) - z • w from rfl,
      coordinates_sub (x_sub (hF 3) ((A.lift d).2.1 3)) (x_smul z (hw 3)),
      coordinates_sub (hF 3) ((A.lift d).2.1 3), coordinates_smul z (hw 3),
      smul_sub, smul_smul, inv_mul_cancel₀ hz, one_smul, hCoord]
  rw [zero_add, dist_eq_norm, ← hEq]
  refine (coordinates_norm_le_xNorm (x_smul _ he)).trans ?_
  rw [xNorm_smul _ he, abs_inv]
  calc
    _ ≤ |z|⁻¹ * (C * |z| ^ 2) := mul_le_mul_of_nonneg_left hE' (inv_nonneg.mpr (abs_nonneg _))
    _ = C * |z| := by field_simp [abs_ne_zero.mpr hz]

/-- A quadratic energy comparison yields the derivative of each original
annular reading at the exact signed endpoint. -/
theorem radial_forward_annular_of_quadratic_error
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b v : Amp}
    (hb : Annular b) (hv : SmoothEnergy (toEnergy units v)) {C : ℝ} (hC : 0 ≤ C)
    (hError : ∀ᶠ z in 𝓝[≠] (0 : ℝ),
      xNorm 3 (radialForwardDifference A a b z (d-a) - z • toEnergy units v) ≤ C * |z| ^ 2) :
    ∀ c, Annular c → HasDerivAt
      (fun z => ell units c (A.flow a d (ray (A.y a) b z))) (2 * (pairAmp v c).im) 0 :=
  radial_installed_forward_annular_of_phase_derivative A a d hb hv 3
    (radial_forward_phase_derivative_of_quadratic_error A a d (annular_toEnergy_smooth hb) hv hC hError)

end QG.Scalar.Geometry.Dirichlet
