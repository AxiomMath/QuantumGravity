import QG.Scalar.Fields.Peierls.WaitAngularInverse
import QG.Scalar.Fields.Peierls.WaitAngularFourierLinear
import QG.Scalar.Fields.Peierls.WaitMixedBoundaryFourier
import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The exact homogeneous Fourier coordinates of free label tangents. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1200000
open private boundaryConfig boundaryMomentum from QG.Scalar.Fields.Peierls.WaitBoundaryFourier
open private fibrePair positionSpectrum_screen momentumSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm
open private weightedSpectrum_ae spectralMultiplier_ae positionWeight_bound velocityWeight_bound
  from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem freeSpectrum_memLp_two {y : Amp} (hy : X 2 y) {w : Space3 → ℂ}
    (hw : Measurable (energyFourierWeight 2 w))
    (hb : ∀ k, ‖energyFourierWeight 2 w k‖ ≤ 1) (s : ℝ) (i : Component) :
    MemLp (fun k => w k * (y k i + s • realMate y k i)) 2 volume :=
  (Lp.memLp _).ae_eq ((spectralMultiplier_ae hw hb (fourierSlot s i (coordinates 2 y))).trans
    (weightedSpectrum_ae hy s i))

private theorem positionGradientFourier {y : Amp} (hy : SmoothEnergy y) (i : Component) (j : Axis)
    (hm : MemLp (partialD (position y i) j) 2 volume) :
    slotFourier _ hm =ᵐ[volume] fun k => Complex.I * (k j : ℂ) * boundaryPositionSpectrum y k i := by
  let w := spatialWeight [j] positionFourierWeight
  let S (k : Space3) := w k * (y k i + (1 : ℝ) • realMate y k i)
  obtain ⟨hW,hf⟩ := positionDerivative_spectrum (a := [j]) (m := 3) (by simp) hy i
  have h₁ : Integrable S := spectrum_integrable (hy 3) hW 1 i
  have h₂ : MemLp S 2 volume := freeSpectrum_memLp_two (hy 2)
    (by
      unfold w energyFourierWeight
      simp only [spatialWeight, List.foldr_cons, List.foldr_nil]
      unfold derivWeight positionFourierWeight ScalarModel.bracket
      fun_prop)
    (by exact positionWeight_bound (a := [j]) (by simp) (by simp))
    1 i
  have hR : (fun k => conj (S (-k))) =ᵐ[volume] S := .of_forall fun k => by
    simp [S, w, spatialWeight, derivWeight, positionFourierWeight, realMate, map_mul, add_comm]
  change partialD (position y i) j = inverseReal S at hf
  refine (Filter.EventuallyEq.of_eq (slotFourier_congr hm (hf ▸ hm) hf)).trans ?_
  apply (angularFourierL2_inverseReal h₁ h₂ hR (hf ▸ hm)).trans
  exact .of_forall fun k => by
    simp [S,w,spatialWeight,derivWeight,positionFourierWeight,boundaryPositionSpectrum,div_eq_mul_inv]
    ring

private theorem velocityFourier {y : Amp} (hy : SmoothEnergy y) (i : Component)
    (hm : MemLp (velocity y i) 2 volume) :
    slotFourier _ hm =ᵐ[volume] fun k => boundaryMomentumSpectrum y k i := by
  let w := velocityFourierWeight
  let S (k : Space3) := w k * (y k i + (-1 : ℝ) • realMate y k i)
  obtain ⟨hW,hf⟩ := velocityDerivative_spectrum (a := []) (m := 2) (by simp) hy i
  have h₁ : Integrable S := spectrum_integrable (hy 2) hW (-1) i
  have h₂ : MemLp S 2 volume := freeSpectrum_memLp_two (hy 2)
    (by unfold w energyFourierWeight velocityFourierWeight ScalarModel.bracket; fun_prop)
    (by exact velocityWeight_bound (a := []) (by simp)) (-1) i
  have hR : (fun k => conj (S (-k))) =ᵐ[volume] S := .of_forall fun k => by
    simp [S,w,velocityFourierWeight,realMate,map_mul]
    ring
  change velocity y i = inverseReal S at hf
  refine (Filter.EventuallyEq.of_eq (slotFourier_congr hm (hf ▸ hm) hf)).trans ?_
  apply (angularFourierL2_inverseReal h₁ h₂ hR (hf ▸ hm)).trans
  exact .of_forall fun k => by simp [S,w,velocityFourierWeight,boundaryMomentumSpectrum,div_eq_mul_inv]; ring

private def configurationScale (c : Constants) : Component → ℝ
  | .inl _ => c.kappa
  | .inr _ => 1

private def freeChartDirection (c : Constants) (v : Amp) (x : Space3) : Direction :=
  ⟨Matrix.of fun i j => c.kappa * position v (tt i j) x,
    Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x, position v sc x, velocity v sc x⟩

private theorem freeChartConfig (c : Constants) (v : Amp) (a : Component) :
    boundaryConfig (freeChartDirection c v) a = configurationScale c a • position v a := by
  rcases a with ⟨i,j⟩ | ⟨⟨⟩⟩
  · rfl
  · exact (one_smul ℝ _).symm

private theorem freeChartMomentum (c : Constants) (v : Amp) (a : Component) :
    boundaryMomentum (freeChartDirection c v) a = (configurationScale c a)⁻¹ • velocity v a := by
  rcases a with ⟨i,j⟩ | ⟨⟨⟩⟩
  · rfl
  · simp only [configurationScale, inv_one, one_smul]
    rfl

private theorem slotFourier_scale {f : Function3} (h : MemLp f 2 volume) (r : ℝ) :
    slotFourier _ (h.const_smul r) =ᵐ[volume] fun k => r • slotFourier _ h k := by
  have he : (h.const_smul r).toLp (r • f) = r • h.toLp f := by
    apply Lp.ext
    filter_upwards [(h.const_smul r).coeFn_toLp, h.coeFn_toLp, Lp.coeFn_smul r (h.toLp f)] with x ha hb hc
    rw [ha, hc, Pi.smul_apply, Pi.smul_apply, hb]
  unfold slotFourier
  rw [he,map_smul]
  exact Lp.coeFn_smul _ _

private theorem freeChart_homogeneousBoundarySpectrum (c : Constants) {v : Amp} (hv : SmoothEnergy v) :
    HomogeneousBoundarySpectrum (freeChartDirection c v)
      (boundaryMetricSpectrum c (boundaryPositionSpectrum v) 0)
      (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) 0) := by
  let hg (a : Component) (j : Axis) : MemLp (partialD (position v a) j) 2 volume :=
    (positionDerivative_l2_xNorm_two [j] (by simp) (by simp) hv a).1
  let hp (a : Component) : MemLp (velocity v a) 2 volume :=
    (velocityDerivative_l2_xNorm_two [] (by simp) hv a).1
  have hG (a : Component) (j : Axis) :
      partialD (boundaryConfig (freeChartDirection c v) a) j =
        configurationScale c a • partialD (position v a) j := by
    rw [freeChartConfig]
    exact partialD_scale _ _ _
  have hP (a : Component) := freeChartMomentum c v a
  refine ⟨fun a n => ?_, fun a => ?_,
    fun a j => (hG a j).symm ▸ (hg a j).const_smul _,
    fun a => (hP a).symm ▸ (hp a).const_smul _, ?_, ?_⟩
  · rw [freeChartConfig]
    change ContDiff ℝ (n : ℕ) (fun x => configurationScale c a • position v a x)
    exact (position_smooth_order hv a n).const_smul _
  · rw [freeChartConfig]
    exact (position_memLp_six hv a).const_smul _
  · intro a j
    refine (Filter.EventuallyEq.of_eq (slotFourier_congr _ _ (hG a j))).trans
      ((slotFourier_scale (hg a j) _).trans ?_)
    filter_upwards [positionGradientFourier hv a j (hg a j)] with k hk
    rw [hk, Complex.real_smul]
    rcases a with ⟨i,l⟩ | ⟨⟨⟩⟩
    · change (c.kappa : ℂ) * _ = Complex.I * (k j : ℂ) *
        ((c.kappa : ℂ) * boundaryPositionSpectrum v k (tt i l) + 0 * kr i l)
      simp only [tt]
      ring
    · simp [configurationScale, boundaryMetricSpectrum, sc]
  · intro a
    refine (Filter.EventuallyEq.of_eq (slotFourier_congr _ _ (hP a))).trans
      ((slotFourier_scale (hp a) _).trans ?_)
    filter_upwards [velocityFourier hv a (hp a)] with k hk
    rw [hk, Complex.real_smul]
    rcases a with ⟨i,j⟩ | ⟨⟨⟩⟩ <;>
      simp [configurationScale,boundaryADMMomentumSpectrum,boundaryLongitudinalSpectrum,tt,sc]

/-- A free label and a spatially restored ADM direction have the
physical symplectic pairing after removal of the spatial cutoff. -/
theorem cutoffCanonicalForm_freeChart {c : Constants} {v w : Amp}
    (hv : AmpCore c v) (hw : AmpCore c w)
    {Z : Space3 → Direction} (hZ : CanonicalDirectionL2 Z)
    (hZ₀ : ∀ a, MemLp (fun k => ‖k‖⁻¹ • canonicalMomentumFourier hZ k a) 2 volume)
    {a : Space3 → ℂ} {Y : Axis → Space3 → ℂ}
    (hq : canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum w) a)
    (hp : canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum w) Y) :
    Tendsto (fun n => ∫ x, sobolevCutoff n x * pairing (freeChartDirection c v x) (Z x)) atTop
      (𝓝 (sourceSymplectic c (ampLp (toAmp c v)) (ampLp (toAmp c w)))) := by
  have hL := cutoffCanonicalForm_of_mixedFourier (freeChart_homogeneousBoundarySpectrum c hv.1) hZ hZ₀
  have he : spectralBoundaryForm (boundaryMetricSpectrum c (boundaryPositionSpectrum v) 0)
      (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) 0)
      (canonicalConfigFourier hZ) (canonicalMomentumFourier hZ) =
      spectralBoundaryForm (boundaryMetricSpectrum c (boundaryPositionSpectrum v) 0)
        (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) 0)
        (boundaryMetricSpectrum c (boundaryPositionSpectrum w) a)
        (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum w) Y) := by
    unfold spectralBoundaryForm
    congr 1
    apply integral_congr_ae
    filter_upwards [hq,hp] with k h₁ h₂
    rw [h₁,h₂]
  rw [he, spectralBoundaryForm_lifts c (positionSpectrum_screen (amplitude_norm_of_X (hv.1 2)).1)
    (momentumSpectrum_screen (amplitude_norm_of_X (hv.1 2)).1) (positionSpectrum_screen (amplitude_norm_of_X (hw.1 2)).1)
    (momentumSpectrum_screen (amplitude_norm_of_X (hw.1 2)).1), (spectralBoundaryForm_free c hv.2 hw.2).2] at hL
  rw [sourceSymplectic_apply, ampLp_inner hv.2 hw.2]
  exact hL

end QG.Scalar.Fields
