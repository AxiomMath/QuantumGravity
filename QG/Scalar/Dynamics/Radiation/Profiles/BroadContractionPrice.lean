import QG.Scalar.Dynamics.Radiation.Profiles.BroadContractions
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadCoefficients
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadPositive

/-! Prices of the chosen contractions after changing the incident energy radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

theorem BroadContractions.unique {T Q T' Q' : Module.End ℂ EnergyCore}
    (h : BroadContractions C w i hL hf T Q)
    (h' : BroadContractions C w i hL hf T' Q') : T = T' ∧ Q = Q' := by
  obtain ⟨G,hG,hT,hQ⟩ := h
  obtain ⟨G',hG',hT',hQ'⟩ := h'
  refine ⟨?_,LinearMap.ext fun v => Subtype.ext ((hQ v).trans (hQ' v).symm)⟩
  apply LinearMap.ext
  intro v
  exact Subtype.ext (graphUnique (hT v) ((hG.2 _ _).mp ((hG'.2 _ _).mpr (hT' v))))

theorem broad_contraction_prices (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (m : ℕ) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R),
      1 ≤ L/R → ∀ i, L/R ≤ idealColourCutRadius w i →
      idealColourCutRadius w i ≤ L^(102/100:ℝ) →
      ∀ {y : Amp}, SmoothEnergy y → xNorm (m+1) y ≤ M → ∀ hf : Amplitude (toAmp c y),
      normAmp (toAmp c y) ≤ L^(1/20000:ℝ) → ∀ {U V}, BroadContractions C w i hL hf U V →
        let κ := L^(11/1000:ℝ)*R^(1/2:ℝ)
        let B := L^(1/1000:ℝ)
        let E := (broadCoreScale c hR).conjAlgEquiv ℂ
        |newtonCubicScalar C w i L (toAmp c y)/L^2| ≤ B ∧
          movingCoreBound ((κ:ℂ)⁻¹ • E (newtonCubicLine c L U)) m (m+2) B ∧
          movingCoreBound (((κ:ℂ)⁻¹)^2 • E V) m (m+3) B := by
  obtain ⟨K,hK,linear⟩ := broad_velocity_stone c
  obtain ⟨J,hJ,quad⟩ := broad_quadratic_scale C w
  obtain ⟨_,_,velocity⟩ := broad_velocity_weight C w
  filter_upwards [broad_positive_price c (m+1) M,
    broad_coefficient_price C w m (K m) (J m) (hK m) (hJ m)] with L positive price
  intro R hL hR hRatio i hs hs' y hy hM hf hSize U V A κ B E
  obtain ⟨hw,hn⟩ := positive hy hM hf hSize
  obtain ⟨hScalar,hLin,hQuad⟩ := price hL hR i hs hs' hf hw hn
  obtain ⟨G,T,hG,hT,hStep⟩ := linear (velocity hL i 0 hf).1
    (fun j => (velocity hL i j hf).2.1)
  obtain ⟨Q,hQ,hBound⟩ := quad hL hR hRatio i hs hf (broad_cubic_soft c hL hy hf)
  obtain ⟨hTe,hQe⟩ := BroadContractions.unique (T := T) (Q := Q) ⟨G,hG,hT,hQ⟩ A
  rw [hTe] at hStep
  rw [hQe] at hBound
  have hκ : 0 < κ := by
    dsimp only [κ]
    positivity [zero_lt_one.trans_le hL, zero_lt_one.trans_le hR]
  refine ⟨hScalar,?_,?_⟩
  · refine movingCoreBound_mono ?_ (movingCoreBound_smul (κ:ℂ)⁻¹
      (movingCoreBound_mono hLin (hStep hL hR m)))
    change ‖(κ:ℂ)⁻¹‖ * (κ*B) ≤ B
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hκ.le,inv_mul_cancel_left₀ hκ.ne']
  · refine movingCoreBound_mono ?_ (movingCoreBound_smul (((κ:ℂ)⁻¹)^2)
      (movingCoreBound_mono hQuad (hBound m)))
    change ‖((κ:ℂ)⁻¹)^2‖ * (κ^2*B) ≤ B
    rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hκ.le,inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ hκ.ne')]

end QG.Scalar.Dynamics.Radiation
