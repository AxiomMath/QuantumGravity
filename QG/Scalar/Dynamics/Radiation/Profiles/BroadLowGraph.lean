import QG.Scalar.Dynamics.Radiation.Profiles.BroadContractionPrice
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadLowCenter
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadScalar
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLowRate

/-! The terms with a centre insertion at low frequency. The centre needs
the inverse half power only. The linear Stone estimate is on the velocity. -/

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


open private broad_scalar_graph from QG.Scalar.Dynamics.Radiation.Profiles.BroadSandwich

/-- One consequence of the extra-weight estimate in the moving frame. -/
def BroadInfrared (L : ℝ) (f : Amp) : Prop :=
  let g := weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f
  Amplitude g ∧ normAmp g ≤ L^(1/2:ℝ)

/-- The scalar, velocity and quadratic at radii where both profiles are one. -/
def BroadLowRow (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (i : ℕ)
    (hL : 1 ≤ L) (hf : Amplitude f) (T : Module.End ℂ EnergyCore) : Prop :=
  ∃ G Q, BroadContractions C w i hL hf G Q ∧
    T = broadContracted L (newtonCubicScalar C w i L f/L^2) (newtonCubicLine c L G) Q

theorem broad_low_row (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (hL : 1 ≤ L) {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    ∃ T, BroadLowRow C w i hL hf T := by
  obtain ⟨G,Q,h⟩ := broad_contractions C w i hL hy hf
  exact ⟨_,G,Q,h,rfl⟩

private theorem broad_low_graph_bound {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E)
    (W Q : Module.End ℂ (movingEnergyCore E)) {m : ℕ} {L α a b d : ℝ}
    (hL : 0 < L) (hα : |α| ≤ a) (hb : 0 ≤ b)
    (hl : movingCoreBound (e.conj W) m (m+2) b)
    (hq : movingCoreBound (e.conj Q) m (m+3) d) :
    movingCoreBound (e.conj (broadContracted L (α/L^2) W Q)) m (m+3) (a+L*b+d) := by
  let A := e.conjAlgEquiv ℂ
  have hl' := movingCoreBound_smul (L:ℂ) (movingCoreBound_mono_input hE
    (by omega : m+2 ≤ m+3) hb hl)
  rw [Complex.norm_real,Real.norm_of_nonneg hL.le] at hl'
  change movingCoreBound (A _) _ _ _
  rw [broadContracted,mul_div_cancel₀ _ (pow_ne_zero _ hL.ne'),map_add,map_add,
    map_smul,map_one,map_smul]
  exact movingCoreBound_add (movingCoreBound_add
    (broad_scalar_graph hE (by omega) hα) hl') hq

/-- Uniform graph bound including the undivided powers of the scale.
The exponent in s remains summable at zero frequency. -/
theorem broad_low_graph (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) {R : ℝ} (hR : 1 ≤ R), R ≤ l →
      ∀ j, l ≤ idealColourCutRadius w j →
      ∀ {y : Amp}, SmoothEnergy y → ∀ hf : Amplitude (toAmp c y), BroadInfrared l (toAmp c y) →
      ∀ {T}, BroadLowRow C w j hl hf T →
        movingCoreBound ((broadCoreScale c hR).conj T) m (m+3)
          (l^7*idealColourCutRadius w j^(-3/8:ℝ)) := by
  obtain ⟨A,hA,scalar⟩ := broad_scalar_local C w
  obtain ⟨B,hB,velocity⟩ := broad_velocity_weight C w
  obtain ⟨K,hK,linear⟩ := broad_velocity_stone c
  obtain ⟨J,hJ,quad⟩ := broad_quadratic_scale C w
  filter_upwards [broad_low_rate w m A B (J m) (K m) hA hB (hJ m) (hK m)] with l price
  intro hl R hR hScale j hs y hy hf extra T hT
  obtain ⟨U,V,hUV,rfl⟩ := hT
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_lt_one.trans_le hR
  have hRatio : 1 ≤ l/R := (one_le_div hR₀).mpr hScale
  have hs' : l/R ≤ idealColourCutRadius w j := (div_le_self hl₀.le hR).trans hs
  obtain ⟨G,T,hG,hT,hStep⟩ := linear (velocity hl j 0 hf).1
    (fun k => (velocity hl j k hf).2.1)
  obtain ⟨Q,hQ,hBound⟩ := quad hl hR hRatio j hs' hf (broad_cubic_soft c hl hy hf)
  obtain ⟨rfl,rfl⟩ := BroadContractions.unique hUV (T' := T) (Q' := Q) ⟨G,hG,hT,hQ⟩
  have hE := (completedSectors.energyScale c.quantum).nonnegative
  have hd := (broad_center_low w j hl₀ hf extra.1).trans
    (mul_le_mul_of_nonneg_left extra.2 (by positivity))
  have h₁ := (velocity hl j m hf).2.2
  have hLin := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (hK m)) hl₀.le) (Real.rpow_nonneg hR₀.le (1/2))
  have hPos := (mul_nonneg (div_nonneg (mul_nonneg (hK m) (Real.sqrt_nonneg _)) hl₀.le)
    (Real.rpow_nonneg hR₀.le _)).trans hLin
  exact movingCoreBound_mono (price hR hScale j hs (Real.sqrt_nonneg _) hd)
    (broad_low_graph_bound hE (broadCoreScale c hR) _ _ hl₀ (scalar hl j hf) hPos
      (movingCoreBound_mono hLin (hStep hl hR m)) (hBound m))

end QG.Scalar.Dynamics.Radiation
