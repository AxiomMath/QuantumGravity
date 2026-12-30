import QG.Scalar.Dynamics.Radiation.SoftModes.BroadKernelDirection
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadKernelGraph

/-! The displacement derivative of a quadratic contact in the comoving frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {l : ℝ} {f x z : Amp}

/-- Symmetry of the imaginary pairing is unaffected by the dilation. -/
theorem broad_kernel_direction_symmetry (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (hl : 1 ≤ l) (hf : Amplitude f) (hx : Amplitude x) (hz : Amplitude z) :
    (pairAmp z (broadKernelDirection C w i hl hf hx)).im =
      (pairAmp x (broadKernelDirection C w i hl hf hz)).im := by
  have h := zero_lt_one.trans_le hl
  obtain ⟨_,_,hB⟩ := newton_cubic_bands C w
  have hs := broad_kernel_symmetric completedSectors c (hB i).2.1
    (dilate_valid h (line_valid hf l)) (dilate_valid h hx) (dilate_valid h hz)
  unfold broadKernelDirection
  rw [← dilate_pair h z, ← dilate_pair h x, dilate_inverse h, dilate_inverse h]
  simp only [← Complex.coe_smul,pair_smul_right,Complex.mul_im,Complex.ofReal_im,zero_mul,
    add_zero,hs]

private theorem broad_direction_soft (c : Constants) (hl : 1 ≤ l) (hx : Amplitude x)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) x)) :
    Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l x)) := by
  have h := zero_lt_one.trans_le hl
  have hw' (m : ℕ) : Amplitude (weightAmp (labelWeight m) (l⁻¹ • x)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hw m) _
  have hX := (newton_cubic_scale completedSectors c hl (line_valid hx l⁻¹) hw').2.1
  rwa [smul_inv_smul₀ h.ne'] at hX

/-- The coefficient of the Hamiltonian uses the first variation of the
laboratory velocity, including both equal slots. -/
theorem BroadKernel.hessian {i : ℕ} {hl : 1 ≤ l} {p : Amp} {hf : Amplitude (toAmp c p)}
    {Q : EndJ} (hQ : BroadKernel C w i hl hf Q) (hp : SmoothEnergy p)
    (hx : Amplitude x) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) x))
    (hwg : ∀ m, Amplitude (weightAmp (labelWeight m) (broadKernelDirection C w i hl hf hx))) :
    BroadHessian c x (broadKernelDirection C w i hl hf hx) Q := by
  let S := completedSectors
  have h := zero_lt_one.trans_le hl
  let hX := dilate_valid h (line_valid hf l)
  let hU := dilate_valid h hx
  let B := newtonCubicBlock C w i
  let g := (-2*c.hbar) • idealColourVelocityPolar S c B hX hU
  have hg : Amplitude g := line_valid (idealColourVelocityPolar_amplitude S c B hX hU) _
  obtain ⟨T,hT⟩ := broad_joint_line c (dilate_valid (inv_pos.mpr h) hg) hwg
  refine ⟨T,hT,?_⟩
  intro D hD
  obtain ⟨G,hG,hLine⟩ := hT.action
  obtain ⟨F,hF⟩ := ordinaryStone_exists S hg
  obtain ⟨_,_,hBand⟩ := newton_cubic_bands C w
  obtain ⟨hGraph,hSelf,hSymbol,_⟩ := hBand i
  have hW := broad_cubic_soft c hl hp hf
  have hV := broad_direction_soft c hl hx hw
  let U := S.scaling l
  let Z := newtonCubicScaled c hl ∘ newtonJointToFree S c
  let P := idealColourQuadratic S c (newtonCubicShell C w i) hX hW
  have hP (v : CoreJ) : U (Q v).1 = P (Z v) := by
    rw [hQ,newton_cubic_quadratic_eq C w i hl hf hW]
    exact U.apply_symm_apply _
  have hDU (v : completedHilbert.E) : U (S.displacement x v) =
      S.displacement (dilate l x) (U v) := S.scaling_displacement h hx v
  have hPair : pairAmp x (broadKernelDirection C w i hl hf hx) = pairAmp (dilate l x) g := by
    rw [← dilate_pair h x]
    exact congrArg (pairAmp (dilate l x)) (dilate_inverse h g)
  apply LinearMap.ext
  intro v
  have hZ : (Z (D v)).1 = S.displacement (dilate l x) (Z v).1 := by
    change U (D v).1 = S.displacement (dilate l x) (U v.1)
    rw [hD,hDU]
  have hK := idealColourQuadratic_graphBound S c _ hX hW hGraph
  obtain ⟨a,hA,hDrift⟩ := broad_kernel_graph S c hK
    (F := idealColourQuadraticSymbol S B (dilate l (l • toAmp c p)))
    (fun ha hb => idealColourQuadratic_symbol S c _ hX hW hSymbol ha hb)
    hU hV hg (fun ha hb => broad_kernel_symbol S c hSelf hX hU ha hb)
    hF (Z v) (Z (D v)) hZ
  have he : a = U (T v).1 :=
    graphUnique hA (newton_cubic_stone_scale S h hg hF hG (hLine v))
  apply Subtype.ext
  apply U.injective
  change U (Q (D v)).1 = U (D _).1
  rw [hP,hDrift,he,hD,hDU,hPair]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul,hP,← Complex.coe_smul]
  rfl

end QG.Scalar.Dynamics.Radiation
