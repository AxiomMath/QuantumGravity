import QG.Scalar.Fields.Newton.Cubic.NewtonCubicQuadratic
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPureCap
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocity
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicScalar

/-! The four columns of the unmasked shell with common constants before the dilation and
the active set. `sp:II:dy:pure-cost`. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

/-- The pure term has an inverse scale in the joint graphs, even without
a finite count restriction on its input. -/
theorem newton_cubic_pure_core :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
        let S := completedSectors
        let J := S.jointEnergy c.hbar 1
        ∃ T : Module.End ℂ (movingEnergyCore J),
          (∀ v, (T v).val = (S.scaling L).symm (newtonCubicShell C w i
            (newtonCubicScaled c hL (newtonJointToFree S c v)))) ∧
          ∀ m, movingCoreBound T m (m+5) (K m/L) := by
  obtain ⟨K,hK,cap⟩ := newton_cubic_pure_cap C w
  obtain ⟨D,hD,lift⟩ := newton_cubic_comoving c 3 (pulseShellWidth w+2)
    (by linarith [pulseShellWidth_one w])
  refine ⟨fun m => D m * K, fun m => mul_nonneg (hD m) hK, ?_⟩
  intro L hL i z hi S J
  obtain ⟨symm,price⟩ := cap hL hi
  obtain ⟨T,hT,bounds⟩ := lift hL (newtonCubicShell C w i)
    (div_nonneg hK (zero_le_one.trans hL)) symm price
  refine ⟨T,hT,fun m => ?_⟩
  rw [mul_div_assoc]
  exact bounds m

/-- Weighted velocity and the corresponding Stone column in the comoving
joint domain. The gain L/r is retained in both bounds. -/
theorem newton_cubic_linear_core :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
        ∀ {f : Amp} (hf : Amplitude f), Amplitude (weightAmp (labelWeight 0) f) →
          let S := completedSectors
          let J := S.jointEnergy c.hbar 1
          let g := newtonCubicVelocity C w i hL hf
          let price := (L/idealColourCutRadius w i)*L*normAmp (weightAmp (labelWeight 0) f)^2
          Amplitude g ∧
          (∀ m, Amplitude (weightAmp (labelWeight m) g) ∧
            normAmp (weightAmp (labelWeight m) g) ≤ K m * price) ∧
          ∃ (X : Spectrum completedHilbert) (R : Module.End ℂ (movingEnergyCore J)),
            Stone X (fun t => S.displacement (t • g)) ∧
            (∀ v, Graph X.operator v.val (R v).val) ∧
            ∀ m, movingCoreBound R m (m+1) (K m * price) := by
  choose B hB bounds using newton_cubic_velocity C (ramp c) (profile c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  obtain ⟨D,hD,columns⟩ := newton_joint_stone completedSectors c
  let K (m : ℕ) := max (B m) (D m * B (m+1))
  refine ⟨K,fun m => (hB m).trans (le_max_left _ _),?_⟩
  intro L hL i z hi f hf hfW S J g price
  have hL₀ := zero_lt_one.trans_le hL
  have hPrice : 0 ≤ price := by unfold price; positivity [idealColourCut_radius_one w i]
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL₀)
    (idealColourVelocity_amplitude S c (newtonCubicBlock C w i)
      (dilate_valid hL₀ (line_valid hf L)))
  have hb (m : ℕ) : Amplitude (weightAmp (labelWeight m) g) ∧
      normAmp (weightAmp (labelWeight m) g) ≤ B m * price := by
    obtain ⟨hm,hN⟩ := bounds m (newton_cubic_contacts C w) hL hi hf hfW
    refine ⟨hm,hN.trans_eq ?_⟩
    unfold price
    ring
  obtain ⟨X,R,hX,hR,hG⟩ := columns hg (fun m => (hb m).1)
  refine ⟨hg, fun m => ⟨(hb m).1, (hb m).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hPrice)⟩, X,R,hX,hR,fun m => ?_⟩
  refine movingCoreBound_mono ?_ (hG m)
  apply (mul_le_mul_of_nonneg_left (hb (m+1)).2 (hD m)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hPrice

/-- Before the two profile insertions, the exact translated cubic in
comoving coordinates acts on the smooth joint graph. -/
def newtonCubicExpansion {H : Hilbert} {J : Spectrum H} (c : Constants) (a : ℝ)
    (R Q T : Module.End ℂ (movingEnergyCore J)) : Module.End ℂ (movingEnergyCore J) :=
  T + (a : ℂ) • 1 + (Q - (c.hbar : ℂ) • R)

/-- The same scalar, linear, quadratic and pure actions at the actual
displaced vector. Each graph estimate uses the original occupation. -/
theorem newton_cubic_columns (p : ℕ) (hp : 1 ≤ p) :
    ∃ (K : ℕ → ℝ) (A : ℝ), (∀ m, 0 ≤ K m) ∧ 0 ≤ A ∧
      ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
        ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
          let S := completedSectors
          let J := S.jointEnergy c.hbar 1
          let U := (S.displacement (L • f)).trans (S.scaling L)
          let a := newtonCubicScalar C w i L f
          let g := newtonCubicVelocity C w i hL hf
          let b := L/idealColourCutRadius w i
          let M := normAmp (weightAmp (labelWeight 0) f)
          let cost := newtonCubicCost w i L f
          |a| ≤ A*b*L^2*M^3 ∧ Amplitude g ∧
          (∀ m, Amplitude (weightAmp (labelWeight m) g) ∧
            normAmp (weightAmp (labelWeight m) g) ≤ K m * (b*L*M^2)) ∧
          ∃ (X : Spectrum completedHilbert) (R Q T : Module.End ℂ (movingEnergyCore J)),
            Stone X (fun t => S.displacement (t • g)) ∧
            (∀ v, Graph X.operator v.val (R v).val) ∧
            (∀ m, movingCoreBound R m (m+1) (K m * (b*L*M^2))) ∧
            (∀ m, movingCoreBound Q m (m+3) (K m * cost)) ∧
            (∀ m, movingCoreBound T m (m+5) (K m/L)) ∧
            (∀ (v : movingEnergyCore J) {t : ℝ} {y u : completedHilbert.E},
              J.P (Iic t) v.val = v.val → Graph (J.power p) v.val y →
              Graph (J.power ((p:ℝ)+p)) v.val u →
              |(⟪u,(Q v).val⟫_ℂ).im| ≤ A*cost*‖y‖^2) ∧
            ∀ v : movingEnergyCore J, ∃ h : U v.val ∈ (idealColourEnergyPower S c).domain,
              newtonCubicShell C w i ⟨U v.val,h⟩ =
                U ((newtonCubicExpansion c a R Q T v).val) := by
  obtain ⟨A,hA,value⟩ := newton_cubic_scalar C w
  obtain ⟨B,hB,line⟩ := newton_cubic_linear_core C w
  obtain ⟨D,G,hD,hG,pair⟩ := newton_cubic_quadratic_core C w p hp
  obtain ⟨F,hF,pure⟩ := newton_cubic_pure_core C w
  let K (m : ℕ) := max (B m) (max (D m) (F m))
  refine ⟨K,max A G,fun m => (hB m).trans (le_max_left _ _),hA.trans (le_max_left _ _),?_⟩
  intro L hL i z hi f hf hfW S J U a g b M cost
  have hL₀ := zero_lt_one.trans_le hL
  have hb : 0 ≤ b := div_nonneg hL₀.le (zero_le_one.trans (idealColourCut_radius_one w i))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hcost := newtonCubicCost_nonneg w i hL₀ f
  obtain ⟨hg,weights,X,R,hX,hR,rPrice⟩ := line hL hi hf (hfW 0)
  obtain ⟨Q,hQ,qPrice,imag⟩ := pair hL hi hf hfW
  obtain ⟨T,hT,tPrice⟩ := pure hL hi
  have hB' (m : ℕ) : B m * (b*L*M^2) ≤ K m * (b*L*M^2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨(value hL hi hf (hfW 0)).trans ?_, hg,
    fun m => ⟨(weights m).1, (weights m).2.trans (hB' m)⟩,
    X,R,Q,T,hX,hR,fun m => movingCoreBound_mono (hB' m) (rPrice m),
    fun m => movingCoreBound_mono ?_ (qPrice m),fun m => movingCoreBound_mono ?_ (tPrice m),
    ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A G) hb) (sq_nonneg _)) (pow_nonneg hM _)
  · exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hcost
  · exact div_le_div_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hL₀.le
  · intro v t y u hv hy hu
    exact (imag v hv hy hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hcost) (sq_nonneg _))
  intro v
  obtain ⟨h,hEq⟩ := newton_cubic_translation C w i hL hf hfW
    (newtonJointToFree S c v) hX (hR v)
  refine ⟨h,?_⟩
  have hOut : (newtonCubicExpansion c a R Q T v).val =
      (T v).val + a • v.val + ((Q v).val - c.hbar • (R v).val) := by
    simp only [newtonCubicExpansion,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      Complex.coe_smul]
  rw [hOut,hT v,hQ v]
  exact hEq

end QG.Scalar.Fields
