import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadRestriction
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadStoneContinuous
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadChargeContinuous
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellContinuous
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveJoint
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadQuadraticContinuous
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadQuadraticJoint

/-! The common joint-domain realizations of both charges and the two
non-scalar Wick coefficients, along a fixed-scale continuous path. -/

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

variable {I : Set ℝ} {l B t : ℝ} {i : ℕ} {f : Amp}

variable (c) in
/-- Additive charge and the line obtained by inserting the centre once. -/
structure BroadCharge (l B t : ℝ) (f : Amp) (A R : EndJ) : Prop where
  graph : ∀ v, Graph (Spectrum.operator
    ((newtonChargeComoving c l B t).spectral completedSectors)) v.1 (A v).1
  form : ∀ E : Spectrum completedHilbert, E = Jc ∨ E = Ec →
    ∀ p, BroadImaginary Jc E p A 0
  line : BroadLine c (Complex.I • weightAmp (newtonChargeWeight c l B t) f) R

def BroadKernel (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (hl : 1 ≤ l) (hf : Amplitude f) (Q : EndJ) : Prop :=
  ∀ v, (Q v).1 = (completedSectors.scaling l).symm
    (newtonCubicQuadratic C w i hl hf
      (newtonCubicScaled c hl (newtonJointToFree completedSectors c v)))

theorem BroadCharge.restrict {A R : EndJ} (h : BroadCharge c l B t f A R)
    (P : NewtonProfileInsertion completedSectors c l B t f) :
    BroadRestriction c A P.additive ∧ BroadRestriction c R P.linear := by
  exact ⟨fun v => graphUnique (h.graph v)
    (P.additive_graph (newtonJointToFree completedSectors c v)),h.line.restrict P.stone P.linear_graph⟩

theorem BroadKernel.restrict {hl : 1 ≤ l} {hf : Amplitude f} {Q : EndJ} {T U : EndE}
    (h : BroadKernel C w i hl hf Q) (hu : BroadContractions C w i hl hf T U) :
    BroadRestriction c Q U := by
  obtain ⟨_,_,_,e⟩ := hu
  exact fun v => (h v).trans (e (newtonJointToFree completedSectors c v)).symm

variable (c) in
/-- A continuous line family can be used in either slot of an ordered product. -/
theorem broad_line_family (hI : IsCompact I) {g : ℝ → Amp}
    (hg : ∀ s ∈ I, Amplitude (g s))
    (hw : ∀ s ∈ I, ∀ m, Amplitude (weightAmp (labelWeight m) (g s)))
    (hc : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (g s))) I) :
    ∃ R : ℝ → EndJ, (∀ s ∈ I, BroadLine c (g s) (R s)) ∧ BroadRegular Jc I 1 R ∧
      ∀ v m, ContinuousOn (fun s => movingCorePower Jc m (R s v)) I := by
  obtain ⟨R,hR,hPrice,hP⟩ := broad_stone_continuous completedSectors c hI hg hw hc
  have hPower (v : CoreJ) := hP (fun _ => v) (fun _ => continuousOn_const)
  refine ⟨R,fun s hs => ⟨hg s hs,hw s hs,hR s hs⟩,⟨?_,hPrice⟩,hPower⟩
  intro v
  apply (hPower v 0).congr
  intro s _
  exact (powerZero Jc _ _).mp (by
    simpa only [Nat.cast_zero] using movingCorePower_graph Jc 0 (R s v))

variable {y : ℝ → Amp}

variable (c) in
theorem broad_charge_family (l B t : ℝ) (hI : IsCompact I)
    (hy : ∀ s ∈ I, SmoothEnergy (y s)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hc : ContinuousOn (fun s => ampLp (toAmp c (y s))) I) :
    ∃ (A : EndJ) (R : ℝ → EndJ),
      (∀ s ∈ I, BroadCharge c l B t (toAmp c (y s)) A (R s)) ∧
      BroadRegular Jc I 2 (fun _ => A) ∧ BroadRegular Jc I 1 R ∧
      ∀ v m, ContinuousOn (fun s => movingCorePower Jc m (R s v)) I := by
  let f := fun s => toAmp c (y s)
  let g := fun s => Complex.I • weightAmp (newtonChargeWeight c l B t) (f s)
  have hG (s : ℝ) (hs : s ∈ I) (m : ℕ) := broad_charge_label c m (hy s hs) (hf s) l B t
  obtain ⟨R,hR,hPrice,hP⟩ := broad_line_family c (g := g) hI
    (fun s hs => (hG s hs 0).1) (fun s hs m => (hG s hs m).2.1)
    (broad_charge_continuous c l B t hf hc).2
  obtain ⟨A,hA,hB,hJ,hE⟩ := broad_additive_joint c l B t
  refine ⟨A,R,fun s hs => ⟨hA,?_,hR s hs⟩,⟨fun _ => continuousOn_const,
    fun m => ⟨_,sq_nonneg _,fun _ _ => hB m⟩⟩,hPrice,hP⟩
  intro E h p n v _ u z _ hz
  rcases h with rfl | rfl
  · rw [hJ _ _ _ hz,abs_zero,zero_mul]
  · rw [hE _ _ _ hz,abs_zero,zero_mul]

theorem broad_kernel_family (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hl : 1 ≤ l) (i : ℕ) (hI : IsCompact I)
    (hy : ∀ s ∈ I, SmoothEnergy (y s)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hc : ContinuousOn (fun s => ampLp (toAmp c (y s))) I) :
    ∃ Q : ℝ → EndJ, (∀ s ∈ I, BroadKernel C w i hl (hf s) (Q s)) ∧
      BroadRegular Jc I 3 Q := by
  have hW (s : ℝ) (hs : s ∈ I) := broad_cubic_soft c hl (hy s hs) (hf s)
  obtain ⟨K,hK,h⟩ := broad_quadratic_joint C w hl i
  choose! Q hQ hP _ using fun s hs => h (hf s) (hW s hs)
  refine ⟨Q,hQ,?_,?_⟩
  · intro v
    exact (broad_quadratic_continuous C w hl i hf hW hc
      (newtonJointToFree completedSectors c v)).congr fun s hs => hQ s hs v
  · intro m
    obtain ⟨M,hM⟩ := hI.exists_bound_of_continuousOn hc
    let D := wickVertexDyadicStageLength (w.J i)^122 * (idealColourCutRadius w i)⁻¹ * l
    have hD : 0 ≤ D := by unfold D; positivity [idealColourCut_radius_one w i]
    refine ⟨K m*(D*max M 0),mul_nonneg (hK m) (mul_nonneg hD (le_max_right _ _)),?_⟩
    intro s hs
    refine movingCoreBound_mono (mul_le_mul_of_nonneg_left ?_ (hK m)) (hP s hs m)
    refine (broad_shell_cost w i (zero_lt_one.trans_le hl) (hf s)).trans
      (mul_le_mul_of_nonneg_left ?_ hD)
    rw [← ampLp_norm (hf s)]
    exact (hM s hs).trans (le_max_left _ _)

end QG.Scalar.Dynamics.Radiation
