import QG.Scalar.Dynamics.Radiation.Profiles.BroadSymbol
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadParts

/-! Identify the physical linear and scalar terms and the remaining
quadratic generator on the ordinary energy core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} {f : Amp}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

local notation "CoreEnd" => Module.End ℂ EnergyCore


/-- Subtract the scalar and the single ordinary Stone line from the
ordered contact. The remaining operator is determined on the energy core. -/
def BroadQuadratic (hl : 1 ≤ l) (hf : Amplitude f) (α : ℝ) (g : Amp) (Q : CoreEnd) : Prop :=
  BroadSymbol C w δ a j b hl hf α g ∧
    ∃ P, BroadContactSum C w δ a j b hl hf P ∧ BroadLinearPart c P Q α g

variable {C w δ a j b} {i : ℕ} {hl : 1 ≤ l} {y : Amp}

theorem BroadTaylorRow.parts {T : CoreEnd} (hy : SmoothEnergy y) {hf : Amplitude (toAmp c y)}
    (h : BroadTaylorRow C w i δ a (r j) hl hf T) :
    ∃ Q, BroadLinearPart c T Q (-(l^2 * broadNearScalar C w δ a j l (toAmp c y) i / c.hbar))
      (broadNearDirection C w δ a j hl hf i) := by
  obtain ⟨R,Q,⟨G,hG,hR,_⟩,U,V,rfl⟩ := h
  let s := idealColourCutRadius w i
  let u := w.J i
  let f := toAmp c y
  obtain ⟨_,_,hv⟩ := broad_velocity_weight C w
  have hD := broad_first_direction c hl (broad_charge_label c 0 hy hf l (r j) (1/s)).1
    (broad_charge_label c 0 hy hf l (r j) (u^32/s)).1 (hv hl i 0 hf).1
    U.stone V.stone hG U.linear V.linear R U.linear_graph V.linear_graph hR
    (newtonColourLogFactor δ a u) (newtonColourAffineFactor δ u)
    (newtonProfileCentre c l (r j) (1/s) f) (newtonProfileCentre c l (r j) (u^32/s) f)
    (newtonCubicScalar C w i l f / l^2)
  unfold broadTaylor
  exact ⟨_,broad_linear_part (c := c) (L := l) (α := broadNearScalar C w δ a j l f i)
    hD.1 hD.2⟩

theorem BroadLowRow.parts {T : CoreEnd} {hf : Amplitude f} (h : BroadLowRow C w i hl hf T) :
    ∃ Q, BroadLinearPart c T Q (-(l^2 * (newtonCubicScalar C w i l f/l^2) / c.hbar))
      (newtonCubicVelocity C w i hl hf) := by
  obtain ⟨R,Q,⟨G,hG,hR,_⟩,rfl⟩ := h
  obtain ⟨_,_,hv⟩ := broad_velocity_weight C w
  refine ⟨Q,broad_linear_part (W := newtonCubicLine c l R) (hv hl i 0 hf).1 (fun v => ⟨G,(R v).1,hG,hR v,?_⟩)⟩
  have hl' := zero_lt_one.trans_le hl
  simp only [newtonCubicLine, LinearMap.smul_apply, Submodule.coe_smul_of_tower, Complex.coe_smul,
    smul_smul, mul_div_cancel₀ _ hl'.ne']

theorem BroadContactSum.parts {P : CoreEnd} (hy : SmoothEnergy y) {hf : Amplitude (toAmp c y)}
    (h : BroadContactSum C w δ a j b hl hf P) :
    ∃ α g Q, BroadSymbol C w δ a j b hl hf α g ∧ BroadLinearPart c P Q α g := by
  obtain ⟨I,hI,T,V,hT,hV,rfl⟩ := h
  let K := I.filter fun i => r (w.d+i) < l^(102/100:ℝ)
  let M := K.filter fun i => l^(98/100:ℝ) ≤ r (w.d+i)
  let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
  choose! U hU using fun i hi => (hT i hi).parts hy
  choose! W hW using fun i hi => (hV i hi).parts
  have hSum := (BroadLinearPart.sum M hU).add (BroadLinearPart.sum N' hW)
  refine ⟨_,_,_,?_,hSum⟩
  exact ⟨I,hI,rfl,rfl⟩

theorem broad_quadratic (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) (hl : 1 ≤ l) (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp c y)) :
    ∃ α g Q, BroadQuadratic C w δ a j b hl hf α g Q := by
  obtain ⟨P,hP⟩ := broad_contact_sum C w δ a j b hl hy hf
  obtain ⟨α,g,Q,hS,hLin⟩ := hP.parts hy
  exact ⟨α,g,Q,hS,P,hP,hLin⟩

end QG.Scalar.Dynamics.Radiation
