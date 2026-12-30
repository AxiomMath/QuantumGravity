import QG.Scalar.Fields.Newton.Spin.HighRawOrder
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance

/-! Continuity of the scalar and the first coefficient, and the
graph regularity of every retained polynomial on the same core. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

variable {I : Set ℝ}

/-- Test the degree-zero coefficient on the joint vacuum. -/
theorem high_raw_continuous {d K : ℝ} {A : ℝ → EndJ}
    (h : HighSpinBand completedSectors c 0 d K A)
    {z : ℝ → ℝ} (hz : ∀ s, A s = (z s:ℂ) • 1) : Continuous z := by
  let S := completedSectors
  have hv : S.vac ∈ Core := by
    apply (Submodule.mem_iInf _).mpr
    exact fun m => (relativeEntry_vacuum_joint_graph S c.hbar m).1
  let v : Core := ⟨S.vac,hv⟩
  have hC : Continuous (fun s => (⟪S.vac,(A s v).val⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (h.continuous v))
  have he : (fun s => (⟪S.vac,(A s v).val⟫_ℂ).re) = z := by
    funext s
    rw [hz s,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul_of_tower,
      inner_smul_right,show v.val = S.vac from rfl,inner_self_eq_norm_sq_to_K,S.vac_norm]
    simp
  exact he ▸ hC

/-- The first coefficient, as a Stone generator, loses only one
joint graph order. This gives the required regularity of products
of two first coefficients. -/
theorem high_raw_linear {B : ℕ → ℝ} (hB : ∀ p, 1 ≤ B p)
    {A : ℝ → EndJ} (h : HighSpinBand completedSectors c 1 (B 0) (B 0) A)
    {f : ℝ → Amp} {t : Amp → ℝ}
    (hLine : ∀ s, ∃ g, NewtonJetLine completedSectors (f s) t g (A s) (B 321) ∧
      ∀ p, normAmp (weightAmp (labelWeight p) g) ≤ B p) :
    BroadRegular J I 1 A := by
  obtain ⟨K,hK,price⟩ := newton_joint_stone completedSectors c
  refine ⟨fun v => (h.continuous v).continuousOn,?_⟩
  intro m
  refine ⟨K m * B (m+1),mul_nonneg (hK m) (zero_le_one.trans (hB _)),?_⟩
  intro s _
  obtain ⟨g,hg,hgN⟩ := hLine s
  obtain ⟨X,T,hX,hT,hPrice⟩ := price hg.valid hg.weighted
  have he : A s = T :=
    LinearMap.ext fun v => Subtype.ext (graphUnique (hg.stone X hX v) (hT v))
  rw [he]
  exact movingCoreBound_mono (mul_le_mul_of_nonneg_left (hgN (m+1)) (hK m)) (hPrice m)

/-- A fixed truncation remains regular on all orders. -/
theorem high_raw_regular {d : ℝ} (hd : 1 ≤ d) {A : ℕ → ℝ → EndJ}
    (hA : ∀ q, HighSpinBand completedSectors c q d d (A q)) (z : ℂ) (k : ℕ) :
    BroadRegular J I (k+2) (fun s => ∑ q ∈ Finset.range k, z^q • A q s) := by
  have hd₀ := zero_le_one.trans hd
  refine ⟨?_,?_⟩
  · intro v
    simp only [LinearMap.sum_apply,Submodule.coe_sum,LinearMap.smul_apply,
      Submodule.coe_smul_of_tower]
    exact (continuous_finsetSum _ fun q _ =>
      (continuous_const (y := z^q)).smul ((hA q).continuous v)).continuousOn
  · intro m
    choose K hK price using fun q => high_spin_graph completedSectors c q m hd
    let F (q : ℕ) := ‖z^q‖ * (K q * d)
    refine ⟨∑ q ∈ Finset.range k, F q, Finset.sum_nonneg (fun q _ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hK q) hd₀)),?_⟩
    intro s _
    apply movingCoreBound_sum _ _ F
    intro q hq
    have hq' := Finset.mem_range.mp hq
    apply movingCoreBound_smul
    exact movingCoreBound_mono_input (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by omega) (mul_nonneg (hK q) hd₀) (price q hd₀ (hA q) s)

end QG.Scalar.Fields
