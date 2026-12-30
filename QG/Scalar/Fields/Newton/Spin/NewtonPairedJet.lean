import QG.Scalar.Fields.Newton.Spin.NewtonSpinCoefficient
import QG.Scalar.Fields.Newton.Spin.NewtonSpinCollect
import QG.Scalar.Fields.Newton.Spin.NewtonSpinCompress
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDiagonal
import QG.Scalar.Fields.Newton.Spin.NewtonSpinEvaluation
import QG.Scalar.Fields.Newton.Spin.NewtonSpinFirst
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProject
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSandwich

/-! The signed cubic jet of a physical Cartesian kernel together
with its reverse. Both energy cuts and both count windows are present. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable (c : Constants) (j : ℕ) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "x" => RadialRegistration.base c
local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- On any fixed near band, the paired scalar, its true Stone
derivative, the quadratic form and the third-order column have a
single price before either physical scale is chosen. -/
theorem newton_paired_wick_jet (hCont : ∀ d e, Continuous (K d e))
    (hAnn : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j 1) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j 1))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0) :
    NewtonWickJet c j a
      (fun _ hr => trialPairedWindowedFockRow x hV hR hmK hC hK hr hB (trialAnnularEnergyWindow j a))
      (newtonPairedValue c hR hmK hC hK) := by
  let U := newtonSpinRow c hR hmK hC hK
  let d := (m+2)+(n+2)
  have hm : 1 ≤ m+2 := by omega
  have hn : 1 ≤ n+2 := by omega
  have hd : 4 ≤ d := by unfold d; omega
  obtain ⟨M,hM,compress⟩ := newton_spin_compress S c j ha
  obtain ⟨N,hN,first⟩ := newton_spin_first S c j
  obtain ⟨W,_,_,value⟩ := newton_paired_wick_column c j hR hmK hC hK hCont hAnn ha hB hSupport
  obtain ⟨H,hH,sandwich⟩ := newton_spin_sandwich c j (m+2) (n+2) ha
  choose G hG get using newton_spin_coefficient S c j
  let price := fun l k => G l k * (H*‖U‖)
  have hH₀ := zero_le_one.trans hH
  have hp (l k : ℕ) : 0 ≤ price l k := mul_nonneg (hG l k) (mul_nonneg hH₀ (norm_nonneg _))
  let total := ∑ l ∈ Finset.range (m+2+1), ∑ k ∈ Finset.range (n+2+1), price l k
  let op := 2 * trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C)
  let D := max M (max op (max W total))
  have hMD : M ≤ D := le_max_left _ _
  have hD := hM.trans hMD
  have hOp : op ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hWD : max W total ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hTD : total ≤ D := (le_max_right _ _).trans hWD
  let line := N*(H*‖U‖ + H*‖U‖)
  let bound := ((d:ℝ)+16)*D*D
  refine ⟨max bound (max line D), (zero_le_one.trans hD).trans
    ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro L r hL hr hLo hHi f hf hw he h322 e hNear hUpper
  have hL₀ := zero_lt_one.trans_le hL
  have hr₀ := zero_lt_one.trans_le hr
  have hu := div_pos hL₀ hr₀
  have hu₁ := (div_le_iff₀ hr₀).mpr hLo
  have hu₂ : (L/r)⁻¹ ≤ (j:ℝ)+1 := by rw [inv_div]; exact (div_le_iff₀ hL₀).mpr hHi
  obtain ⟨hy,hE,hEq⟩ := newton_shell_label_spec hL₀ hr₀ hf he
  have hBudget : normAmp (toEnergy c (newtonShellLabel f L r))^2 ≤ 4*c.mass*a := by
    rw [hEq, div_mul_eq_mul_div, div_le_iff₀ hr₀]
    have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    change L*e ≤ _
    linarith only [hUpper, mul_pos (mul_pos hMass ha) hr₀]
  let t := newtonShellValue (newtonPairedValue c hR hmK hC hK) L r
  have ht : |t f| ≤ D := by
    dsimp only [t,newtonShellValue]
    rw [dite_eq_left hy]
    exact (Complex.abs_re_le_norm _).trans (((value ⟨_,hy⟩ hE hBudget).1).trans
      ((le_max_left _ _).trans hWD))
  obtain ⟨A,hA,expand⟩ := sandwich hy hE hBudget U
  let T := fun l k => (get l k hu hu₁ (A l k)).choose
  have spec (l k : ℕ) := (get l k hu hu₁ (A l k)).choose_spec
  have pay (l k) : G l k * ‖A l k‖ ≤ price l k :=
    mul_le_mul_of_nonneg_left (hA l k) (hG l k)
  let Dq := fun q => ∑ z ∈ newtonSpinDegree (m+2) (n+2) q, T z.1 z.2
  obtain ⟨sym,graph,form⟩ := newton_spin_collect_bound J (m+2) (n+2) T price hp
    (fun l k => (spec l k).1)
    (fun l k p h => movingCoreBound_mono (pay l k) ((spec l k).2.1 p h))
    (fun l k h v => ((spec l k).2.2.1 h v).trans
      (mul_le_mul_of_nonneg_right (pay l k) (sq_nonneg _)))
  have hZero : Dq 0 = (t f:ℂ) • 1 := by
    simp only [Dq,newtonSpinDegree_zero,Finset.sum_singleton]
    rw [show T 0 0 = _ from (spec 0 0).2.2.2.2 rfl hf]
    dsimp only
    rw [(expand (dilate_valid hu hf) (dilate_valid hu hf)).1]
    exact congrArg (fun b : ℝ => (b:ℂ) • (1 : Module.End ℂ (movingEnergyCore J)))
      (newton_spin_centre c j hR hmK hC hK hAnn hu hf).symm
  obtain ⟨Y,hLine⟩ := first hm hn hu hu₁ hu₂ A f t (Dq 1) (sym 1) (by
    intro g y hg hh v hv
    simp only [Dq,newtonSpinDegree_one hm hn,Finset.sum_insert
      (by decide : (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ))), Finset.sum_singleton,
      LinearMap.add_apply, Submodule.coe_add, inner_add_right]
    exact ((congrArg₂ (· + ·) ((spec 1 0).2.2.2.1 hg hh v hv)
      ((spec 0 1).2.2.2.1 hg hh v hv))).trans (by simp only [Nat.add_zero, Nat.zero_add,
        pow_one, ← add_mul, ← mul_add])) (by
    intro g hg s
    exact (newton_spin_diagonal c j hR hmK hC hK hAnn hu hf hg s).trans
      (congrArg (fun z : ℂ => 2 * z.re) ((expand (dilate_valid hu hg)
        (dilate_valid hu hg)).2 (s*(L/r)))))
  have hN' : N * (‖A 1 0‖ + ‖A 0 1‖) ≤ line :=
    mul_le_mul_of_nonneg_left (add_le_add (hA 1 0) (hA 0 1)) hN
  obtain ⟨hZ,hP,project⟩ := newton_spin_project x S rfl hR hmK hC hK j a hr hB hSupport
  let P := (x).F.energy.P (Iic (c.mass*(4*a*r)))
  let raw := trialCartesianFockSeries (x).F hV c hR hmK hC hK hr hB 0
  let Z := carry ((x).F.scaling r) (raw + raw.adjoint)
  have action {g : Amp} (hg : Amplitude g) :=
    newton_spin_evaluation S c j U hL₀ hr₀ hf hw P Z A T project
      (fun hf₁ hf₂ => (expand (dilate_valid hu hf₁) (dilate_valid hu hf₂)).2 r⁻¹)
      (fun l k => (spec l k).2.2.2.1) hg
  have hBound := compress hL hr hLo hf hw he h322 hNear hUpper Z Dq hd hMD (hZ.trans hOp)
    ht hZero (fun q _ p h => movingCoreBound_mono hTD (graph q p h)) action
  dsimp only
  rw [hP]
  exact ⟨Y, Dq 1, Dq 2, Dq 3, hBound.mono (le_max_left _ _),
    hLine.mono (hN'.trans ((le_max_left _ _).trans (le_max_right _ _))),
    fun v => (form v).trans (mul_le_mul_of_nonneg_right
      (hTD.trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _))⟩

end QG.Scalar.Fields
