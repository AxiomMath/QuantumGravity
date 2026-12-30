import QG.Scalar.Fields.Newton.Spin.ShortWickJet
import QG.Scalar.Fields.Newton.Spin.ShortSpinCoefficient
import QG.Scalar.Fields.Newton.Spin.ShortSpinCollect
import QG.Scalar.Fields.Newton.Spin.ShortSpinCompress
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDiagonal
import QG.Scalar.Fields.Newton.Spin.NewtonSpinEvaluation
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProject
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSandwich

/-! Short joint estimates for a physical Cartesian kernel paired with its reverse. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable (q : ℕ) (c : Constants) (j : ℕ) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "x" => RadialRegistration.base c
local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- On a fixed near band the paired row has one stage price for all
short estimates through the requested joint order. -/
theorem short_paired_wick_jet (hCont : ∀ d e, Continuous (K d e))
    (hAnn : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j 1) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j 1))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0) :
    ShortWickJet q c j a
      (fun _ hr => trialPairedWindowedFockRow x hV hR hmK hC hK hr hB (trialAnnularEnergyWindow j a))
      (newtonPairedValue c hR hmK hC hK) := by
  let U := newtonSpinRow c hR hmK hC hK
  let d := (m+2)+(n+2)
  have hd : 4 ≤ d := by unfold d; omega
  choose M hM compress using fun p : ℕ => short_spin_compress S c j ha p
  obtain ⟨W,_,_,value⟩ := newton_paired_wick_column c j hR hmK hC hK hCont hAnn ha hB hSupport
  obtain ⟨H,hH,sandwich⟩ := newton_spin_sandwich c j (m+2) (n+2) ha
  choose G hG get using fun p : ℕ => short_spin_coefficient S c j (32*(p+1))
  let price p l k := G p l k * (H*‖U‖)
  have hH₀ := zero_le_one.trans hH
  have hpPrice (p l k : ℕ) : 0 ≤ price p l k := mul_nonneg (hG p l k) (mul_nonneg hH₀ (norm_nonneg _))
  let total p := ∑ l ∈ Finset.range (m+2+1), ∑ k ∈ Finset.range (n+2+1), price p l k
  let op := 2 * trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C)
  let D p := max (M p) (max op (max W (total p)))
  have hMD (p : ℕ) : M p ≤ D p := le_max_left _ _
  have hD (p : ℕ) : 0 ≤ D p := (zero_le_one.trans (hM p)).trans (hMD p)
  have hOp (p : ℕ) : op ≤ D p := (le_max_left _ _).trans (le_max_right _ _)
  have hWD (p : ℕ) : max W (total p) ≤ D p := (le_max_right _ _).trans (le_max_right _ _)
  have hTD (p : ℕ) : total p ≤ D p := (le_max_right _ _).trans (hWD p)
  let bound p := ((d:ℝ)+4)*D p*D p
  have hBound₀ (p : ℕ) : 0 ≤ bound p :=
    mul_nonneg (mul_nonneg (by positivity) (hD p)) (hD p)
  let sum := ∑ p ∈ Finset.range (q+1), bound p
  refine ⟨sum, Finset.sum_nonneg (fun p _ => hBound₀ p), ?_⟩
  intro L r hL hr hLo _ f hf hw he hLabel e hNear hUpper
  have hL₀ := zero_lt_one.trans_le hL
  have hr₀ := zero_lt_one.trans_le hr
  have hu := div_pos hL₀ hr₀
  have hu₁ := (div_le_iff₀ hr₀).mpr hLo
  obtain ⟨hy,hE,hEq⟩ := newton_shell_label_spec hL₀ hr₀ hf he
  have hBudget : normAmp (toEnergy c (newtonShellLabel f L r))^2 ≤ 4*c.mass*a := by
    rw [hEq, div_mul_eq_mul_div, div_le_iff₀ hr₀]
    have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    change L*e ≤ _
    linarith only [hUpper, mul_pos (mul_pos hMass ha) hr₀]
  let t := newtonShellValue (newtonPairedValue c hR hmK hC hK) L r
  have htW : |t f| ≤ W := by
    dsimp only [t,newtonShellValue]
    rw [dite_eq_left hy]
    exact (Complex.abs_re_le_norm _).trans (value ⟨_,hy⟩ hE hBudget).1
  obtain ⟨A,hA,expand⟩ := sandwich hy hE hBudget U
  obtain ⟨hZ,hP,project⟩ := newton_spin_project x S rfl hR hmK hC hK j a hr hB hSupport
  let P := (x).F.energy.P (Iic (c.mass*(4*a*r)))
  let raw := trialCartesianFockSeries (x).F hV c hR hmK hC hK hr hB 0
  let Z := carry ((x).F.scaling r) (raw + raw.adjoint)
  dsimp only
  rw [hP]
  refine ⟨hL, ?_⟩
  intro p hp
  have hLabelOrder : shortOrder p ≤ shortOrder q := by unfold shortOrder; omega
  have hSize := (QG.Scalar.Laboratory.newton_lower_label hLabelOrder hf (hw (shortOrder q))).2.trans hLabel
  have ht : |t f| ≤ D p := htW.trans ((le_max_left _ _).trans (hWD p))
  let T := fun l k => (get p l k hu hu₁ (A l k)).choose
  have spec (l k : ℕ) := (get p l k hu hu₁ (A l k)).choose_spec
  have pay (l k : ℕ) : G p l k * ‖A l k‖ ≤ price p l k :=
    mul_le_mul_of_nonneg_left (hA l k) (hG p l k)
  let Dq := fun i => ∑ z ∈ newtonSpinDegree (m+2) (n+2) i, T z.1 z.2
  have graph := short_spin_collect_bound J (m+2) (n+2) (32*(p+1)) T (price p) (hpPrice p)
    (fun l k i hi => movingCoreBound_mono (pay l k) ((spec l k).1 i hi))
  have hZero : Dq 0 = (t f:ℂ) • 1 := by
    simp only [Dq,newtonSpinDegree_zero,Finset.sum_singleton]
    rw [show T 0 0 = _ from (spec 0 0).2.2 rfl hf]
    dsimp only
    rw [(expand (dilate_valid hu hf) (dilate_valid hu hf)).1]
    exact congrArg (fun b : ℝ => (b:ℂ) • (1 : Module.End ℂ (movingEnergyCore J)))
      (newton_spin_centre c j hR hmK hC hK hAnn hu hf).symm
  have action {g : Amp} (hg : Amplitude g) :=
    newton_spin_evaluation S c j U hL₀ hr₀ hf hw P Z A T project
      (fun hf₁ hf₂ => (expand (dilate_valid hu hf₁) (dilate_valid hu hf₂)).2 r⁻¹)
      (fun l k => (spec l k).2.1) hg
  have hBound := compress p hL hr hLo hf hw he hSize hNear hUpper Z Dq hd (hMD p) (hZ.trans (hOp p))
    ht hZero (fun i _ k hk => movingCoreBound_mono (hTD p) (graph i k hk)) action
  exact hBound.mono hL (Finset.single_le_sum (fun i _ => hBound₀ i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))

end QG.Scalar.Fields
