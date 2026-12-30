import QG.Scalar.Fields.SplitStress.LabSplitSchurForm
import QG.Scalar.Fields.SplitStress.LabSplitMixedModes
import QG.Scalar.Fields.SplitStress.LabSplitMixedRestore
import QG.Boson.Scale

/-! Strong convergence of the mixed ordinary stress row on both energy graphs.
The removal factors include the unchanged spectators. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (centerBump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {H : Hilbert}

/-- The mixed coefficient in the averaged creation-annihilation product,
before dividing by the incoming energy. -/
def labSplitMixedPair (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) (ρ : ℝ) (r : Space3) (n : ℕ) (q : MomentumPair) : ℂ :=
  (∫ a, (centerBump R ρ r a : ℂ) *
    amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j) q.1 i *
    conj (amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) j') q.2 i')) *
      labSplitTimeFactor R ρ (‖q.1‖ - ‖q.2‖)

/-- The signed time difference and the spatial difference of the active legs. -/
def labSplitMixedPairLimit (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) (ρ : ℝ) (r : Space3) (q : MomentumPair) : ℂ :=
  (labSplitFourierNormalization : ℂ) *
    (labSplitY c h j q.1 i * conj (labSplitY c h j' q.2 i')) *
    transform R.u (ρ • (q.1 - q.2)) * labSplitMixedMultiplierLimit R ρ r q.1 q.2

/-- On a fixed spin pair the operator bound is uniform in the centre,
metric, cutoff, and choice of energy graph. -/
def labSplitMixedPairPrice (c : Constants) (R : Smoothing) (ρ : ℝ) : ℝ :=
  2 * ((1 + c.hbar⁻¹) * (labSplitMixedWeightedConstant c R * max 1 ρ⁻¹ / ρ^3))

/-- The two shifted energy powers are on the input of the literal normal form. -/
def LabSplitMixedNormalConvergence (S : Sectors H) (E : Spectrum H)
    (i i' : Component) (Ln : ℕ → MomentumPair → ℂ) (L : MomentumPair → ℂ) (B : ℝ) : Prop :=
  ∃ (Tn : ℕ → Op H) (T : Op H), (∀ w, Tendsto (fun n => Tn n w) atTop (𝓝 (T w))) ∧
    (∀ n, ‖Tn n‖ ≤ B) ∧ ‖T‖ ≤ B ∧
    (∀ n v w, ⟪v,Tn n w⟫_ℂ =
      normal S (pairLift (d := 1) (e := 1) rfl i i' (Ln n)) v (graphInverse E 2 w)) ∧
    (∀ v w, ⟪v,T w⟫_ℂ =
      normal S (pairLift (d := 1) (e := 1) rfl i i' L) v (graphInverse E 2 w))

private theorem mixed_normal (S : Sectors H) (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3/16)
    {E : Spectrum H} (hE : PowerScale S c.hbar E) :
    LabSplitMixedNormalConvergence S E i i'
      (labSplitMixedPair c R h j j' i i' ρ r)
      (labSplitMixedPairLimit c R h j j' i i' ρ r) (labSplitMixedPairPrice c R ρ) := by
  obtain ⟨b,hb,hw⟩ := hE.inverse
  let ω := leg c.hbar b
  have hω (k : Space3) : 0 ≤ ω k := add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hb
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  let A := labSplitOrdinaryMixedModes c R h j j' i i' ρ b r
  let F := labSplitOrdinaryMixedModesLimit c R h j j' i i' ρ b r
  let M n := labSplitMixedRegular c b (A n)
  let N := labSplitMixedRegular c b F
  let D := labSplitMixedModesEnvelope c R ρ i i'
  let B := labSplitMixedWeightedConstant c R * max 1 ρ⁻¹ / ρ ^ 3
  let C := 1 + c.hbar⁻¹
  let D' := fun p => C * D p
  have hC : 0 ≤ C := add_nonneg zero_le_one (inv_nonneg.mpr c.quantum.le)
  have hD : Measurable D' :=
    measurable_const.mul (labSplitMixedModesEnvelope_measurable c R ρ i i')
  have hD₀ (p) : 0 ≤ D' p :=
    mul_nonneg hC (labSplitMixedModesEnvelope_nonneg c R ρ i i' p)
  obtain ⟨row,col⟩ := labSplitMixedModesEnvelope_schur c R hρ i i'
  have row' (a) : Integrable (fun d => D' (a,d)) (dm 1) ∧
      (∫ d, D' (a,d) ∂dm 1) ≤ C * B := by
    refine ⟨(row a).1.const_mul C,?_⟩
    rw [show (fun d => D' (a,d)) = (fun d => C * D (a,d)) from rfl, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (row a).2 hC
  have col' (d) : Integrable (fun a => D' (a,d)) (dm 1) ∧
      (∫ a, D' (a,d) ∂dm 1) ≤ C * B := by
    refine ⟨(col d).1.const_mul C,?_⟩
    rw [show (fun a => D' (a,d)) = (fun a => C * D (a,d)) from rfl, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (col d).2 hC
  have bounded (K : Modes 1 × Modes 1 → ℂ) (hK : ∀ p, ‖K p‖ ≤ D p) (n : ℕ) :
      ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n),
        ‖labSplitMixedRegular c b K n p‖ ≤ D' p.1 * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    refine ae_of_all _ fun p => (labSplitMixedRegular_norm_le c hb K n p).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK _) hC) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  obtain ⟨hA,hF⟩ := labSplitOrdinaryMixedModes_norm_le c R h j j' i i' ρ b r hρ hb hh hclose
  have hM (l n : ℕ) : AEStronglyMeasurable (M l n) (((dm 1).prod (dm 1)).prod (dm n)) :=
    (labSplitMixedRegular_measurable c b
      (labSplitOrdinaryMixedModes_measurable c R h j j' i i' ρ b r hρ l) n).aestronglyMeasurable
  have hN (n : ℕ) : AEStronglyMeasurable (N n) (((dm 1).prod (dm 1)).prod (dm n)) :=
    (labSplitMixedRegular_measurable c b
      (labSplitOrdinaryMixedModesLimit_measurable c R h j j' i i' ρ b r hρ) n).aestronglyMeasurable
  have hLim (n : ℕ) : ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n),
      Tendsto (fun l => M l n p) atTop (𝓝 (N n p)) := by
    refine ae_of_all _ fun p => ?_
    have ht := labSplitOrdinaryMixedModes_tendsto c R h j j' i i' ρ b r hρ p.1
    exact ((ht.mul_const _).mul_const _).mul_const _
  choose Tn hTn entryn using fun l =>
    labSplitSchur_bounded_form S hω hm hD hD₀ row' col' (hM l) (bounded (A l) (hA l))
  obtain ⟨T,hT,entry⟩ := labSplitSchur_bounded_form S hω hm hD hD₀ row' col' hN (bounded F hF)
  refine ⟨Tn,T,labSplitSchur_tendsto S hω hm hD hD₀ row' col' hM hN
    (fun l => bounded (A l) (hA l)) (bounded F hF) hLim entryn entry, hTn, hT, ?_, ?_⟩
  · intro l v w
    rw [entryn,labSplitMixedRegular_form S c b (A l) hw]
    exact congrArg (fun K => normal S K v (graphInverse E 2 w))
      (funext (labSplitOrdinaryMixedModes_mul c R h j j' i i' ρ b r hρ hb l))
  · intro v w
    rw [entry,labSplitMixedRegular_form S c b F hw]
    exact congrArg (fun K => normal S K v (graphInverse E 2 w))
      (funext (labSplitOrdinaryMixedModesLimit_mul c R h j j' i i' ρ b r hb))

/-- The same sequence of ordinary mixed tensors converges strongly on
the maximal joint and energy-only graphs of order two. -/
theorem labSplitNormalMixed_tendsto (S : Sectors H) (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3/16) :
    let Ln := labSplitMixedPair c R h j j' i i' ρ r
    let L := labSplitMixedPairLimit c R h j j' i i' ρ r
    let B := labSplitMixedPairPrice c R ρ
    LabSplitMixedNormalConvergence S (S.jointEnergy c.hbar 1) i i' Ln L B ∧
    LabSplitMixedNormalConvergence S (S.fock c.hbar).energy i i' Ln L B :=
  ⟨mixed_normal S c R h j j' i i' hρ r hh hclose (S.jointScale c.quantum zero_le_one),
    mixed_normal S c R h j j' i i' hρ r hh hclose (S.energyScale c.quantum)⟩

end QG.Scalar.Fields
