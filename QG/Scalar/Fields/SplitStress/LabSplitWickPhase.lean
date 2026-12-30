import QG.Scalar.Fields.SplitStress.LabSplitWickMode

/-! Measurability, pointwise convergence, and translation of the laboratory Wick modes. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Boson.Labels (transformSchwartz transformSchwartz_apply)
open private phasedPlane from QG.Boson.Removal.Pair

set_option autoImplicit false

/-- Each finite probe is measurable as a function of its slot momentum. -/
theorem labSplitProbeProfile_measurable (R : Smoothing) (n : ℕ) :
    Measurable (labSplitProbeProfile R n) := by
  have hscale : Continuous (fun k : Space3 => ((n + 1 : ℝ)⁻¹) • k) := by
    fun_prop
  unfold labSplitProbeProfile
  simp_rw [← transformSchwartz_apply]
  exact ((transformSchwartz R.u).continuous.comp hscale).measurable

/-- The Wick mode inherits measurability from the spin component and slot profile. -/
theorem labSplitWickMode_measurable (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (j : Index) (s : Spins 3) (g : Space3 → ℂ) (e b : Bool)
    (hK : Measurable (fun p => K p s)) (hg : Measurable g) :
    Measurable (labSplitWickMode c K h j s g e b) := by
  have hslot : Measurable (fun p : MomentumPair => -p.1 - p.2) :=
    measurable_fst.neg.sub measurable_snd
  have hprofile : Measurable (labSplitWickProfile c K h j s g) :=
    (labSplitWickPair_measurable c K h j s hK).mul (hg.comp hslot)
  have hconj := Complex.continuous_conj.measurable.comp
    (hprofile.comp (reflectPair true true).measurable)
  have hreal : Measurable (realPlane (labSplitWickProfile c K h j s g)) :=
    (hprofile.add hconj).div_const _
  exact (((hreal.comp (reflectPair e b).measurable).mul_const _).mul_const _)

/-- At fixed open momenta the finite-probe mode tends to the constant-profile mode. -/
theorem labSplitWickMode_tendsto (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (j : Index) (s : Spins 3) (R : Smoothing) (e b : Bool) (p : MomentumPair) :
    Tendsto (fun n => labSplitWickMode c K h j s (labSplitProbeProfile R n) e b p) atTop
      (𝓝 (labSplitWickMode c K h j s (fun _ => (labSplitFourierNormalization : ℂ)) e b p)) := by
  have hprofile (q : MomentumPair) :
      Tendsto (fun n => labSplitWickProfile c K h j s (labSplitProbeProfile R n) q) atTop
        (𝓝 (labSplitWickProfile c K h j s (fun _ => (labSplitFourierNormalization : ℂ)) q)) :=
    (labSplitFourierProfile_tendsto R (-q.1 - q.2)).const_mul (labSplitWickPair c K h j s q)
  let q := reflectPair e b p
  have hconj := (Complex.continuous_conj.tendsto _).comp (hprofile (reflectPair true true q))
  exact ((((hprofile q).add hconj).div_const 2).mul_const _).mul_const _

private theorem conj_labSplitTranslationPhase_neg (k r : Space3) :
    conj (labSplitTranslationPhase (-k) r) = labSplitTranslationPhase k r := by
  rw [labSplitTranslationPhase, labSplitTranslationPhase, ← Complex.exp_conj]
  simp [map_mul, inner_neg_left]

/-- Translation factors through the Wick mode at the reflected slot momentum. -/
theorem labSplitWickMode_phase (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (h : Mat3) (j : Index) (s : Spins 3) (g : Space3 → ℂ) (e b : Bool)
    (p : MomentumPair) (r : Space3) :
    labSplitWickMode c K h j s (fun k => labSplitTranslationPhase k r * g k) e b p =
      labSplitTranslationPhase (-(reflectLeg e p.1) - reflectLeg b p.2) r *
        labSplitWickMode c K h j s g e b p := by
  let q := reflectPair e b p
  have hslot : -(reflectPair true true q).1 - (reflectPair true true q).2 = -(-q.1 - q.2) := by
    change -(-q.1) - (-q.2) = -(-q.1 - q.2)
    abel
  change realPlane (labSplitWickProfile c K h j s (fun k => labSplitTranslationPhase k r * g k)) q *
        legPhase e (s 1) * legPhase b (s 2) =
    labSplitTranslationPhase (-q.1 - q.2) r *
      (realPlane (labSplitWickProfile c K h j s g) q * legPhase e (s 1) * legPhase b (s 2))
  simp only [realPlane, labSplitWickProfile, map_mul]
  rw [hslot, conj_labSplitTranslationPhase_neg]
  ring

end QG.Scalar.Fields
