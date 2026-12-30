import QG.Scalar.Laboratory.Communication.Probes.SignedLists

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {K : Shell 3 → Spins 3 → ℂ}

theorem cubicList_limit (hK : ∀ s, Measurable fun k => K k s)
    (R : Smoothing) (j : Index) (a : Bool) (s : Spins 3) (e b : Bool) :
    let F := cubicList c K R j a s e b
    (∀ n, Measurable (F n)) ∧ ∃ L : Shell 3 → ℂ, ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q)) := by
  have hConj : Continuous (labSplitLegConj a) := by
    cases a
    · exact Complex.continuous_conj
    · exact continuous_id
  dsimp only
  constructor
  · intro n
    have hProfile := labSplitProbeProfile_measurable R n
    have hPair : Measurable (fun q : Shell 3 => (q 1, q 2)) :=
      (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
    have hFirst : Measurable (fun q : Shell 3 => q 0) := measurable_pi_apply 0
    have hLinear := ((labSplitY_measurable c 1 j sc).mul hProfile).comp hFirst
    exact (hConj.measurable.comp hLinear).mul
      ((labSplitWickMode_measurable c K 1 0 s _ e b (hK s) hProfile).comp hPair)
  · let profile : Space3 → ℂ := fun _ => (labSplitFourierNormalization : ℂ)
    refine ⟨fun q => labSplitLegConj a (labSplitY c 1 j (q 0) sc * profile (q 0)) *
      labSplitWickMode c K 1 0 s profile e b (q 1, q 2), ?_⟩
    intro q
    have hLinear := (labSplitFourierProfile_tendsto R (q 0)).const_mul
      (labSplitY c 1 j (q 0) sc)
    exact ((hConj.tendsto _).comp hLinear).mul
      (labSplitWickMode_tendsto c K 1 0 s R e b (q 1, q 2))

theorem quarticList_limit (hK : ∀ s, Measurable fun k => K k s)
    (R : Smoothing) (s : Spins 3) (e b : Bool) (t : Spins 3) (d a : Bool) :
    let F := quarticList c K R s e b t d a
    (∀ n, Measurable (F n)) ∧ ∃ L : Shell 4 → ℂ, ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q)) := by
  dsimp only
  constructor
  · intro n
    have hProfile := labSplitProbeProfile_measurable R n
    have hLeft : Measurable (fun q : Shell 4 => (q 0, q 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hRight : Measurable (fun q : Shell 4 => (q 2, q 3)) :=
      (measurable_pi_apply 2).prodMk (measurable_pi_apply 3)
    exact ((labSplitWickMode_measurable c K 1 0 s _ e b (hK s) hProfile).comp hLeft).mul
      ((labSplitWickMode_measurable c K 1 0 t _ d a (hK t) hProfile).comp hRight)
  · let profile : Space3 → ℂ := fun _ => (labSplitFourierNormalization : ℂ)
    refine ⟨fun q => labSplitWickMode c K 1 0 s profile e b (q 0, q 1) *
      labSplitWickMode c K 1 0 t profile d a (q 2, q 3), ?_⟩
    intro q
    exact (labSplitWickMode_tendsto c K 1 0 s R e b (q 0, q 1)).mul
      (labSplitWickMode_tendsto c K 1 0 t R d a (q 2, q 3))

end QG.Scalar.Measurements.Laboratory
