import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiDerivative
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocal
import QG.Scalar.BlackHoles.Barriers.RadialWaves.PairedWaves

/-! Construct both relative stresses by varying the potential against
arbitrary compactly supported symmetric perturbations. The choices of
advanced branch, adjoints and flux normalization are made for the same
prescribed mode and frequency. -/

noncomputable section
open Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open QG.Canonical.BH.Late (product variation calibrated)
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Barriers

variable {b : ℝ → ℝ} {N : Set Plane}

theorem vacuum_jacobi (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) (hN : IsOpen N) (hp : ∀ p ∈ N, 0 < p.2)
    {h : Radial} (hh : ContDiffOn ℝ ∞ h N) :
    let g := vacMetric 1 b
    jacobi (fun _ => 1) i.type i.degree g Prod.snd h N (jacobiMetric g i h) (jacobiRadius g i h) := by
  refine jacobi_of_divergence hb hN hp hh ?_
  intro V u ht hs p hP
  exact potential_variation hb i (hp p hP) (hh.contDiffAt (hN.mem_nhds hP)) V u ht hs
    (laplace_variation hb (hp p hP) V u ht hs)

/-- The pressure of a single relative kernel in the shifted chart with no
absolute subtraction. -/
def relativeStress (g : Base) (i : ModeIndex) (Y : Plane → ℂ) (p : Plane) : Stress :=
  let G := (g p)⁻¹
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd p
  let h := fun q => product Y q q
  let T := mixed (product Y) p
  let q := G*T*G - ((contraction G T + E * h p)/2) • G - jacobiMetric g i h p
  (4*Real.pi*p.2^2)⁻¹ • (q*g p, -p.2*jacobiRadius g i h p/4)

theorem relative_variation (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) (hN : IsOpen N) (hp : ∀ p ∈ N, 0 < p.2)
    {Y : Plane → ℂ} (hY : ContDiffOn ℝ ∞ Y N) :
    variation (vacMetric 1 b) i Y (relativeStress (vacMetric 1 b) i Y) N := by
  let h := fun p => product Y p p
  have hh : ContDiffOn ℝ ∞ h N := fun p hP =>
    (relative_diag_smoothAt (hY.contDiffAt (hN.mem_nhds hP))).contDiffWithinAt
  refine ⟨_, _, vacuum_jacobi hb i hN hp hh, fun p _ => jacobiMetric_symm i h p, ?_, ?_⟩
  · intro n
    exact ⟨(jacobiMetric_smooth hb i hN hp hh).of_le (by simp),
      (jacobiRadius_smooth hb i hN hp hh).of_le (by simp), hY.of_le (by simp)⟩
  · intro p _
    refine ⟨rfl, ?_⟩
    exact congrArg (fun M : Block2 => (4*Real.pi*p.2^2)⁻¹ • M) (jacobiMetric_lower hb i Y p)

/-- Existence on the whole requested collar, with all smoothness,
stationarity and signed current clauses of the certified specification. -/
theorem calibrated_at (F : Barrier) (i : ModeIndex) {k a : ℝ} {β : ℝ → ℝ}
    (hk : 0 < k) (ha₀ : 1.98 < a) (ha : a < 2)
    (hb : step (fun r => (1-b r)/2) 3 5) (hβ : step β 3 5) :
    ∃ Q, calibrated F i k a b β Q := by
  obtain ⟨A, hA, hy, hin, hout, _⟩ := paired_comparisons F i hk ha₀ ha hb
  let U := fun h => relativeStress (vacMetric 1 b) i (A h)
  refine calibrated_of_variations (U := U) hk ha₀ ha hb hβ hA hy ?_
    (fun n => hin.of_le (by simp))
  intro h
  have hlow : 0 < (if h then (2:ℝ) else a) := by split <;> linarith
  refine relative_variation hb i (isOpen_Ioi.preimage continuous_snd) (fun _ hp => hlow.trans hp) ?_
  cases h
  · exact hin.mono (fun _ hp => ha₀.trans hp)
  · exact hout

end QG.Scalar.Barriers
