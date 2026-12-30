import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreScale
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreDisplacement

/-! Restored energy graphs of the fitted physical exit. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- First energy graph of the actual fitted exit. The growing-count cost is
polynomial of degree two, uniformly over positive dilation scales. -/
theorem largePhysicalRestore_middle (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hFix : ∀ v, boundedEnergy x d v → f.particle v = v)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ 1 1) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (s : ℝ) {g : Amp}, Amplitude g →
      X 3 (toEnergy c g) → xNorm 3 (toEnergy c g) ≤ B → normAmp g ≤ B →
      ∀ {v input : x.H.E} {G R : ℝ},
        x.F.energy.graphBound 1 v (G * R * ‖input‖) →
        let J := ((S.displacement (s • g)).trans (S.scaling L)).trans f.particle
        x.F.energy.graphBound 1 ((x.F.scaling L).symm (J v))
          (K * G * (1+s^2) * R * ‖input‖) := by
  obtain ⟨A,hA,hDisplace⟩ := largePhysicalRestore_displacement_integer S hF 1 hB
  obtain ⟨C,hC,hScale⟩ := largePhysicalRestore_particle S hF hd zero_le_one hFix hOrder
  refine ⟨C*A,one_le_mul_of_one_le_of_one_le hC hA,?_⟩
  intro L hL s g hg hE hEN hgN v input G R hGraph
  obtain ⟨z,hz,hzN⟩ := hGraph
  have hz' : Graph (x.F.energy.power ((1 : ℕ) : ℝ)) v z := by
    simpa only [Nat.cast_one] using hz
  obtain ⟨w,hw,hwN⟩ := hDisplace s hg hE hEN hgN hz'
  obtain ⟨u,hu,huN⟩ := hScale hL (by simpa only [Nat.cast_one] using hw)
  refine ⟨u,hu,huN.trans ?_⟩
  simp only [pow_one] at hwN
  calc
    _ ≤ C * (A * (1+s^2) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hwN (zero_le_one.trans hC)
    _ ≤ C * (A * (1+s^2) * (G * R * ‖input‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hzN (by positivity [zero_le_one.trans hA]))
        (zero_le_one.trans hC)
    _ = _ := by ring

/-- At bounded counts, restoration preserves any fixed real order of the comoving
residual graph. Only a finite energy weight of the fitted label is required. -/
theorem largePhysicalRestore_bounded (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {d p M : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hFix : ∀ v, boundedEnergy x d v → f.particle v = v)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ p p) :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 ≤ B → ∃ K ≥ (1 : ℝ),
      ∀ {L s : ℝ}, 0 < L → |s| ≤ M → ∀ {g : Amp}, Amplitude g →
      X (N+2) (toEnergy c g) → xNorm (N+2) (toEnergy c g) ≤ B → normAmp g ≤ B →
      ∀ {v : x.H.E} {D : ℝ}, x.F.energy.graphBound p v D →
        let J := ((S.displacement (s • g)).trans (S.scaling L)).trans f.particle
        x.F.energy.graphBound p ((x.F.scaling L).symm (J v)) (K * D) := by
  obtain ⟨N,hDisplace⟩ := largePhysicalRestore_displacement_bounded S hF (M := M) hp
  obtain ⟨C,hC,hScale⟩ := largePhysicalRestore_particle S hF hd hp hFix hOrder
  refine ⟨N,fun {B} hB => ?_⟩
  obtain ⟨A,hA,hDisplace⟩ := hDisplace hB
  refine ⟨C*A,one_le_mul_of_one_le_of_one_le hC hA,?_⟩
  intro L s hL hs g hg hE hEN hgN v D hGraph
  obtain ⟨z,hz,hzN⟩ := hGraph
  obtain ⟨w,hw,hwN⟩ := hDisplace hs hg hE hEN hgN hz
  obtain ⟨u,hu,huN⟩ := hScale hL hw
  rw [mul_assoc]
  exact ⟨u,hu,huN.trans (mul_le_mul_of_nonneg_left
    (hwN.trans (mul_le_mul_of_nonneg_left hzN (zero_le_one.trans hA))) (zero_le_one.trans hC))⟩

end QG.Scalar.Dynamics.Radiation
