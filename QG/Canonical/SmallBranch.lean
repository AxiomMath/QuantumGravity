import QG.Canonical.FirstOrder
import QG.Canonical.BlackHoles.RegularFlow

/-! The stationary branch in the strong energy chart of Volumes I and II. The small
auxiliary class uses the gradient of each of the eight scalar slots in unweighted spatial
H². The Hamiltonian and its gradient use the Lebesgue a.e. weighted Fourier coordinates of
the same X₂ ball. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.SmallBranch

open ScalarModel BH.RegularFlow

abbrev Derivative := Σ n : Fin 3, Fin (n.val + 1) → Axis
abbrev AuxCoordinate := Fin 8 × Derivative
abbrev AuxPhase := AuxCoordinate → Lp ℝ 2 (volume : Measure Space3)

def derivative (a : Aux) (p : AuxCoordinate) : Function3 :=
  spatialDerivative ((auxFields a)[p.1.val]?.getD 0) (List.ofFn p.2.2)

def auxCoordinates (a : Aux) : AuxPhase := fun p =>
  if h : MemLp (derivative a p) 2 volume then h.toLp (derivative a p) else 0

/-- The finite sum of L² norms of derivatives of orders 1 through 3
is an equivalent norm for the vector of H² gradients. -/
def auxNorm (a : Aux) : ℝ := ∑ p, ‖auxCoordinates a p‖

def smallAux (radius : ℝ) (a : Aux) : Prop :=
  (∀ p, MemLp (derivative a p) 2 volume) ∧ auxNorm a < radius

/-- One auxiliary radius is used for all smooth inputs of the X₂ ball.
Continuity uses the gradient norm and the actual stationary lift. -/
structure StationaryClass (c : Constants) (radius : ℝ) (lift : Amp → Aux) where
  auxRadius : ℝ
  positive : 0 < auxRadius
  chosen : ∀ y, inBall radius y → SmoothEnergy y → smallAux auxRadius (lift y)
  unique : ∀ y, inBall radius y → SmoothEnergy y → ∀ a,
    Energy.Stationary c y 0 a → smallAux auxRadius a → a = lift y
  continuous : ∃ L : Phase → AuxPhase,
    ContinuousOn L (coordinates 2 '' {y | inBall radius y ∧ SmoothEnergy y}) ∧
    ∀ y, inBall radius y → SmoothEnergy y → L (coordinates 2 y) = auxCoordinates (lift y)

/-- Analyticity of the energy and of its supplied gradient in the norm
topology of the entire X₂ ball. The coordinates preserve the actual E and grad. -/
structure AnalyticExtension (radius : ℝ) (E : Amp → ℝ) (grad : Amp → Amp) : Prop where
  energy : ∃ F : Phase → ℝ,
    AnalyticOn ℝ F (coordinates 2 '' {y | inBall radius y}) ∧
    ∀ y, inBall radius y → F (coordinates 2 y) = E y
  gradient : ∃ G : Phase → Phase,
    AnalyticOn ℝ G (coordinates 2 '' {y | inBall radius y}) ∧
    ∀ y, inBall radius y → X 2 (grad y) ∧ G (coordinates 2 y) = coordinates 2 (grad y)

theorem coordinates_congr {j : ℕ} {y z : Amp} (hy : X j y) (hz : X j z)
    (h : y =ᵐ[volume] z) : coordinates j y = coordinates j z := by
  funext i
  simp only [coordinates, dite_eq_left (hy.1 i), dite_eq_left (hz.1 i)]
  apply Lp.ext
  filter_upwards [(hy.1 i).coeFn_toLp, (hz.1 i).coeFn_toLp, h] with k h₁ h₂ hk
  exact h₁.trans ((congrArg (fun v : Component → ℂ => (bracket k ^ j • v) i) hk).trans h₂.symm)

theorem ae_eq_of_coordinates_eq {j : ℕ} {y z : Amp} (hy : X j y) (hz : X j z)
    (h : coordinates j y = coordinates j z) : y =ᵐ[volume] z := by
  have hcomp (i : Component) : (fun k => y k i) =ᵐ[volume] (fun k => z k i) := by
    have hi := congrFun h i
    simp only [coordinates, dite_eq_left (hy.1 i), dite_eq_left (hz.1 i)] at hi
    filter_upwards [(hy.1 i).coeFn_toLp, (hz.1 i).coeFn_toLp] with k h₁ h₂
    have hweight : (bracket k ^ j : ℝ) ≠ 0 := by
      unfold bracket
      positivity
    have hk := h₁.symm.trans ((congrArg (fun u : Lp ℂ 2 volume => u k) hi).trans h₂)
    apply smul_right_injective ℂ hweight
    exact hk
  exact (ae_all_iff.mpr hcomp).mono fun k hk => funext (hk : ∀ i, y k i = z k i)

theorem AnalyticExtension.descent {radius : ℝ} {E : Amp → ℝ} {grad : Amp → Amp}
    (A : AnalyticExtension radius E grad) {y z : Amp} (hy : inBall radius y)
    (hz : inBall radius z) (h : y =ᵐ[volume] z) : E y = E z ∧ grad y =ᵐ[volume] grad z := by
  obtain ⟨F, _, hF⟩ := A.energy
  obtain ⟨G, _, hG⟩ := A.gradient
  have he := coordinates_congr hy.1 hz.1 h
  constructor
  · rw [← hF y hy, ← hF z hz, he]
  · apply ae_eq_of_coordinates_eq (hG y hy).1 (hG z hz).1
    rw [← (hG y hy).2, ← (hG z hz).2, he]

end QG.Canonical.SmallBranch
