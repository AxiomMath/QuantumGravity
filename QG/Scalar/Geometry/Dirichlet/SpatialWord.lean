import QG.Scalar.Geometry.Dirichlet.SpatialSpeed
import QG.Canonical.BlackHoles.FractionSymbol

/-! Ordered spatial multipliers and the corresponding iterated derivatives
of the translation orbit. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- Apply the indicated spatial multipliers, with the first axis outermost. -/
def spatialWord : {n : ℕ} → (Fin n → Axis) → Amp → Amp
  | 0, _, y => y
  | _ + 1, a, y => spatialAxis (a 0) (spatialWord (Fin.tail a) y)

@[simp] theorem spatialWord_zero (a : Fin 0 → Axis) (y : Amp) : spatialWord a y = y := rfl

@[simp] theorem spatialWord_cons {n : ℕ} (j : Axis) (a : Fin n → Axis) (y : Amp) :
    spatialWord (Fin.cons j a) y = spatialAxis j (spatialWord a y) := by
  simp only [spatialWord, Fin.cons_zero, Fin.tail_cons]

/-- An ordered sequence of spatial multipliers costs at most its length in
weighted energy orders. -/
theorem spatialWord_bound {n : ℕ} (m : ℕ) (a : Fin n → Axis) {y : Amp} (hy : X (m + n) y) :
    X m (spatialWord a y) ∧ xNorm m (spatialWord a y) ≤ xNorm (m + n) y := by
  induction n generalizing m with
  | zero => simpa using hy
  | succ n ih =>
    have hy' : X (m + 1 + n) y := by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hy
    obtain ⟨hx, hb⟩ := ih (m + 1) (Fin.tail a) hy'
    obtain ⟨hx', hb'⟩ := spatialAxis_bound m (a 0) hx
    exact ⟨hx', hb'.trans (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hb)⟩

private theorem spatialAxis_translate (j : Axis) (x : Space3) (y : Amp) :
    spatialAxis j (DS.translate x y) = DS.translate x (spatialAxis j y) := by
  funext k i
  simp only [DS.translate, spatialAxis, Pi.smul_apply, smul_eq_mul]
  ring

theorem spatialWord_translate {n : ℕ} (a : Fin n → Axis) (x : Space3) (y : Amp) :
    spatialWord a (DS.translate x y) = DS.translate x (spatialWord a y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spatialWord, spatialWord, ih (Fin.tail a), spatialAxis_translate]

/-- For any weighted energy order, smooth energy data have a smooth
translation orbit in weighted phase coordinates. -/
theorem contDiff_coordinates_translate {y : Amp} (hy : SmoothEnergy y) (m n : ℕ) :
    ContDiff ℝ n (fun x : Space3 => coordinates m (DS.translate x y)) := by
  simpa only [Function.comp_def, id_eq, neg_neg] using
    (contDiff_coordinates_translate_neg hy m n).comp (contDiff_id.neg (𝕜 := ℝ))

/-- Smoothness of the translation orbit at a given energy order identifies
every iterated derivative there with the corresponding Fourier multiplier. -/
theorem spatialWord_of_contDiff {m n : ℕ} {y : Amp} (hy : X m y)
    (hs : ∀ l : ℕ, ContDiff ℝ l (fun x : Space3 => coordinates m (DS.translate x y)))
    (a : Fin n → Axis) :
    X m (spatialWord a y) ∧
      iteratedFDeriv ℝ n (fun x : Space3 => coordinates m (DS.translate x y)) 0 (axis ∘ a) =
        coordinates m (spatialWord a y) := by
  induction n generalizing y with
  | zero =>
    refine ⟨hy, ?_⟩
    simp only [iteratedFDeriv_zero_apply, spatialWord_zero]
    congr 1
    funext k
    simp [DS.translate, cis]
  | succ n ih =>
    let j := a 0
    let b := Fin.tail a
    let F := fun x : Space3 => coordinates m (DS.translate x y)
    have hx := (ih hy hs b).1
    have he (x : Space3) : iteratedFDeriv ℝ n F x (axis ∘ b) =
        coordinates m (DS.translate x (spatialWord b y)) := by
      have hshift : (fun u : Space3 => coordinates m (DS.translate u (DS.translate x y))) =
          fun u => F (u + x) := by
        funext u
        rw [QG.Canonical.BH.FractionSymbol.translate_add]
      have hxs (l : ℕ) : ContDiff ℝ l
          (fun u : Space3 => coordinates m (DS.translate u (DS.translate x y))) := by
        rw [hshift]
        exact (hs l).comp (contDiff_id.add contDiff_const)
      have hd := (ih (X_translate hy x) hxs b).2
      rw [hshift, iteratedFDeriv_comp_add_right, zero_add, spatialWord_translate] at hd
      exact hd
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) (0 : Space3) :=
      ((hs (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast n.lt_succ_self)) 0
    have hline : HasDerivAt (fun t : ℝ => t • axis j) (axis j) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (axis j)
    have hde := (hD.hasFDerivAt.continuousMultilinear_apply_const (axis ∘ b)).comp_hasDerivAt_of_eq 0
      hline (by simp)
    have hval : (fderiv ℝ (iteratedFDeriv ℝ n F) 0).flipMultilinear (axis ∘ b) (axis j) =
        iteratedFDeriv ℝ (n + 1) F 0 (axis ∘ a) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    rw [hval] at hde
    exact spatialAxis_of_hasDerivAt m j hx (hde.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (he (t • axis j)).symm))

theorem spatialWord_iteratedFDeriv {m n : ℕ} {y : Amp} (hy : SmoothEnergy y) (a : Fin n → Axis) :
    X m (spatialWord a y) ∧
      iteratedFDeriv ℝ n (fun x : Space3 => coordinates m (DS.translate x y)) 0 (axis ∘ a) =
        coordinates m (spatialWord a y) :=
  spatialWord_of_contDiff (hy m) (contDiff_coordinates_translate hy m) a

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Analyticity and translation covariance transfer smoothness to the
order-two orbit of the physical gradient. -/
theorem contDiff_grad_translate {y : Amp} (hy : inBall G.radius y) (hs : SmoothEnergy y) (n : ℕ) :
    ContDiff ℝ n (fun x : Space3 => coordinates 2 (DS.translate x (G.grad y))) := by
  let F := fun x : Space3 => coordinates 2 (DS.translate x y)
  let P := physicalRiesz ∘ G.load
  have hb (x : Space3) : inBall G.radius (DS.translate x y) :=
    ⟨X_translate hy.1 x, by rw [xNorm_translate]; exact hy.2⟩
  have he : (fun x : Space3 => coordinates 2 (DS.translate x (G.grad y))) = P ∘ F := by
    funext x
    change coordinates 2 (DS.translate x (G.grad y)) = P (coordinates 2 (DS.translate x y))
    rw [show P (coordinates 2 (DS.translate x y)) = coordinates 2 (G.grad (DS.translate x y)) from
      (coordinates_loadAmplitude _).symm]
    apply SmallBranch.coordinates_congr (X_translate (G.grad_X _) _) (G.grad_X _)
    symm
    simpa only [neg_neg] using G.grad_translate hy (-x)
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hp : AnalyticAt ℝ P (F x) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hb x)))
  exact hp.contDiffAt.comp x (contDiff_coordinates_translate hs 2 n).contDiffAt

theorem grad_spatialWord {n : ℕ} {y : Amp} (hy : inBall G.radius y) (hs : SmoothEnergy y) (a : Fin n → Axis) :
    X 2 (spatialWord a (G.grad y)) ∧
      iteratedFDeriv ℝ n (fun x : Space3 => coordinates 2 (DS.translate x (G.grad y))) 0 (axis ∘ a) =
        coordinates 2 (spatialWord a (G.grad y)) :=
  spatialWord_of_contDiff (G.grad_X _) (G.contDiff_grad_translate hy hs) a

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
