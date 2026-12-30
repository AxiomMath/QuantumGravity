import QG.Geometry.Hamiltonian.CoefficientOrder
import QG.Geometry.Hamiltonian.VertexFields
import QG.Geometry.Constraints.GaugeOperator

/-! Normalized Taylor coefficients in the weighted spaces and on their
continuous representatives. Testing a replacement of the potential ray
only requires pointwise information on its lower Taylor coefficients. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ} {c : Constants}

def banachCoeff (j : ℕ) (a : ℝ → E) : E :=
  (j.factorial : ℝ)⁻¹ • iteratedDeriv j a 0

theorem map_banachCoeff [CompleteSpace E] (M : E →L[ℝ] F) {a : ℝ → E}
    (ha : AnalyticAt ℝ a 0) (j : ℕ) :
    M (banachCoeff j a) = banachCoeff j (M ∘ a) := by
  simp only [banachCoeff, map_smul, iteratedDeriv_eq_iteratedFDeriv]
  rw [M.iteratedFDeriv_comp_left ha.contDiffAt le_rfl]
  rfl

theorem eval_banachCoeff [CompleteSpace E] (M : E →L[ℝ] ℝ) {a : ℝ → E}
    (ha : AnalyticAt ℝ a 0) (j : ℕ) {f : ℝ → ℝ} (he : M ∘ a =ᶠ[𝓝 0] f) :
    M (banachCoeff j a) = rayCoeff j f := by
  rw [map_banachCoeff M ha, ← rayCoeff_congr j he, rayCoeff, div_eq_inv_mul]
  rfl

theorem readPotential_injective (s : ℕ) : Function.Injective (readPotential (s := s)) := by
  intro u v h
  exact Prod.ext (sobValue_ext _ _ (congrFun (congrArg Potentials.u h)))
    (funext fun i => sobValue_ext _ _ (congrFun (congrFun (congrArg Potentials.Y h) i)))

theorem read_coeff {A : ℝ → Unknown s} (ha : AnalyticAt ℝ A 0)
    {C : Chart c} {z : Label} (he : ∀ᶠ t : ℝ in 𝓝 0, readPotential (A t) = C.solve (t • z))
    (j : ℕ) : readPotential (banachCoeff j A) = rayPot C z j := by
  apply congrArg₂ Potentials.mk
  · funext x
    let M : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L ContinuousLinearMap.fst ℝ _ _
    apply eval_banachCoeff M ha j
    exact he.mono fun _ h => congrFun (congrArg Potentials.u h) x
  · funext i x
    let M : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L
      (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _)
    apply eval_banachCoeff M ha j
    exact he.mono fun _ h => congrFun (congrFun (congrArg Potentials.Y h) i) x

/-- Lifting the comparison of lower potential coefficients to the
joint ray of fields and potentials. -/
theorem coupled_lower {B : ℝ → FreeData s} {u v : ℝ → Unknown s} (hB : AnalyticAt ℝ B 0)
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) {j : ℕ}
    (he : ∀ i < j, readPotential (banachCoeff i u) = readPotential (banachCoeff i v)) :
    ∀ i < j, iteratedDeriv i (fun t => (B t, u t)) 0 =
      iteratedDeriv i (fun t => (B t, v t)) 0 := by
  intro i hi
  let fst : Coupled s →L[ℝ] FreeData s := ContinuousLinearMap.fst ℝ _ _
  let snd : Coupled s →L[ℝ] Unknown s := ContinuousLinearMap.snd ℝ _ _
  have h : banachCoeff i (fun t => (B t, u t)) = banachCoeff i (fun t => (B t, v t)) := by
    apply Prod.ext
    · exact (map_banachCoeff fst (hB.prod hu) i).trans (map_banachCoeff fst (hB.prod hv) i).symm
    · exact (map_banachCoeff snd (hB.prod hu) i).trans
        ((readPotential_injective s (he i hi)).trans (map_banachCoeff snd (hB.prod hv) i).symm)
  have hpos : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  exact smul_right_injective _ (inv_ne_zero hpos) h

end QG.Geometry
