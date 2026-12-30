import QG.Cutoffs.PaddedRaw
import QG.Oscillator.WallFamily
import QG.Cutoffs.SmoothProducts
import QG.Spectral.Weights

/-! Uniform graph comparison at one finite degree on compact families.
The change from number powers to energy powers is norm continuous.
We test on weighted Hermite vectors and use the finite expansion before
applying any linear extension, which need not be continuous. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral QG.Geometry

variable {H : Hilbert} {g s n d : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {Ω : Type} [TopologicalSpace Ω] {b : Series} {w : Wall}

structure FiniteFamily (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (b : Series) (d : ℕ) (w : Wall) (q : Ω → SymbolPoly (g+s))
    (A : Ω → ScalarModel.Oscillator H hbar g s) : Prop where
  model : ∀ θ, ∃ B r, FiniteModel hh B U b d w (q θ) r (A θ)
  coefficients : SymbolFamily (fun θ => Geometry.symbol (q θ))
  floor : ∃ σ : ℝ, 0 < σ ∧ ∀ θ, NumberFloor hh U 1 σ (q θ)

namespace FiniteFamily

variable {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {q : Ω → SymbolPoly (g+s)}
    {A : Ω → ScalarModel.Oscillator H hbar g s} (F : FiniteFamily hh U b d w q A)

include F in
theorem continuousBottom : Continuous (fun θ => (A θ).bottom) := by
  obtain ⟨σ,hσ,hf⟩ := F.floor
  have hw (θ) := (F.model θ).choose_spec.choose_spec.wall
  have hb (θ) := ((hf θ).wall b d w).bottom hσ (hw θ).onCore
  have hr := continuous_wall_resolvent (b := fun _ => b) (w := fun _ => w)
    hw F.coefficients continuous_const
  exact continuous_iff_continuousAt.mpr fun θ =>
    bottomFromNorm (hr.tendsto θ) (.of_forall hb) (hb θ)

private def coreStep (hbar : ℝ) (b : Series) (d : ℕ) (w : Wall) (p : SymbolPoly n)
    (e : ℝ) : CoreOp n :=
  polyQuant hbar (addWall b d w p) + ((1-e : ℝ) : ℂ) • 1

private theorem shiftedPower {B : Resolution g s} {p : SymbolPoly (g+s)}
    {r : H.E} {D : ScalarModel.Oscillator H hbar g s} (M : FiniteModel hh B U b d w p r D)
    (k : ℕ) (v : CorePoly (g+s)) :
    Graph (D.dyn.energy.power k) (core hh U v)
      (core hh U ((coreStep hbar b d w p D.bottom ^ k) v)) := by
  induction k generalizing v with
  | zero => rw [pow_zero,Module.End.one_apply]; exact (energy_zero _ _ _).mpr rfl
  | succ k ih =>
    let u := core hh U (polyQuant hbar (addWall b d w p) v)
    have he : Graph D.dyn.energy.operator (core hh U v) (u - D.bottom • core hh U v) := by
      rw [D.shifted,sub_add_cancel]
      exact M.wall.graph v
    rw [energy_succ D.dyn.positive,pow_succ,Module.End.mul_apply]
    refine ⟨_,he,?_⟩
    have hx : core hh U v + (u - D.bottom • core hh U v) =
        core hh U (coreStep hbar b d w p D.bottom v) := by
      rw [coreStep,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,
        map_smul,Complex.coe_smul]
      dsimp [u]
      module
    rw [hx]
    exact ih _

private theorem rightSymbol {P : Ω → PhasePoly n} (hp : SymbolFamily P)
    {Y : Ω → CoreOp n} (hy : ∀ L : CoreOp n →ₗ[ℂ] Op H, Continuous fun θ => L (Y θ))
    (L : CoreOp n →ₗ[ℂ] Op H) :
    Continuous fun θ => L (Y θ * weyl hbar (P θ)) := by
  induction hp with
  | term p hc =>
    simp only [map_smul,mul_smul_comm]
    exact hc.smul (hy (L.comp ((LinearMap.mul ℂ _).flip (weyl hbar p))))
  | add _ _ ha hb =>
    simp only [map_add,mul_add]
    exact ha.add hb

include F in
private theorem polynomialPower (k : ℕ) (L : CoreOp (g+s) →ₗ[ℂ] Op H) :
    Continuous fun θ => L (coreStep hbar b d w (q θ) (A θ).bottom ^ k) := by
  induction k generalizing L with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ k ih =>
    simp only [pow_succ,coreStep,addWall_quant] at ih ⊢
    simp only [polyQuant_eq_weyl] at ih ⊢
    simp only [mul_add,mul_smul_comm,mul_one,map_add,map_smul]
    have ha := rightSymbol (hbar := hbar) F.coefficients ih L
    have hb := ih (L.comp ((LinearMap.mul ℂ _).flip (weyl hbar (radiusSq (g+s) ^ (d/2+1)))))
    have he := Complex.continuous_ofReal.comp (continuous_const (y := (1:ℝ)) |>.sub F.continuousBottom)
    have hw := continuous_const (X := Ω) (y := ((w.val * b.wall d : ℝ) : ℂ))
    exact (ha.add (hw.smul hb)).add (he.smul (ih L))

private def columns (hh : 0 < hbar) (V : H.E ≃ₗᵢ[ℂ] Osc n) (j : ℕ) :
    Op H →ₗ[ℂ] (CorePoly n → H.E) where
  toFun T p := T (core hh V (weight hh V (powerWeight j) p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem separates (hh : 0 < hbar) (V : H.E ≃ₗᵢ[ℂ] Osc n) (j : ℕ) :
    Function.Injective (columns hh V j) := by
  intro T S he
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (occupationBasis hh V).dense_span)
  rintro _ ⟨m,rfl⟩
  have h := congrFun he (unitPoly hh V m)
  simp only [columns,LinearMap.coe_mk,AddHom.coe_mk,weight_unitPoly,map_smul,
    ← occupationBasis_apply] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (powerWeight_pos _ _).ne') h

private def actions (hh : 0 < hbar) (V : H.E ≃ₗᵢ[ℂ] Osc n) :
    CoreOp n →ₗ[ℂ] (CorePoly n → H.E) where
  toFun T p := core hh V (T p)
  map_add' T S := by ext p; exact map_add _ _ _
  map_smul' c T := by ext p; exact map_smul _ c _

include F in
theorem comparison (k : ℕ) : ∃ T : Ω → Op H, Continuous T ∧
    ∀ θ x y, Graph (numberOp hh U (k*(d/2+1))) x y →
      Graph ((A θ).dyn.energy.power k) x (T θ y) := by
  let j := k*(d/2+1)
  let R := inversePower (number hh U) j
  have he (θ) : ∃ T : Op H, ∀ x y, Graph (numberOp hh U j) x y →
      Graph ((A θ).dyn.energy.power k) x (T y) := by
    obtain ⟨_,_,hu⟩ := (F.model θ).choose_spec.choose_spec.energy_of_number k
    choose f hf _ using fun y => hu (R y) y
      ((inversePowerGraph (number_nonnegative hh U) (Nat.cast_nonneg j) _ _).mpr rfl)
    obtain ⟨T,hT⟩ := boundedOnRange (powerClosed _ _) (A := R) hf
    refine ⟨T,fun x y hx => ?_⟩
    rw [hT,← (inversePowerGraph (number_nonnegative hh U) (Nat.cast_nonneg j) _ _).mp hx]
    exact hf y
  choose T hT using he
  obtain ⟨L,hL⟩ := (columns hh U j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (separates hh U j))
  refine ⟨T,?_,hT⟩
  refine (F.polynomialPower k (L.comp (actions hh U))).congr fun θ => ?_
  have hθ : actions hh U (coreStep hbar b d w (q θ) (A θ).bottom ^ k) = columns hh U j (T θ) :=
    funext fun v => graphUnique (shiftedPower (F.model θ).choose_spec.choose_spec k v)
      (hT θ _ _ (numberOp_poly hh U j v))
  rw [LinearMap.comp_apply,hθ]
  exact LinearMap.congr_fun hL _

end FiniteFamily
end QG.Cutoffs
