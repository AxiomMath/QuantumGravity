import QG.Scalar.Geometry.ForwardRates.ForwardFourGraphBounds
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardTaylorRows

/-! Transfer independent-variable ADM bounds through the completed graph
to the existing physical order-three Taylor forcing consumer. -/

noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet

namespace UniformFrechetBounds

/-- One uniform bound for each family controls their pointwise compositions
when the inner member maps the specified domain into the outer domain. -/
theorem comp_family
    {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {U : Set E} {V : Set F} {f : ι → E → F} {g : ι → F → G}
    (hf : UniformFrechetBounds n U f) (hg : UniformFrechetBounds n V g)
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V) (hMap : ∀ i, MapsTo (f i) U V) :
    UniformFrechetBounds n U (fun i => g i ∘ f i) := by
  obtain ⟨C,hC,hGc⟩ := hg.bounds
  obtain ⟨D,hD,hFc⟩ := hf.bounds
  let R := max 1 D
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨fun i => (hg.smooth i).comp (hf.smooth i) (hMap i),
    (n.factorial : ℝ) * C * R^n, by positivity, fun i x hx k hk => ?_⟩
  have hb := norm_iteratedFDerivWithin_comp_le (hg.smooth i) (hf.smooth i) (n := k)
    (by exact_mod_cast hk) hV hU (hMap i) hx
    (fun j hj => hGc i (f i x) (hMap i hx) j (hj.trans hk))
    (D := R) (fun j hj hjk => (hFc i x hx j (hjk.trans hk)).trans
      ((le_max_right _ _).trans (by simpa only [pow_one] using pow_le_pow_right₀ hR hj)))
  have hn : (k.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hn hC) (pow_le_pow_right₀ hR hk)
    (by positivity) (by positivity))

/-- Retain the free variable along with the auxiliary graph. -/
theorem graph
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {r : ℝ} {f : ι → E → F} (hf : UniformFrechetBounds n (ball 0 r) f) :
    UniformFrechetBounds n (ball 0 r) (fun i x => (x,f i x)) := by
  have hU : UniqueDiffOn ℝ (ball (0 : E) r) := isOpen_ball.uniqueDiffOn
  have hId := UniformFrechetBounds.affine (n := n) (r := r) (ι := ι) (A := 0)
    le_rfl (fun _ => (0 : E)) (fun _ => norm_zero.le) (ContinuousLinearMap.id ℝ E)
  have hLeft := hId.clm hU (ContinuousLinearMap.inl ℝ E F)
  have hRight := hf.clm hU (ContinuousLinearMap.inr ℝ E F)
  have he (i : ι) (x : E) : (x,0) + (0,f i x) = (x,f i x) :=
    Prod.ext (add_zero _) (zero_add _)
  simpa only [Function.comp_apply, id_apply, zero_add, inl_apply, inr_apply, he]
    using hLeft.add hRight hU

end UniformFrechetBounds

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 800000 in
/-- A uniformly twice differentiable ADM row map in independent free
and auxiliary variables supplies the phase-only bound on the completed
stationary graph. The physical equation using those rows is separate. -/
theorem radial_forward_orderThree_graph_velocity_bounds {ι : Type*} {r R : ℝ}
    (Z : ι → Phase → AuxiliarySlot → ScalarCompletion 4)
    (V : ι → StrongPhaseFourParameter → RadialEnergySlot 3 → SpatialL2)
    (hZ : UniformFrechetBounds 2 (ball 0 r) Z)
    (hV : UniformFrechetBounds 2 (ball 0 R) V)
    (hMap : ∀ (i : ι) x, x ∈ ball 0 r → (x,Z i x) ∈ ball (0 : StrongPhaseFourParameter) R) :
    ∃ C ≥ (0 : ℝ), ∀ (i : ι) p, p ∈ ball (0 : Phase) r →
      let F (x : Phase) := V i (x,Z i x)
      DifferentiableAt ℝ F p ∧ DifferentiableAt ℝ (fderiv ℝ F) p ∧
        ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C := by
  have h := hZ.graph.comp_family hV isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
    (fun i _ hx => hMap i _ hx)
  obtain ⟨C,hC,hB⟩ := h.bounds
  refine ⟨C,hC,fun i p hp => ?_⟩
  have hD := (h.smooth i).contDiffAt (isOpen_ball.mem_nhds hp)
  refine ⟨hD.differentiableAt (by decide), (hD.fderiv_right_succ (n := 1)).differentiableAt_one, ?_⟩
  have hh := hB i p hp 2 le_rfl
  rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball hp,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hh

set_option maxHeartbeats 1200000 in
/-- Supply the order-three row consumer from uniform derivatives in the
independent variables and on the stationary graph. The equation premise
identifies the actual accepted trajectory with the completed ADM rows. -/
theorem radial_forward_orderThree_rows_of_graph_velocity
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) {a T r R L : ℝ} (hr : 0 < r)
    (input u : ℝ → Amp) (state rate linear : ℝ → RadialEnergySlot 3 → SpatialL2)
    (Z : ℝ → Phase → AuxiliarySlot → ScalarCompletion 4)
    (V : ℝ → StrongPhaseFourParameter → RadialEnergySlot 3 → SpatialL2)
    (hZ : UniformFrechetBounds 2 (ball 0 r) (fun s : Icc (-T) T => Z s))
    (hV : UniformFrechetBounds 2 (ball 0 R) (fun s : Icc (-T) T => V s))
    (hMap : ∀ s ∈ Icc (-T) T, ∀ x ∈ ball (0 : Phase) r,
      (x,Z s x) ∈ ball (0 : StrongPhaseFourParameter) R)
    (hInput : ∀ s ∈ Icc (-T) T, X 4 (input s) ∧ coordinates 4 (input s) ∈ ball (0 : Phase) r)
    (hPath : ∀ s ∈ Icc (-T) T, ∀ i,
      RadialForwardWeakSlope (fun t => state t i) (rate s i) s ∧
        ⇑(state s i) =ᵐ[volume] radialForwardProfile A (a+s) (u s) i)
    (hSpatial : ∀ s ∈ Icc (-T) T, ∀ i : RadialEnergySlot 3,
      ContDiff ℝ 1 (radialForwardProfile A (a+s) (u s) i) ∧
        ∀ k, MemLp (partialD (radialForwardProfile A (a+s) (u s) i) k) 2 volume)
    (hLinear : ∀ s ∈ Icc (-T) T, (∑ i, ‖linear s i‖ ^ 2) ≤ L * (∑ i, ‖state s i‖ ^ 2))
    (hEquation : ∀ s ∈ Icc (-T) T, ∀ i,
      let F (x : Phase) := V s (x,Z s x)
      let p := coordinates 4 (input s)
      let force := F p - F 0 - fderiv ℝ F 0 p
      ⇑(rate s i) =ᵐ[volume] fun x => (linear s i + force i) x +
        ∑ k, ∑ j, radialForwardPrincipal A (a+s) (by decide : 3 ≤ 6) k x i j *
          partialD (radialForwardProfile A (a+s) (u s) j) k x) :
    ∃ C ≥ (0 : ℝ), Nonempty (RadialForwardRowsOn A a T
      (2 * max L ((Fintype.card (RadialEnergySlot 3) : ℝ) * C ^ 2))
      (by decide : 3 ≤ 6) u (fun s => xNorm 4 (input s) ^ 4)) := by
  obtain ⟨C,hC,hBound⟩ := radial_forward_orderThree_graph_velocity_bounds
    (fun s : Icc (-T) T => Z s) (fun s : Icc (-T) T => V s) hZ hV
    (fun s x hx => hMap s s.2 x hx)
  exact ⟨C,hC,⟨radialForwardRowsOfTaylorVelocity A hr hC (by decide : 3 ≤ 6)
    input u state rate linear (fun s x => V s (x,Z s x))
    hInput hPath hSpatial hLinear (fun s hs p hp => hBound ⟨s,hs⟩ p hp) hEquation⟩⟩

end QG.Scalar.Geometry.Dirichlet
