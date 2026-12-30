import QG.ScalarModel.LabGeometry

/-! Volume III · Decay of a smooth periodic Schwartz profile is uniform on the circle, at
each fixed design. The priced orders in the two Fourier norms are independent of this
regularity. -/

noncomputable section
open scoped ContDiff
namespace QG.Canonical
open ScalarModel

/-- Use all joint derivatives, with polynomial weights only in space.
The zeroth power and the higher powers together allow Japanese brackets. -/
def Rapid (f : Periodic) : Prop :=
  ∀ k n : ℕ, ∃ C : ℝ, ∀ t x,
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry f) (t, x)‖ ≤ C

def CarrierDecay (u : CarrierData) : Prop :=
  ∀ i, Rapid (u.q i) ∧ Rapid (u.p i)

def CarrierInput (S Q A : ℝ) (u : CarrierData) : Prop :=
  ScalarModel.Oscillatory S Q A u ∧ CarrierDecay u

def RestartInput (S δ : ℝ) (u : CarrierData) : Prop :=
  ScalarModel.LowRestart S δ u ∧ CarrierDecay u

namespace Rapid

/-- Linear part of the inclusion of a physical slice. -/
def plane (Q : ℝ) : Space3 →L[ℝ] Four :=
  (Q • (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ)).prod (ContinuousLinearMap.id ℝ Space3)

variable {f : Periodic}

/-- The seminorms of every restriction are bounded uniformly in the
phase offset. Only the slope of the slice enters the chain rule. -/
theorem bounds (h : Rapid f) (reg : SmoothPeriodic f) (Q : ℝ) (k n : ℕ) :
    ∃ C : ℝ, ∀ t x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (alongCarrier Q t f) x‖ ≤ C := by
  obtain ⟨C, decay⟩ := h k n
  refine ⟨C * ‖plane Q‖ ^ n, fun t x => ?_⟩
  let F := Function.uncurry f
  let shift := fun z : Four => F ((t, 0) + z)
  have hs : ContDiff ℝ n shift :=
    (reg.2.1 n).comp (contDiff_const.add contDiff_id)
  have rest : alongCarrier Q t f = shift ∘ plane Q := by
    ext z
    simp [alongCarrier, shift, F, plane, EuclideanSpace.proj]
  rw [rest, (plane Q).iteratedFDeriv_comp_right hs x le_rfl]
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans ?_
  dsimp only [shift]
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [plane, F, EuclideanSpace.proj] using decay (t + Q * x 2) x

theorem trace (h : Rapid f) (reg : SmoothPeriodic f) (Q t : ℝ) :
    ∃ g : Test, (g : Function3) = alongCarrier Q t f := by
  have smooth : ContDiff ℝ ∞ (alongCarrier Q t f) := by
    apply (contDiff_infty.mpr reg.2.1).comp (f := fun x : Space3 => (t + Q * x 2, x))
    exact (contDiff_const.add (contDiff_const.mul
      (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ).contDiff)).prodMk contDiff_id
  refine ⟨⟨_, smooth, fun k n => ?_⟩, rfl⟩
  obtain ⟨C, bound⟩ := h.bounds reg Q k n
  exact ⟨C, bound t⟩

/-- Restricting the fast derivative gives the spatial derivative of
the trace. In particular the TT divergence uses the same slope. -/
theorem spatial (reg : SmoothPeriodic f) (Q t : ℝ) (i : Axis) :
    partialD (alongCarrier Q t f) i = alongCarrier Q t (modulationD Q f i) := by
  funext x
  let a := t + Q * x 2
  let F := Function.uncurry f
  let G := fderiv ℝ F (a, x)
  have dF : HasFDerivAt F G (a, x) := ((reg.2.1 1).differentiable (by decide) _).hasFDerivAt
  have d1 : HasFDerivAt (alongCarrier Q t f) (G.comp (plane Q)) x :=
    dF.comp (f := fun z : Space3 => (t + Q * z 2, z)) x
      ((((EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ).hasFDerivAt.const_mul Q).const_add t).prodMk
      (hasFDerivAt_id x))
  have d2 : HasFDerivAt (f a) (G.comp (ContinuousLinearMap.inr ℝ ℝ Space3)) x :=
    dF.comp x ((hasFDerivAt_const (𝕜 := ℝ) a x).prodMk (hasFDerivAt_id x))
  have d3 : HasFDerivAt (fun s => f s x) (G.comp (ContinuousLinearMap.inl ℝ ℝ Space3)) a :=
    dF.comp (f := fun z => (z, x)) a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (𝕜 := ℝ) x a))
  have split : plane Q (axis i) = ((0, axis i) : Four) + (kr i 2 * Q) • ((1, 0) : Four) := by
    by_cases hi : i = 2 <;> simp [hi, plane, axis, kr, EuclideanSpace.proj, Ne.symm]
  change fderiv ℝ (alongCarrier Q t f) x (axis i) =
    fderiv ℝ (f a) x (axis i) + kr i 2 * Q * deriv (fun s => f s x) a
  rw [d1.fderiv, ContinuousLinearMap.comp_apply, split, map_add, map_smul, d2.fderiv,
    d3.hasDerivAt.deriv]
  rfl

end Rapid

/-- Both slots at every component can be evaluated on the physical
slice. At the restart the zero harmonic is the slice with slope zero. -/
theorem CarrierDecay.physical {u : CarrierData} (h : CarrierDecay u) (Q t : ℝ) (i : Component) :
    ∃ q p : Test, (q : Function3) = alongCarrier Q t (u.q i) ∧
      (p : Function3) = alongCarrier Q t (u.p i) := by
  obtain ⟨q, hq⟩ := (h i).1.trace (u.regular i).1 Q t
  obtain ⟨p, hp⟩ := (h i).2.trace (u.regular i).2 Q t
  exact ⟨q, p, hq, hp⟩

/-- The physical tensor slots retain all three TT equations. -/
theorem physicalTT {F : Component → Periodic} {Q : ℝ}
    (reg : ∀ i, SmoothPeriodic (F i)) (h : DTT Q F) (t : ℝ) :
    let field := fun i j => alongCarrier Q t (F (tt i j))
    (∀ i j, field i j = field j i) ∧ (∑ i, field i i) = 0 ∧
      ∀ j, ∑ i, partialD (field i j) i = 0 := by
  obtain ⟨sym, tr, div⟩ := h
  refine ⟨fun i j => congrArg (alongCarrier Q t) (sym i j), ?_, fun j => ?_⟩
  · funext x
    simpa [Finset.sum_apply, alongCarrier] using congrFun (congrFun tr (t + Q * x 2)) x
  · funext x
    simp only [Rapid.spatial (reg _)]
    simpa [Finset.sum_apply, alongCarrier] using congrFun (congrFun (div j) (t + Q * x 2)) x

theorem RestartInput.physical {S δ : ℝ} {u : CarrierData} (h : RestartInput S δ u)
    (t : ℝ) (i : Component) :
    ∃ q p : Test, (q : Function3) = u.q i 0 ∧ (p : Function3) = u.p i 0 ∧
      (q : Function3) = u.q i t ∧ (p : Function3) = u.p i t := by
  obtain ⟨q,p,hq,hp⟩ := h.2.physical 0 0 i
  unfold alongCarrier at hq hp
  simp only [zero_mul, add_zero] at hq hp
  obtain ⟨a,b⟩ := h.1.2.2.1 i t
  exact ⟨q,p,hq,hp,hq.trans a.symm,hp.trans b.symm⟩

end QG.Canonical
