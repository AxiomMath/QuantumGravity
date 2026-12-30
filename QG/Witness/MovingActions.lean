import QG.Witness.DisplacedControl
import QG.Witness.PlacedResolution
import QG.Spectral.Continuous

/-! Moving labels, dates and increments after one registration.
A convergent parameter sequence may meet the imaginary boundary. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Cutoffs Recognition

theorem flightSequence {H : Hilbert} {M : ℕ → Spectrum H} {N : Spectrum H}
    (hbar : ℝ)
    (hr : ∀ x, Tendsto (fun i => (M i).bounded (inverseShift id) x)
      atTop (𝓝 (N.bounded (inverseShift id) x)))
    {p : ℕ → Date × ℝ} {t : Date × ℝ} (hp : Tendsto p atTop (𝓝 t))
    {u : ℕ → H.E} {v : H.E} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i => (M i).bounded (flightFactor (p i).1 hbar (p i).2) (u i))
      atTop (𝓝 (N.bounded (flightFactor t.1 hbar t.2) v)) := by
  let f (q : Date × ℝ) := flightFactor q.1 hbar q.2
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f flightFactor
    fun_prop
  let K := insert t (Set.range p)
  let q : ℕ → K := fun i => ⟨p i,Set.mem_insert_of_mem _ (Set.mem_range_self i)⟩
  let s : K := ⟨t,Set.mem_insert _ _⟩
  have hq : Tendsto q atTop (𝓝 s) := by
    rw [tendsto_subtype_rng]
    exact hp
  exact Spectral.boundedContinuousMoving hr hp.isCompact_insert_range hf
    zero_le_one (fun r _ x => flightBound r.1 hbar r.2 x) hq hu

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H} {X : ∀ i, Values (A.H i)}
    (h : WaitLimits A C J) {a : ℕ → A.grid.Index} (ha : Tendsto a atTop A.grid.tail)
include h ha

theorem movingFlight {p : ℕ → Date × ℝ} {t : Date × ℝ} (hp : Tendsto p atTop (𝓝 t))
    {u : ∀ i, (A.H (a i)).E} {v : C.H.E}
    (hu : Tendsto (fun i => J (a i) (u i)) atTop (𝓝 v)) :
    Tendsto (fun i => J (a i) (flight (A.osc (a i)).dyn (p i).1 (p i).2 (u i)))
      atTop (𝓝 (flight C.D t.1 t.2 v)) := by
  let _ := gridCountable A.grid
  let B i := (placedPVM (J (a i)) (A.osc (a i)).dyn.energy).spectral
  have hr (x) : Tendsto (fun i => (B i).bounded (inverseShift id) x)
      atTop (𝓝 (C.D.energy.bounded (inverseShift id) x)) := by
    simp only [B,placedBounded _ _ (inverseBB continuous_id)]
    exact (calculusLimits h.energy (inverseContinuous continuous_id) (inverseBB continuous_id) x).comp ha
  have he := flightSequence hbar hr hp hu
  exact he.congr fun i => transferBounded
    (placedLaw (J (a i)) (A.osc (a i)).dyn.energy) (flightBorel _ _ _) _

variable (hx : ∀ i, Runs (A.osc i).dyn (X i)) (hb : WordBounds A.grid.tail X)
    {p : ℕ → Label} {z : Label} (hp : Tendsto p atTop (𝓝 z))
include hx hb hp

theorem movingOnTranslate (g : Label) :
    Tendsto (fun i => J (a i) ((A.osc (a i)).dyn.S.act (.disp (p i))
      ((A.osc (a i)).dyn.displaced g))) atTop (𝓝 (C.D.S.act (.disp z) (C.D.displaced g))) := by
  let _ := gridCountable A.grid
  apply ((h.onTranslate (.disp z) g).comp ha).congr_dist
  simp only [Function.comp_apply,LinearIsometryEquiv.dist_map]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(ha.prodMk hp).eventually
    (hb.displacedNear hx (fun _ => oscillatorHalfStep _) g z hε)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm]
  exact hi

theorem movingKickStrong (x : C.H.E) :
    Tendsto (fun i => conjugate (J (a i)) ((A.osc (a i)).dyn.S.act (.disp (p i))) x)
      atTop (𝓝 (C.D.S.act (.disp z) x)) := by
  let V i := conjugate (J (a i)) ((A.osc (a i)).dyn.S.act (.disp (p i)))
  apply strongOnTotal (coreTotal C.core) V _ _ x
  intro g
  have he : Tendsto (fun i => V i (J (a i) ((A.osc (a i)).dyn.displaced g)))
      atTop (𝓝 (C.D.S.act (.disp z) (C.D.displaced g))) := by
    simp only [V,conjugate_apply]
    exact movingOnTranslate h ha hx hb hp g
  apply he.congr_dist
  simp only [LinearIsometryEquiv.dist_map]
  exact tendsto_iff_dist_tendsto_zero.mp ((h.translates g).comp ha)

theorem movingKick {u : ∀ i, (A.H (a i)).E} {v : C.H.E}
    (hu : Tendsto (fun i => J (a i) (u i)) atTop (𝓝 v)) :
    Tendsto (fun i => J (a i) ((A.osc (a i)).dyn.S.act (.disp (p i)) (u i)))
      atTop (𝓝 (C.D.S.act (.disp z) v)) := by
  apply (movingKickStrong h ha hx hb hp v).congr_dist
  simp only [← conjugate_apply,LinearIsometryEquiv.dist_map,dist_comm v]
  exact tendsto_iff_dist_tendsto_zero.mp hu

theorem movingField :
    CharLimits (fun i => (A.osc (a i)).dyn.field (p i)) (C.D.field z) (fun i => J (a i)) atTop := by
  intro x t
  simp only [fieldLaw]
  exact ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ)
    (movingKickStrong h ha hx hb (hp.const_smul t) x)).congr fun i => transportedInner (J (a i)) _ _

end QG.Witness
