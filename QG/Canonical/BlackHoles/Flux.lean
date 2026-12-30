import QG.Canonical.BlackHoles.ClockReadings

/-! Event probabilities may be given up to a null set of ages that depends on the event.
Continuity is needed only after integration. -/
noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace QG.Canonical.BH.IdleLaw
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

theorem integratedUnique {f g : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry f)) (hg : Integrable (Function.uncurry g))
    (cf : Continuous (fun t => ∫ a, f a t)) (cg : Continuous (fun t => ∫ a, g a t))
    (events : ∀ U : Set ℝ, MeasurableSet U → ∀ᵐ a ∂volume, ∫ t in U, f a t = ∫ t in U, g a t) :
    (fun t => ∫ a, f a t) = fun t => ∫ a, g a t := by
  apply (cf.ae_eq_iff_eq volume cg).mp
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf.integral_prod_right
    hg.integral_prod_right ?_
  intro U hU _
  have sub : (volume : Measure ℝ).prod (volume.restrict U) ≤
      (volume : Measure ℝ).prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  rw [← integral_integral_swap (hf.mono_measure sub), ← integral_integral_swap (hg.mono_measure sub)]
  exact integral_congr_ae (events U hU)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {L : Chart D} {N : Link D L} {A : Occupation B} {i : Bool} {R : ℝ}
  {h : R ≥ A.first} {Z : Sorted N A i h}

theorem oldFlux_unique (O P : HistoryRead Z) (v : Letters.E)
    (events : ∀ s ∈ Z.settings, ∀ U : Set ℝ, MeasurableSet U →
      ∀ᵐ a ∂volume, ∫ t in U, O.density s v a t = ∫ t in U, P.density s v a t) :
    oldFlux O v = oldFlux P v := by
  funext t
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hf, _, cf⟩ := O.regular s hs v
  obtain ⟨hg, _, cg⟩ := P.regular s hs v
  exact congrFun (integratedUnique hf hg cf cg (events s hs)) t


/-- The same optics and lines determine the quadratic observables on the total coherent
family, hence on the whole carrier. -/
theorem uniqueOptics {n : ℕ} {q : Amp → Amp → ℂ} {D E : Op x.H}
    (hd : quadratic x n q D) (he : quadratic x n q E) : D = E := by
  apply ContinuousLinearMap.ext_on x.F.total
  rintro _ ⟨g,hg,rfl⟩
  have eq : innerSL ℂ (D (x.F.expVec g)) = innerSL ℂ (E (x.F.expVec g)) := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨u,hu,rfl⟩
    simp only [innerSL_apply_apply, ← inner_conj_symm (D _) (x.F.expVec u),
      ← inner_conj_symm (E _) (x.F.expVec u), hd.2 u g hu hg, he.2 u g hu hg]
  exact ext_inner_right ℂ (fun v => DFunLike.congr_fun eq v)

theorem sameFlux (O P : HistoryRead Z) (path : O.optics = P.optics)
    (lines : O.lines = P.lines) (v : Letters.E) : oldFlux O v = oldFlux P v := by
  apply oldFlux_unique O P v
  intro s hs U hU
  obtain ⟨Q,hQ,restore⟩ := O.restore s hs U hU
  obtain ⟨W,hW,other⟩ := P.restore s hs U hU
  rw [path, lines] at hQ
  have eq : Q = W := funext fun a => uniqueOptics (hQ a) (hW a)
  rw [eq] at restore
  filter_upwards [restore v, other v] with a ha hb using ha.trans hb.symm

/-- A record charges the partner once, at the first downward crossing,
including a jump onto the threshold itself. -/
theorem gridStep_price (s : Live B) (P : Opening B s.val) (u : Record (s := s) P)
    (hs : 0 ≤ spacing s.val) (a : ℕ) :
    gridStep s P u a = bodyPrice P (u.m a) - bodyPrice P (u.m (a+1)) := by
  have dec : mass s.val (u.m a) =
      mass s.val (u.m (a+1)) + mass s.val (index (u.emitted a)) := by
    rw [← u.down a]
    simp only [ScalarModel.BH.IdleLaw.mass, Nat.cast_add, add_mul]
  have nonneg : 0 ≤ mass s.val (index (u.emitted a)) :=
    mul_nonneg (Nat.cast_nonneg _) hs
  have le : mass s.val (u.m (a+1)) ≤ mass s.val (u.m a) := by linarith
  dsimp [gridStep, bodyPrice]
  by_cases hi : threshold s.val < mass s.val (u.m a)
  · by_cases low : mass s.val (u.m (a+1)) ≤ threshold s.val
    · rw [ite_eq_left ⟨hi,low⟩, ite_eq_left hi, ite_eq_right low.not_gt, dec]
      ring
    · rw [ite_eq_right (fun h => low h.2), ite_eq_left hi, ite_eq_left (lt_of_not_ge low), dec]
      ring
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi, ite_eq_right (le.trans (le_of_not_gt hi)).not_gt, dec]
    ring

theorem gridEnergy_price (s : Live B) (P : Opening B s.val) (u : Record (s := s) P)
    (hs : 0 ≤ spacing s.val) (high : threshold s.val < mass s.val P.initial) :
    gridEnergy s P u = mass s.val P.initial + P.d.partner := by
  have low : 0 ≤ threshold s.val := by unfold threshold r; positivity
  unfold gridEnergy
  simp_rw [gridStep_price s P u hs]
  rw [Finset.sum_range_sub' (fun n => bodyPrice P (u.m n)), u.finish, u.initial]
  simp only [bodyPrice, ite_eq_left high]
  simp [ScalarModel.BH.IdleLaw.mass, low.not_gt]

end QG.Canonical.BH.IdleLaw
