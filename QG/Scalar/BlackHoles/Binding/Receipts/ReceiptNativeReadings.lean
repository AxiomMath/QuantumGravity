import QG.Canonical.BlackHoles.NativeExchange
import QG.Scalar.Integration.Operations.Paid
import QG.Recognition.Transport
import QG.Recognition.Weak

/-! Both native receipt inputs and their fixed-ceiling readings on one count rectangle. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Binding.ReceiptNativeReadings

open QG.ScalarModel QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Witness QG.Cutoffs
open QG.Canonical QG.Canonical.ExchangeAdmission

variable {c : Constants} {x : Realized c} {F : QG.ScalarModel.BH.Barrier} {R T a b : ℝ}
  {s : Span F} {L : Catch s R T a b} {H : Harmonics}

private abbrev gauge (bg bs : ℕ) := levelArray x.Q.cutoff bg bs

private theorem field_eq_carry (i : Native.Index x) (cap : ℝ) :
    NativeExchange.field i cap = carry (x.Q.embed i.site)
      (i.energy.bounded (fun e => (ChargeCeilings.Kind.positive.cap cap e : ℂ))) := by
  unfold NativeExchange.field isometry oneKraus carry includeOp
  let E := x.Q.embed i.site
  have h₁ : E.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      E.toLinearIsometry.toContinuousLinearMap := E.symm.adjoint_eq_symm
  have h₂ : E.toLinearIsometry.toContinuousLinearMap.adjoint =
      E.symm.toLinearIsometry.toContinuousLinearMap := E.adjoint_eq_symm
  rw [show (x.Q.embed i.site) = E from rfl, h₁, h₂, ContinuousLinearMap.comp_assoc]

private theorem includedField_tendsto (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (bg bs : ℕ) (cap : ℝ) (v : x.H.E) :
    Tendsto (fun i : (gauge (x := x) bg bs).grid.Index =>
      NativeExchange.field (⟨bg, bs, i⟩ : Native.Index x) cap v)
      (gauge (x := x) bg bs).grid.tail
      (𝓝 (x.D.energy.bounded (fun e => (ChargeCeilings.Kind.positive.cap cap e : ℂ)) v)) := by
  let A := gauge (x := x) bg bs
  let U : ∀ i, Unitary (A.H i) x.H := fun i => x.Q.embed (site i.setting)
  let g : ℝ → ℂ := fun e => (ChargeCeilings.Kind.positive.cap cap e : ℂ)
  have hc : Continuous g :=
    Complex.continuous_ofReal.comp (ChargeCeilings.Kind.positive.cap_continuous cap)
  have hb : IsBoundedBorel g := ChargeCeilings.Kind.positive.cap_borel cap
  have hl := includedWord (allLevelsOfFit fit bg bs).simultaneous.2.2.1.products
    [.energy g hc hb] v
  refine hl.congr ?_
  intro i
  change includeOp (asIso U i) ((A.osc i).dyn.energy.bounded g) v =
    NativeExchange.field (⟨bg, bs, i⟩ : Native.Index x) cap v
  rw [field_eq_carry]
  rfl

private theorem includedField_bound (bg bs : ℕ) (cap : ℝ)
    (i : (gauge (x := x) bg bs).grid.Index) :
    ‖NativeExchange.field (⟨bg, bs, i⟩ : Native.Index x) cap‖ ≤ max 0 cap := by
  let A := gauge (x := x) bg bs
  let U : ∀ i, Unitary (A.H i) x.H := fun i => x.Q.embed (site i.setting)
  let g : ℝ → ℂ := fun e => (ChargeCeilings.Kind.positive.cap cap e : ℂ)
  have h : NativeExchange.field (⟨bg, bs, i⟩ : Native.Index x) cap =
      includeOp (asIso U i) ((A.osc i).dyn.energy.bounded g) := by
    rw [field_eq_carry]
    rfl
  rw [h]
  exact (includeBound _ _).trans
    (boundedNorm _ (ChargeCeilings.Kind.positive.cap_borel cap) (le_max_left _ _)
      (fun e => by simpa only [g, Complex.norm_real, Real.norm_eq_abs] using
        ChargeCeilings.Kind.positive.cap_bound cap e))

private theorem countLimit_tendsto {K : Type*} [PseudoMetricSpace K]
    {u : Native.Index x → K} {v : K} (h : NativeBare.CountLimit u v) (bg bs : ℕ) :
    Tendsto (fun i : (gauge (x := x) bg bs).grid.Index => u ⟨bg, bs, i⟩)
      (gauge (x := x) bg bs).grid.tail (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Ng, Ns, hN⟩ := h ε hε bg bs
  apply (gauge (x := x) bg bs).grid.rectangle.mpr
  exact ⟨max Ng Ns, fun i hg hs => hN i
    ((le_max_left Ng Ns).trans hg) ((le_max_right Ng Ns).trans hs)⟩

private theorem readingLimits (W : Swap x H L) (physical : Bool)
    (fit : FullFit x.Q.cutoff x.C x.Q.embed) (P : Op x.H)
    (cap : ℝ) (bg bs : ℕ) {z : Native.Index x → x.H.E} {v : x.H.E}
    (hz : NativeBare.CountLimit z v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (gauge (x := x) bg bs).grid.tail,
      let y := W.finish physical v
      let w := W.finish physical (z ⟨bg, bs, i⟩)
      let g := fun e => (ChargeCeilings.Kind.positive.cap cap e : ℂ)
      let pressure := W.kit.split.left.pull P
      let mem := W.kit.split.right.pull (W.kit.A.bounded g)
      ‖w - y‖ < ε ∧ ‖ev w pressure - ev y pressure‖ < ε ∧
        ‖W.kit.split.left.pull (NativeExchange.field ⟨bg, bs, i⟩ cap) w -
          W.kit.split.left.pull (x.D.energy.bounded g) y‖ < ε ∧
        ‖mem w - mem y‖ < ε := by
  let A := gauge (x := x) bg bs
  let y := W.finish physical v
  let w := fun i : A.grid.Index => W.finish physical (z ⟨bg, bs, i⟩)
  let pressure := W.kit.split.left.pull P
  let g := fun e => (ChargeCeilings.Kind.positive.cap cap e : ℂ)
  let mem := W.kit.split.right.pull (W.kit.A.bounded g)
  let K := fun i : A.grid.Index =>
    W.kit.split.left.pull (NativeExchange.field ⟨bg, bs, i⟩ cap)
  let D := W.kit.split.left.pull (x.D.energy.bounded g)
  have hw : Tendsto w A.grid.tail (𝓝 y) := by
    simpa only [w, y, Function.comp_def, finishIso_apply] using
      ((finishIso W physical).continuous.tendsto v).comp (countLimit_tendsto hz bg bs)
  have hp : Tendsto (fun i => ev (w i) pressure) A.grid.tail (𝓝 (ev y pressure)) :=
    hw.inner ((pressure.continuous.tendsto y).comp hw)
  have hm : Tendsto (fun i => mem (w i)) A.grid.tail (𝓝 (mem y)) :=
    (mem.continuous.tendsto y).comp hw
  have hK : ∀ u, Tendsto (fun i => K i u) A.grid.tail (𝓝 (D u)) :=
    normalStrong W.kit.split.left.toOperation (includedField_bound bg bs cap)
      (includedField_tendsto fit bg bs cap)
  have hk : Tendsto (fun i => K i (w i)) A.grid.tail (𝓝 (D y)) :=
    movingInput (fun i => (pullNorm _ _).trans (includedField_bound bg bs cap i)) hK hw
  filter_upwards [Metric.tendsto_nhds.mp hw ε hε, Metric.tendsto_nhds.mp hp ε hε,
    Metric.tendsto_nhds.mp hk ε hε, Metric.tendsto_nhds.mp hm ε hε] with i h₁ h₂ h₃ h₄
  change dist (w i) y < ε at h₁
  change dist (ev (w i) pressure) (ev y pressure) < ε at h₂
  change dist (K i (w i)) (D y) < ε at h₃
  change dist (mem (w i)) (mem y) < ε at h₄
  rw [dist_eq_norm] at h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- The terminal swap and bounded comparison data suffice for all four
native receipt readings at any fixed charge ceiling. The loaded and blank
branches use one pair of count floors and every eligible degree and wall. -/
theorem readings_of_fit (W : Swap x H L) (physical : Bool)
    (fit : FullFit x.Q.cutoff x.C x.Q.embed) (P : Op x.H)
    (u : x.H.E) (load : Native.Index x → x.H.E)
    (hload : NativeBare.CountLimit load u)
    (hblank : NativeBare.CountLimit NativeBare.vacuum x.o) :
    NativeExchange.readings W physical u load P := by
  intro cap ε hε bg bs
  obtain ⟨N, hN⟩ := (gauge (x := x) bg bs).grid.rectangle.mp
    ((readingLimits W physical fit P cap bg bs hload ε hε).and
      (readingLimits W physical fit P cap bg bs hblank ε hε))
  refine ⟨N, N, fun i hg hs v z hv => ?_⟩
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hN i hg hs).1
  · exact (hN i hg hs).2

/-- The original fitted launches and bare vacuum supply both input limits on
any dated receipt, with the same installed charge ceiling on both outputs. -/
theorem bareReadings_of_fit {w : Field x} {J : ℝ} {f : Factors x} (B : Canonical.BH.System w f J F)
    (W : Swap x H L) (physical : Bool) (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (P : Op x.H) (pulse : Bool) (t : ℝ) (hR : 0 < R) (launch : NativeBare.OnSystem B) :
    NativeExchange.readings W physical (Canonical.BH.actual B.pair w pulse R t)
      (NativeBare.actual B pulse R t) P := by
  apply readings_of_fit W physical fit P
  · exact (launch.launches pulse R hR t).map
      continuous_fst.continuousAt
  · intro ε hε bg bs
    have hg := (allLevelsOfFit fit bg bs).simultaneous.2.2.1.grounds
    obtain ⟨N, hN⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp
      (Metric.tendsto_nhds.mp hg ε hε)
    exact ⟨N, N, fun i hi hj => hN i hi hj⟩

end QG.Scalar.Binding.ReceiptNativeReadings
