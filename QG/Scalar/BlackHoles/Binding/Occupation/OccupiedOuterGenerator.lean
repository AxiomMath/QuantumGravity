import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterRead

/-! Factorization of the wide ordered read on a masked basis pair. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedOuterGenerator

open MovingFillingFamilies (Family ActiveCell RowCell rowCell)
open MovingFieldGenerators (Base Ordered generatorRead generatorRead_ae measurable_generatorRead)
open MovingFieldBridge (bridge physical ae_shell_iff)
open MovingCellInternal (Allowed split basis)
open MovingFibreSupport (complementProfile)
open OccupiedOuterRead (Sections)
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

set_option maxHeartbeats 1500000

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    {m : ℕ} {N : RowCell m → ℕ}

/-- The complementary coefficient uses the physical hard energy and the
hard-plus-filling momentum to evaluate the mask and the signed phase. -/
def profile (F : Family p C τ m N) (a : ActiveCell m) (c : Constants) (first : ℕ)
    (s : Set Base) (i : Allowed (N (rowCell a))) (l : ℕ)
    (q : Shell a.val.hardCount × Shell l) (ρ : Spins l) : ℂ :=
  let z : Base := (Body.energy c q.1, Body.momentum c q.1 + Body.momentum c q.2)
  if z ∈ s ∧ a.val.fibreDomain first z.1 z.2 then
    a.val.phase b.b z.1 * complementProfile F a c i (q.1, ⟨l,q.2,ρ⟩)
  else 0

section Graph

variable {c : Constants} (x : Realized c) (F : Family p C τ m N) (a : ActiveCell m)
    {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

local notation "B" => bridge (first := first) x F a hN hmargin
local notation "base" => (volume : Measure Base)

private theorem graph_indicator (t : x.H.E) (i : Allowed (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : base s ≠ ∞) :
    let I : Sections x.H (N (rowCell a)) :=
      indicatorConstLp 2 hs hν ((split x.H _).pair t (basis _ i))
    ((B).read I : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure] fun ze =>
      if ze.1 ∈ s then generatorRead (first := first) x F a t i ze else 0 := by
  let X := MovingFieldGenerators.product (first := first) x a hN
  let v : X.internal.E := X.split.pair t (X.basis i)
  let I : Lp (MovingFieldGenerators.product (first := first) x a hN).internal.E 2 base :=
    indicatorConstLp 2 hs hν v
  let G (ze : Base × Ordered a.val) : ℂ :=
    if ze.1 ∈ s then generatorRead (first := first) x F a t i ze else 0
  have hG : Measurable G :=
    Measurable.ite (hs.preimage measurable_fst)
      (measurable_generatorRead (first := first) x F a t i) measurable_const
  change ((B).read I : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure] G
  apply (B).ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable ((B).read I)).measurable hG)
  have hI : I =ᵐ[base] s.indicator (fun _ => v) := indicatorConstLp_coeFn
  filter_upwards [(B).slices I, hI] with z hz hi
  by_cases hz' : z ∈ s
  · rw [hi, Set.indicator_of_mem hz'] at hz
    have hgen := generatorRead_ae (first := first) x F a hN hmargin t i z
    change (fun e => generatorRead (first := first) x F a t i (z,e)) =ᵐ[occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
      MovingFieldGenerators.localRead (first := first) x F a hN hmargin z v at hgen
    exact hz.trans (hgen.symm.mono (fun e he => by simpa only [G, ite_eq_left hz'] using he))
  · rw [hi, Set.indicator_of_notMem hz', map_zero] at hz
    exact hz.trans ((Lp.coeFn_zero ℂ 2 _).mono
      (fun e he => by simpa only [G, ite_eq_right hz', Pi.zero_apply] using he))

/-- On the masked basis pair the actual wide raw read factors into its
travelling wave and a complementary coefficient independent of the travelling state. -/
theorem raw_product (t : x.H.E) (i : Allowed (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : base s ≠ ∞) (n l : ℕ) :
    let I : Sections x.H (N (rowCell a)) :=
      indicatorConstLp 2 hs hν ((split x.H _).pair t (basis _ i))
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
        ∀ σ : Spins n, ∀ ρ : Spins l,
          OccupiedOuterRead.raw (first := first) x F a hN hmargin I n l q σ ρ =
            x.F.wave n t q.1 σ * profile F a c first s i l q.2 ρ := by
  let I : Sections x.H (N (rowCell a)) :=
    indicatorConstLp 2 hs hν ((split x.H _).pair t (basis _ i))
  have hg := (B).physicalLaw.quasiMeasurePreserving.ae
    (graph_indicator (first := first) x F a hN hmargin t i hs hν)
  have hb := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro σ
  apply ae_all_iff.mpr
  intro ρ
  have ht : ∀ᵐ k : Shell n ∂volume, OccupationRead.read x t ⟨n,k,σ⟩ = x.F.wave n t k σ :=
    ae_occupation_iff.mp (OccupationRead.read_ae x t) ⟨n,σ⟩
  have ht' : ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
        OccupationRead.read x t ⟨n,q.1,σ⟩ = x.F.wave n t q.1 σ :=
    Measure.quasiMeasurePreserving_fst.ae ht
  filter_upwards [OccupiedOuterRead.raw_ae (first := first) x F a hN hmargin I σ ρ, hb σ ρ, ht']
    with q hr hg ht
  refine hr.trans (hg.trans ?_)
  let z : Base := (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2)
  let d := complementProfile F a c i (q.2.1, ⟨l,q.2.2,ρ⟩)
  change (if z ∈ s then
    if a.val.fibreDomain first z.1 z.2 then
      a.val.phase b.b z.1 * (OccupationRead.read x t ⟨n,q.1,σ⟩ * d)
    else 0
  else 0) = x.F.wave n t q.1 σ *
    (if z ∈ s ∧ a.val.fibreDomain first z.1 z.2 then a.val.phase b.b z.1 * d else 0)
  rw [ht]
  by_cases hz : z ∈ s
  · by_cases hd : a.val.fibreDomain first z.1 z.2
    · simp only [hz, hd, and_self, ite_true]
      exact mul_left_comm _ _ _
    · simp [hz, hd]
  · simp [hz]

end Graph

variable (F : Family p C τ m N) (a : ActiveCell m) (c : Constants) (first : ℕ)

/-- A nonzero complementary coefficient has no low-band momenta and
uses exactly the prescribed filling occupation. -/
theorem profile_support (h10 : 10 ≤ a.val.scaleIndex) (s : Set Base)
    (i : Allowed (N (rowCell a))) (l : ℕ) (q : Shell a.val.hardCount × Shell l) (ρ : Spins l)
    (hn : profile F a c first s i l q ρ ≠ 0) :
    (∀ j, frequency c (q.1 j) ∉ Body.low a.val.scale) ∧
    (∀ j, frequency c (q.2 j) ∉ Body.low a.val.scale) ∧
    l = MovingFilling.size a.val := by
  let e : Ordered a.val := (⟨0,0,fun _ => sc⟩,q.1,⟨l,q.2,ρ⟩)
  let z := (physical c a.val e).1
  change (if z ∈ s ∧ a.val.fibreDomain first z.1 z.2 then
    a.val.phase b.b z.1 * complementProfile F a c i e.2 else 0) ≠ 0 at hn
  split at hn
  · rename_i hz
    exact OccupiedOuterSupport.complementProfile_support F a (e := e) h10 hz.2
      ⟨i, fun hi => hn (by rw [hi, mul_zero])⟩
  · exact (hn rfl).elim

/-- The complementary coefficient vanishes on every other filling occupation. -/
theorem profile_vanishes (h10 : 10 ≤ a.val.scaleIndex) (s : Set Base)
    (i : Allowed (N (rowCell a))) (l : ℕ) (hl : l ≠ MovingFilling.size a.val)
    (q : Shell a.val.hardCount × Shell l) (ρ : Spins l) :
    profile F a c first s i l q ρ = 0 := by
  by_contra hn
  exact hl (profile_support F a c first h10 s i l q ρ hn).2.2

end QG.Scalar.Binding.OccupiedOuterGenerator
