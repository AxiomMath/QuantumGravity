import QG.Witness.CountableRegistration
import QG.Approximation.Regulators.BoxMajorants
import QG.Approximation.Symbols.Columns

/-! Choose a single registration at every shaped site before varying
either box radius. An old placement is used to prove eventual success.
Its dependence on the shape parameters is arbitrary. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel QG.Approximation

abbrev SiteMap (H : Hilbert) := ∀ s : Site, Unitary (oscillatorSpace (s.g+s.s)) H

structure BorelPlacement {H : Hilbert} (V : SiteMap H) where
  maps : ∀ A : Counts, ℕ × ℕ → Unitary (oscillatorSpace (A.g+A.s)) H
  code : Site → ℕ × ℕ
  measurable : ∀ A : Counts, ∀ a b, Measurable fun θ : Box a b => code (A.box θ)
  specified : ∀ s, V s = maps (counts s) (code s)

variable {H K : Hilbert} {V : SiteMap H}

namespace BorelPlacement
variable (B : BorelPlacement V)

def post (B : BorelPlacement V) (U : Unitary H K) :
    BorelPlacement (H := K) (fun s => (V s).trans U) where
  maps A n := (B.maps A n).trans U
  code := B.code
  measurable := B.measurable
  specified s := congrArg (fun W => W.trans U) (B.specified s)

variable {Y : Type} [MeasurableSpace Y] (A : Counts) {a b : ℕ}
    {θ : Y → Box a b} (hθ : Measurable θ)
include B hθ

theorem forward {v : Y → (oscillatorSpace (A.g+A.s)).E} (hv : StronglyMeasurable v) :
    StronglyMeasurable fun y => V (A.box (θ y)) (v y) :=
  readRegistration (T := fun t => V (A.box t)) (B.measurable A a b) (B.maps A)
    (fun t => B.specified (A.box t)) hθ hv

theorem backward {v : Y → H.E} (hv : StronglyMeasurable v) :
    StronglyMeasurable (β := (oscillatorSpace (A.g+A.s)).E)
      fun y => (V (A.box (θ y))).symm (v y) :=
  readRegistration (T := fun t => (V (A.box t)).symm) (B.measurable A a b)
    (fun n => (B.maps A n).symm)
    (fun t => congrArg LinearIsometryEquiv.symm (B.specified (A.box t))) hθ hv

end BorelPlacement

theorem registerShapes (J : ℕ → ℕ → ℕ)
    (x : ∀ s : Site, ℕ → (oscillatorSpace (s.g+s.s)).E) (w : ℕ → H.E)
    (hx : ∀ A : Counts, ∀ a b j,
      StronglyMeasurable (β := (oscillatorSpace (A.g+A.s)).E) fun θ : Box a b => x (A.box θ) j)
    (hV : ∀ a b j, Tendsto (fun i => V (site i) (x (site i) j))
      (Setting.removal a b J) (𝓝 (w j))) :
    ∃ U : SiteMap H, Nonempty (BorelPlacement U) ∧
      ∀ a b j, Tendsto (fun i => U (site i) (x (site i) j))
        (Setting.removal a b J) (𝓝 (w j)) := by
  let R (A : Counts) : Registrations (oscillatorSpace (A.g+A.s)) w :=
    (countableRegistrations (V (A.box (clip 0 0,clip 0 0))) w).some
  let M (s : Site) := min s.g s.s
  let U : SiteMap H := fun s => (R (counts s)).pick (M s) (x s)
  refine ⟨U,⟨fun A => Function.uncurry (R A).maps,
    fun s => (R (counts s)).code (M s) (x s),?_,fun _ => rfl⟩,fun a b j => ?_⟩
  · intro A a b
    exact (R A).measurable_code (min A.g A.s) (x := fun θ => x (A.box θ)) (hx A a b)
  let N (s : Site) := (R (counts s)).length (M s) (x s)
  have hn : Tendsto (fun i => N (site i)) (Setting.removal a b J) atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    have hi : ∀ᶠ i in Setting.removal a b J, n ≤ min i.g i.s :=
      Setting.eventually_removal.mpr ⟨n,fun _ => le_min⟩
    have hp : ∀ᶠ i in Setting.removal a b J, ProbeFit w (x (site i)) n (V (site i)) :=
      eventually_all.mpr fun k => Metric.tendsto_nhds.mp (hV a b k) _ (by positivity)
    filter_upwards [hi,hp] with i h₁ h₂
    exact (R (counts (site i))).le_length h₁ h₂
  have he : Tendsto (fun i => 1 / ((N (site i) : ℝ) + 1)) (Setting.removal a b J) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (j+1)),he.eventually_lt_const hε]
    with i hi hi'
  exact lt_trans ((R (counts (site i))).fits _ _ ⟨j,hi⟩) hi'

end QG.Witness
