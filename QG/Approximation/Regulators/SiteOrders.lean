import QG.Approximation.Regulators.Demand
import QG.Approximation.Regulators.CompactOrder
import QG.Approximation.Regulators.BandReplacement

/-! A single coercive family on a whole shape box. At a refit use the fitted matrix weight, and at the next visit the strict pure power from the preceding endpoint. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Geometry

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β : Series}
    {a b J h : ℕ} {A : Counts} {L : Bands}
    {D : GraphConstants (L.input A).r} {α R δ : ℝ} {d : Occupation (A.g+A.s) → ℝ}
    {M V : AtCounts a b A} {F E : Box a b → Spectrum (oscillatorSpace (A.g+A.s))}

def ControlledOn (c : Constants) (A : Counts) (T : Box a b → CoreOp (A.g+A.s)) :=
  ∃ w σ B d, StepWeight d ∧ 0 < σ ∧ 0 ≤ B ∧ ∀ θ, WeightedOrder w σ B d
    (translateEntries (coreEntry c.quantum (coordinates (A.g+A.s)) (T θ)) 1)

theorem Bands.Fit.control (hm : L.Fit c A J h α R δ D d V M F E) :
    ControlledOn c A (fun θ => weyl c.hbar (M θ)) := by
  have hw := (hm (clip a 0,clip b 0)).weight
  refine ⟨D.width,D.coercivity,D.bound+3,d,fitted_weight hw D.steps.le,D.coercive,
    add_nonneg D.bounded.le (by norm_num),fun θ => ?_⟩
  have hs := (hm θ).sections
  exact ⟨translateEntries_shift 1 hs.shift,hs.coercive.entry,hs.coercive.coercive⟩

theorem Bands.energy_pos (L : Bands) (A : Counts) : 0 < L.κ A :=
  mul_pos (bandSlope_pos _ (L.pos _)) (by positivity)

def jetBox (P : WeightedAxes) (C : Chart c) (β : Series) (J : ℕ) (A : Counts)
    (θ : Box a b) := siteJet P C β J (A.box θ)

theorem jet_control (P : WeightedAxes) (C : Chart c) (β : Series) (r : Permanent c)
    (A : Counts) {σ : ℝ} (he : Even J) (hj : 4 ≤ J)
    (ht : ∀ θ : Box a b, (r.here A θ).StrictTrial (jetBox P C β J A θ) (J/2) σ) :
    ControlledOn c A (jetBox (a := a) (b := b) P C β J A) := by
  let q (θ : Box a b) := jetList C β (P.frameAt A.g A.s θ) J
  have hd (θ) : ∀ z ∈ q θ, z.2.length ≤ 2 * (J/2) := by
    rw [Nat.two_mul_div_two_of_even he]
    exact fun _ h => jetList_degree h
  obtain ⟨w,B,hB,hq⟩ := compact_order c.quantum (coordinates (A.g+A.s)) q hd
    (box_jets P C β A.g A.s a b J).family (clip a 0,clip b 0)
  exact ⟨w,σ,B+1,_,power_weight _ (show 1 ≤ J/2 by omega),
    (ht (clip a 0,clip b 0)).pos,add_nonneg hB zero_le_one,fun θ => (ht θ).order (hq θ)⟩

variable {T : Box a b → CoreOp (A.g+A.s)} {ε : ℝ}

theorem ControlledOn.pairs (hT : ControlledOn c A T) (L : Bands)
    {l D : ℕ} (hJ : Even J) (hl : Even l) (hj : J < l) (hu : l ≤ D)
    (t : WordTest) (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ θ e, Within c A J D e →
      Pays ((L.permanent c).here A θ) t (addPairs c J l μ (T θ) e) (T θ) ε := by
  obtain ⟨w,σ,B,d,hd,hσ,hB,ht⟩ := hT
  obtain ⟨v,G,hG,hv⟩ := pairs_order c A hJ hl hj hu
  have hp : 0 < 1/2*(c.hbar/2)^(l/2) := by have := c.quantum; positivity
  filter_upwards [small_charge c.quantum (coordinates (A.g+A.s)) w v (l/2)
    hd hσ hB hp hG (L.energy_pos A).le (L.Δ A) t he] with μ hm
  exact fun θ e ho => hm (r := (L.permanent c).here A θ) rfl rfl (ht θ) (hv e ho)

theorem ControlledOn.wall (hT : ControlledOn c A T) (L : Bands)
    (l : ℕ) (t : WordTest) (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ θ,
      Pays ((L.permanent c).here A θ) t (T θ + μ • radialOp c.hbar l) (T θ) ε := by
  obtain ⟨w,σ,B,d,hd,hσ,hB,ht⟩ := hT
  obtain ⟨v,G,hG,hv⟩ := wall_order c.quantum (coordinates _) A.both l
  have hp : 0 < (c.hbar/2)^l := pow_pos (half_pos c.quantum) _
  filter_upwards [small_charge c.quantum (coordinates (A.g+A.s)) w v l
    hd hσ hB hp hG (L.energy_pos A).le (L.Δ A) t he] with μ hm
  exact fun θ => hm (r := (L.permanent c).here A θ) rfl rfl (ht θ) hv

end QG.Approximation
