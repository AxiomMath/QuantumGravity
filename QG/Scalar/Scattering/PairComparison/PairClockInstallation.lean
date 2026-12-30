import QG.Scalar.Scattering.PairComparison.PairClockBounds
import QG.Scalar.Scattering.PairComparison.PairCountClip
import QG.Scalar.Scattering.LowerClock.LowerClipGraph

/-! The separate lower pair insertion has both physical half phases,
joint graph estimates and transport of the marked packet remainders
at one common small-energy threshold. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass RadialGroup
open Canonical.LowerClock (low)
open private pairClockPerturbedGroup pairClock_graphCore from QG.Scalar.Scattering.PairComparison.PairClockFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {w : ℕ → Option ℝ} {d : ActiveBands.Data} {B : ℝ}

theorem PairClockCorrection.graphs (hA : A.ratio = ratio) {g : GeneratorLaw p A false}
    {T : Carrier x ϑ w} (hT : star T.op = -T.op) (R : PairClockCorrection g T d B) (s : ℝ) :
    let F := pairClockFlow p A hA T hT B R.V R.skew
    GraphControl x.F.energy (F.run s) ∧ DS.jointPowers x.F (F.run s) := by
  intro F
  let G := pairClockPerturbedGroup p A hA T hT B R.V R.skew
  obtain ⟨S, hS, hc⟩ := pairClock_graphCore p A hA T hT B R.V R.skew
  have hdom : collisionCore x ⊆ S.operator.domain := by
    intro u hu
    obtain ⟨y,hy⟩ := F.core u hu
    have hd : HasDerivAt (fun t => G.U t u) (Complex.I • ((-Complex.I) • y)) 0 := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact hy
    exact ((hS.2 _ _).mp hd).choose
  obtain ⟨C,hC,hs⟩ := R.step hA hT
  exact lower_graphs_of_clip R.bands.energy.1.le _
    (pairClockFlow_low p A hA g T hT B R.V R.skew R.gated s)
    (pairCountClip G hS hc hdom hC hs s)

theorem exists_pairClockInsertion (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (h0 : A.adjust = 0) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (g : GeneratorLaw p A false) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ {w : ℕ → Option ℝ} (T : Carrier x ϑ w)
      (hT : star T.op = -T.op), ∃ R : PairClockCorrection g T d B,
      let F := pairClockFlow p A hA T hT B R.V R.skew
      ∀ s, (∀ v, low x B (F.run s v - v) = F.run s v - v) ∧
        GraphControl x.F.energy (F.run s) ∧ DS.jointPowers x.F (F.run s) ∧
        ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (F.run s)) ∧
          translates x (F.run s) out
            (1 - low x B + collision x ((if out then -1/2 else 1/2) * s) * low x B) := by
  obtain ⟨δ,hδ,C,hC,hsmall⟩ := lowerClock_pair_smallGraph g hA
  obtain ⟨E₁,h₁,hband⟩ := exists_pairClockBands p A ϑ d hA hS hrows
  obtain ⟨E₂,h₂,hlim⟩ := pairClock_free p A d ϑ h0 hA hS hrows g
  obtain ⟨E₃,h₃,hfield⟩ := pairClock_field p A d ϑ hA hS hrows
  refine ⟨min (min δ 1) (min E₁ (min E₂ E₃)),
    lt_min (lt_min hδ zero_lt_one) (lt_min h₁ (lt_min h₂ h₃)), ?_⟩
  intro B hB w T hT
  obtain ⟨hB₀,hB₁,hB₂,hB₃⟩ :=
    (show B ≤ min δ 1 ∧ B ≤ E₁ ∧ B ≤ E₂ ∧ B ≤ E₃ from
      ⟨hB.2.trans (min_le_left _ _), by
        simpa only [le_min_iff] using (hB.2.trans (min_le_right _ _))⟩)
  obtain ⟨G⟩ := hband B ⟨hB.1,hB₁⟩
  obtain ⟨R,_⟩ := G.correction hA g T hT hC hsmall ⟨hB.1,hB₀⟩
    (hlim B ⟨hB.1,hB₂⟩ G) (hfield B ⟨hB.1,hB₃⟩ G)
  refine ⟨R, fun s => ?_⟩
  obtain ⟨he,hn⟩ := R.graphs hA hT s
  exact ⟨pairClockFlow_low p A hA g T hT B R.V R.skew R.gated s, he, hn,
    fun out => ⟨R.fieldFlow hA hT out s, pairClockFlow_translates p A hA g T hT
      ⟨hB.1,hB₀.trans (min_le_left _ _)⟩ hsmall R.V R.skew R.gated out (R.free out) s⟩⟩

end QG.Scalar.Scattering
