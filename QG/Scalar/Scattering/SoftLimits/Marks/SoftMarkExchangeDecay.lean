import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeAverage
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeBound

/-! Returning a daughter to its own leg misses the incident support
uniformly on the entire physical row. Transferring it to the other
leg gives a vanishing integrated square by the crossed phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift
open private softMarkExchange_nonzero from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeBound

namespace SoftMarkExchange

variable {A : SoftMarkExchange} {c : Constants} {D : RareGapCut} {B : ℝ}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {r R : ℝ}
    {a t s d : ℕ → ℝ} {u : ℕ → Sector 2}

theorem same (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (hu : ∀ j, u j ∈ F) (G : SoftMarkCutoff c P Q r R)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s d : ℕ → ℝ)
    (he : ∀ (q : Shell 2) p, fastTreeIncident (A.post q p ∘ A.order) = q) :
    SoftMarkSum (fun j => A.row c (a j))
      (fun j => A.sample c D B j (a j) (t j) (s j) (d j) (u j) G.weight) := by
  refine (SoftMarkSum.zero _).congr (.of_forall fun _ => rfl) ?_
  filter_upwards [ha.eventually (softMark_displacement c hB hb hard D hstage
    (half_pos G.margin))] with j hj
  funext x p z
  symm
  by_contra hn
  obtain ⟨hw,_,_,hv⟩ := softMarkExchange_nonzero A c D B j (a j)
    (t j) (s j) (d j) (u j) G.weight x p z hn
  have hmem := softMark_incident_mem hard.1 hf (hu j) hv
  have hdist := (hj A j (t j) (s j) (d j) (u j) G.weight x p z hn hmem).2
  rw [he,two_mul,add_halves] at hdist
  exact G.miss hw hmem hdist

set_option maxHeartbeats 900000 in
theorem crossed (hc : SoftMarkCrossed A.slots A.order)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (hu : ∀ j, u j ∈ F) (G : SoftMarkCutoff c P Q r R)
    (ha : Tendsto a atTop (𝓝[>] 0))
    (hT : Tendsto (fun j => max |a j * t j| |a j * s j|) atTop atTop)
    (hd : ∀ j, |a j * d j| ≤ max |a j * t j| |a j * s j|)
    {C : ℝ} (hbox : ∀ᶠ j in atTop, SoftMarkRowBox (A.row c (a j))
      (A.sample c D B j (a j) (t j) (s j) (d j) (u j) G.weight) C G.M) :
    SoftMarkSum (fun j => A.row c (a j))
      (fun j => A.sample c D B j (a j) (t j) (s j) (d j) (u j) G.weight) := by
  refine SoftMarkSum.transfer hT hbox ?_
  intro l hl
  obtain ⟨v,hv,hreg⟩ := softMark_generic c D A.split A.join A.slots A.order A.turn ha l hl
  let j := l ∘ v
  have hj : Tendsto j atTop atTop := (hl.comp hv).tendsto_atTop
  refine ⟨v,hv,fun δ hδ => ?_⟩
  filter_upwards [hreg] with y hy k
  obtain ⟨hp,hne,α,β,hX,hY⟩ := hy
  exact mean_step (A := A) (j := j) (x := (k,y.1)) (p := y.2)
    (s := s ∘ j) (t := t ∘ j) (d := d ∘ j) (u := u ∘ j) hc hB hb hard hf
    (fun n => hu (j n)) G (ha.comp hj) (hT.comp hj)
    (fun n => ⟨le_max_left _ _,hd (j n)⟩) (hj.eventually hbox) hδ hp hne hX hY

end SoftMarkExchange

end QG.Scalar.Scattering
