import QG.Witness.PortReadout
import QG.Cutoffs.LevelGrid

/-! A fixed test on the joint grid. One threshold precedes every eligible level, every
strength, mask, date, idle and input, and every subsequent common processor. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Recognition Cutoffs

/-- The comparison includes the coherent failure column and the
explicit two-output instrument, with both records available. -/
def PortComparison {G : ℕ → Hilbert} (U V : Stages G) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ hu : ContractiveUntil U m, ∀ hv : ContractiveUntil V m,
  let J := portColumn _ (runBound _ hu)
  let Z := portColumn _ (runBound _ hv)
  ∃ δ, 0 ≤ δ ∧ δ < ε ∧
    (∀ (F : Hilbert) (P : Channel (ports (G m) (G 0)) F),
      JointComparison (process P J) (process P Z) δ ∧
      ∀ promise, completeError (process P J) (process P Z) promise ≤ δ) ∧
    ∀ (R : Type) [Countable R] (ρ : Density (Idle (G 0) R)),
      ReadingBound
        (advance (initial () ρ) (extendInstrument R (portInstrument _ (runBound _ hu))))
        (advance (initial () ρ) (extendInstrument R (portInstrument _ (runBound _ hv)))) δ

theorem portTail {ι : Type} {l : Filter ι} {n d m : ℕ} {Mask : Type} [Finite Mask]
    {G : ℕ → Hilbert} {S : Set (Fin n → ℝ)} {b : OrthonormalBasis (Fin d) ℂ (G 0).E}
    {U : Mask → ι → (Fin n → ℝ) → Stages G} {V : Mask → (Fin n → ℝ) → Stages G}
    (h : ∀ k, Reached l S b m (U k) (V k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ k, ∀ t ∈ S, PortComparison (U k a t) (V k t) m ε := by
  apply eventually_all.mpr
  intro k
  let E (p : ι × (Fin n → ℝ)) := 2 * reachedCost (U k p.1 p.2) (V k p.2) b m
  have he : Tendsto E (l ×ˢ 𝓟 S) (𝓝 0) :=
    costLimit (h k)
  have hz := he.add (he.sqrt.const_mul 2)
  rw [Real.sqrt_zero,mul_zero,zero_add] at hz
  filter_upwards [eventually_prod_principal_iff.mp (hz.eventually (gt_mem_nhds hε))]
    with a ha t ht' hu hv
  let J := portColumn _ (runBound _ hu)
  let Z := portColumn _ (runBound _ hv)
  let e := ‖runTo (U k a t) m - runTo (V k t) m‖
  have hd : 2 * ‖J.toContinuousLinearMap - Z.toContinuousLinearMap‖ ≤ 2 * (e + Real.sqrt (2 * e)) :=
    mul_le_mul_of_nonneg_left (completedError (runBound _ hu) (runBound _ hv)) zero_le_two
  refine ⟨2 * (e + Real.sqrt (2 * e)),by unfold e; positivity,?_,fun F P => ?_,
    fun R _ ρ => portRecords _ _ ρ⟩
  · have hr := runEstimate _ (V k t) b hu
    apply lt_of_le_of_lt _ (ha t ht')
    rw [mul_add]
    have hcost := mul_le_mul_of_nonneg_left hr zero_le_two
    exact add_le_add hcost (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcost) zero_le_two)
  exact ⟨processedJoint P J Z hd,fun r => (processedDistance P J Z r).trans hd⟩

variable {c : Constants} {x : Realized c} {g s n d m : ℕ} {Mask : Type} [Finite Mask]
    {G : ℕ → Hilbert} {S : Set (Fin n → ℝ)} {b : OrthonormalBasis (Fin d) ℂ (G 0).E}

abbrev LevelsAt (x : Realized c) (g s : ℕ) := LevelSetting g s x.Q.cutoff.series.threshold

def GridTests (x : Realized c) (b : OrthonormalBasis (Fin d) ℂ (G 0).E) (m : ℕ)
    (S : Set (Fin n → ℝ)) (U : Mask → LevelsAt x g s → (Fin n → ℝ) → Stages G)
    (V : Mask → (Fin n → ℝ) → Stages G) : Prop :=
  let A := levelArray x.Q.cutoff g s
  let J : Identifications A x.C := fun a => (x.Q.embed (site a.setting)).toLinearIsometry
  ∀ k, ∀ i < m, ∀ j,
    let e := fun a t => reachedError (U k a t) (V k t) i (b j)
    WordTest A x.C J S e ∨ RecordTest A x.C J S e

variable {U : Mask → LevelsAt x g s → (Fin n → ℝ) → Stages G}
    {V : Mask → (Fin n → ℝ) → Stages G}
    (h : FullFit x.Q.cutoff x.C x.Q.embed) (hS : IsCompact S) (ht : GridTests x b m S U V)
include h hS ht

omit [Finite Mask] in
theorem gridReached (k : Mask) :
    Reached (levelGrid g s x.Q.cutoff.series.threshold).tail S b m (U k) (V k) :=
  reachedOfFlags (allLevelsOfFit h g s).simultaneous.2.2.1.products hS (ht k)

theorem gridTransfer {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : LevelsAt x g s, N ≤ a.setting.g → N ≤ a.setting.s →
      ∀ k, ∀ t ∈ S, PortComparison (U k a t) (V k t) m ε ∧
        (ContractiveUntil (U k a t) m →
        ∀ (L : Hilbert) (P : Channel (G m) L) (J Y : Iso (G 0) (G m)),
        J.toContinuousLinearMap = runTo (U k a t) m → Y.toContinuousLinearMap = runTo (V k t) m →
        ∀ promise, completeError (process P J) (process P Y) promise < ε) := by
  have hr := gridReached h hS ht
  apply (levelGrid g s x.Q.cutoff.series.threshold).rectangle.mp
  filter_upwards [portTail hr hε,completeDesign b hr hε] with a hp hc k t hs
  exact ⟨hp k t hs,hc k t hs⟩

end QG.Witness
