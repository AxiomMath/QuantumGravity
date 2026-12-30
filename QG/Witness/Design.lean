import QG.Witness.Reached
import QG.Construction.Assignment

/-! At a fixed design test each reached column, with its complete record, before growing
the design. A common encoder and decoder may act on the whole registered field and its
idle. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Recognition

variable {ι T : Type} {l : Filter ι} {H : ℕ → Hilbert} {d m : ℕ}
    {b : OrthonormalBasis (Fin d) ℂ (H 0).E}

/-- Uniformity over the tested parameters. There is no regularity
requirement on the actual or approximate operation away from these inputs. -/
def Reached (l : Filter ι) (S : Set T) (b : OrthonormalBasis (Fin d) ℂ (H 0).E) (m : ℕ)
    (A : ι → T → Stages H) (B : T → Stages H) : Prop :=
  ∀ i < m, ∀ j, Tendsto (fun p : ι × T =>
    reachedError (A p.1 p.2) (B p.2) i (b j)) (l ×ˢ 𝓟 S) (𝓝 0)

theorem costLimit {S : Set T} {A : ι → T → Stages H} {B : T → Stages H}
    (h : Reached l S b m A B) :
    Tendsto (fun p : ι × T => 2 * reachedCost (A p.1 p.2) (B p.2) b m)
      (l ×ˢ 𝓟 S) (𝓝 0) := by
  have step (i) (hi : i ∈ Finset.range m) :
      Tendsto (fun p : ι × T => columnNorm b (reachedError (A p.1 p.2) (B p.2) i))
        (l ×ˢ 𝓟 S) (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ fun j _ =>
      (h i (Finset.mem_range.mp hi) j).norm.pow 2
    simpa [columnNorm] using hs.sqrt
  simpa only [reachedCost, Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum (Finset.range m) step).const_mul 2

variable {Mask : Type} [Finite Mask]

theorem wholeDesign {S : Set T} {A : Mask → ι → T → Stages H} {B : Mask → T → Stages H}
    (h : ∀ k, Reached l S b m (A k) (B k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ k, ∀ t ∈ S, 2 * reachedCost (A k a t) (B k t) b m < ε :=
  eventually_all.mpr fun k => eventually_prod_principal_iff.mp
    ((costLimit (h k)).eventually (gt_mem_nhds hε))

variable {n : ℕ} {K : Set (Fin n → ℝ)} {hbar : ℝ} {A : Arrays hbar}
    {C : Continuum hbar} {J : Identifications A C} {R : Type}

/-- A reached column can be an arbitrary continuous family of entangled
vectors, with dates shared across the word and the prefix. -/
theorem registeredWord (h : Products A C J) (w : List (BoundedLetter n))
    (hK : IsCompact K) {z : (Fin n → ℝ) → Idle C.H R} (hz : ContinuousOn z K) :
    TendstoUniformlyOn (fun i t => amplify R (wordError A C J w i t) (z t))
      (fun _ => 0) A.grid.tail K := by
  obtain ⟨M, _, bound⟩ := wordBound hbar w
  have hb (i t) : ‖wordError A C J w i t‖ ≤ M + M :=
    norm_sub_le_of_le ((includeBound _ _).trans (bound _ _ _)) (bound _ _ _)
  apply compactUniform hK continuousOn_const
  intro t ht
  let D := fun p : A.grid.Index × (Fin n → ℝ) => wordError A C J w p.1 p.2
  have move (x : C.H.E) :
      Tendsto (fun p => D p x) (A.grid.tail ×ˢ 𝓝[K] t) (𝓝 ((0 : Op C.H) x)) :=
    moving ((h n w K hK).1 x) continuousOn_const ht
  have strong (v : Idle C.H R) := amplifyLimits (U := D) (V := (0 : Op C.H))
    (fun p => hb p.1 p.2) move v
  have conv := movingInput (A := fun p => amplify R (D p)) (B := amplify R (0 : Op C.H))
    (fun p => (amplifyBound R (D p)).trans (hb p.1 p.2)) strong
    ((hz t ht).tendsto.comp tendsto_snd)
  have zero : amplify R (0 : Op C.H) (z t) = 0 := lp.ext (funext fun _ => rfl)
  rw [zero] at conv
  exact conv

/-- The implementation supplies this comparison at the specified stage.
The comparison input already includes the prefix. The idle index can
include every flag and every environment accumulated so far. -/
def WordTest (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C)
    (K : Set (Fin n → ℝ)) {G : Hilbert} (e : A.grid.Index → (Fin n → ℝ) → G.E) : Prop :=
  ∃ (R : Type) (_ : Countable R) (w : List (BoundedLetter n))
    (z : (Fin n → ℝ) → Idle C.H R), ContinuousOn z K ∧
    ∀ᶠ i in A.grid.tail, ∀ t ∈ K, ‖e i t‖ ≤ ‖amplify R (wordError A C J w i t) (z t)‖

theorem wordTestOfPorts [Countable R] (w : List (BoundedLetter n))
    {z : (Fin n → ℝ) → Idle C.H R} (hz : ContinuousOn z K) {G : Hilbert}
    (D : A.grid.Index → (Fin n → ℝ) → Idle C.H R →L[ℂ] G.E)
    (hd : ∀ i, ∀ t ∈ K, ‖D i t‖ ≤ 1) :
    WordTest A C J K (fun i t =>
      D i t (amplify R (includeOp (J i) (boundedWord (A.osc i).dyn w t)) (z t)) -
      D i t (amplify R (boundedWord C.D w t) (z t))) := by
  refine ⟨R, inferInstance, w, z, hz, Eventually.of_forall fun i t ht => ?_⟩
  dsimp only
  rw [← map_sub]
  apply ((D i t).le_opNorm _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (hd i t ht)).trans
  exact le_of_eq (congrArg norm (lp.ext (funext fun _ => rfl)))

theorem WordTest.limit {G : Hilbert} {e : A.grid.Index → (Fin n → ℝ) → G.E}
    (hw : WordTest A C J K e) (h : Products A C J) (hK : IsCompact K) :
    Tendsto (fun p : A.grid.Index × (Fin n → ℝ) => e p.1 p.2) (A.grid.tail ×ˢ 𝓟 K) (𝓝 0) := by
  obtain ⟨R, _, w, z, hz, hd⟩ := hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_prod_principal_iff.mpr
  filter_upwards [hd, Metric.tendstoUniformlyOn_iff.mp
    (registeredWord h w hK hz) ε hε] with a ha hsmall t ht
  rw [dist_zero_right]
  exact (ha t ht).trans_lt (by simpa only [dist_zero_left] using hsmall t ht)

theorem reachedOfWords (h : Products A C J) (hK : IsCompact K)
    {U : A.grid.Index → (Fin n → ℝ) → Stages H} {V : (Fin n → ℝ) → Stages H}
    (hw : ∀ i < m, ∀ j, WordTest A C J K
      (fun a t => reachedError (U a t) (V t) i (b j))) :
    Reached A.grid.tail K b m U V :=
  fun i hi j => (hw i hi j).limit h hK

variable {c : Constants} {x : Realized c}

/-- The transfer on the supplied x. Use one threshold for all masks, all dates and all
normalized joint inputs, for either count limit. -/
theorem installedDesign {g s : ℕ} {level : Setting g s x.Q.cutoff.series.threshold → Level}
    (h : CountLimits x.Q.cutoff x.C x.Q.embed g s level) (hK : IsCompact K)
    (U : Mask → Setting g s x.Q.cutoff.series.threshold → (Fin n → ℝ) → Stages H)
    (V : Mask → (Fin n → ℝ) → Stages H)
    (hw : ∀ k, ∀ i < m, ∀ j, WordTest (x.Q.cutoff.array g s level) x.C
      (fun a => (x.Q.embed (site a)).toLinearIsometry) K
      (fun a t => reachedError (U k a t) (V k t) i (b j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Setting g s x.Q.cutoff.series.threshold, N ≤ a.g → N ≤ a.s →
      ∀ k, ∀ t ∈ K, ContractiveUntil (U k a t) m → ContractiveUntil (V k t) m →
      ∀ (R : Type) (ρ : Density (Idle (H 0) R)) (D : Idle (H m) R →L[ℂ] Idle (H m) R), ‖D‖ ≤ 1 →
      ‖output (runTo (U k a t) m) ρ D - output (runTo (V k t) m) ρ D‖ < ε := by
  have hall := wholeDesign (A := U) (B := V) (b := b) (m := m)
    (fun k => reachedOfWords h.2.1.products hK (hw k)) hε
  apply Setting.eventually_removal.mp
  filter_upwards [hall] with a ha k t ht hu hv R ρ D hd
  exact (operated _ _ b hu hv ρ hd).trans_lt (ha k t ht)

end QG.Witness
