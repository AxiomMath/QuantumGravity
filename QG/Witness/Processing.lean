import QG.Witness.Design
import QG.Witness.Idle

/-! Volumes I and V · Common processing can discard retained registers. First control all
unnormalized readings, then condition. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace QG.Witness
open ScalarModel Recognition

variable {F K L : Hilbert} {R : Type} [Countable R]

/-- Insert an isometric column with every outcome before a channel. -/
def process (P : Channel K L) (J : Iso F K) : Channel F L where
  pull := (sandwich J.toContinuousLinearMap).comp P.pull
  cp n B h x := by
    simp only [ContinuousLinearMap.comp_apply, sandwichEntry]
    exact P.cp n B h (J ∘ x)
  normal ρ := by
    let σ : Density K.E :=
      ⟨J ∘ ρ.vec, by simpa only [Function.comp_apply, J.norm_map] using ρ.trace_one⟩
    obtain ⟨w,hs,hb,he⟩ := P.normal σ
    refine ⟨w,hs,hb,fun T => ?_⟩
    exact (sandwichSum ρ J.toContinuousLinearMap (P.pull T)).tsum_eq.symm.trans (he T)
  total := by
    rw [ContinuousLinearMap.comp_apply, P.total]
    exact operatorDiag fun x =>
      (sandwichEntry J.toContinuousLinearMap 1 x x).trans (J.inner_map_map x x)

theorem processedRead (P : Channel K L) (J : Iso F K)
    {ρ : Density (Idle F R)} {σ : Density (Idle L R)} (h : Applies (process P J) ρ σ)
    (T : Idle L R →L[ℂ] Idle L R) :
    σ.read T = output J.toContinuousLinearMap ρ ((extendChannel R P).pull T) := by
  have hp : Applies P (includeDensity J ρ) σ := by
    intro i j B
    rw [includeBlocks]
    exact h i j B
  exact ((appliesIffRead _ _ _).mp hp T).trans (pushReading J ρ _)

/-- Complete error after a common channel for supplied complete columns,
on arbitrary promised marginals. All idle matrix elements are retained. -/
theorem processedDistance (P : Channel K L) (J Y : Iso F K) (promise : Set (Density F.E)) :
    completeError (process P J) (process P Y) promise ≤
      2 * ‖J.toContinuousLinearMap - Y.toContinuousLinearMap‖ := by
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨R, hR, ρ, _, _, _, σ, τ, hj, hy, rfl⟩
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
  rintro _ ⟨T, _, ht, rfl⟩
  rw [processedRead P J hj, processedRead P Y hy]
  exact idleOutput J.norm_toContinuousLinearMap_le Y.norm_toContinuousLinearMap_le ρ
    ((pullNorm (extendChannel R P).toOperation T).trans ht)

variable {H : ℕ → Hilbert} {d m : ℕ} (A B : Stages H)
    (b : OrthonormalBasis (Fin d) ℂ (H 0).E)

theorem operatedEvent (ha : ContractiveUntil A m) (hb : ContractiveUntil B m)
    (P : Operation (H m) L) (ρ : Density (Idle (H 0) R))
    {D : Idle L R →L[ℂ] Idle L R} (hd : ‖D‖ ≤ 1) :
    ‖output (runTo A m) ρ ((extendOp R P).pull D) -
      output (runTo B m) ρ ((extendOp R P).pull D)‖ ≤ 2 * reachedCost A B b m :=
  operated A B b ha hb ρ ((pullNorm _ _).trans hd)

/-- Full channel version of the operational estimate in Volume I. At index i the error
tested on b j is (A i − B i) applied to runTo B i (b j). -/
theorem completeRun (ha : ContractiveUntil A m) (P : Channel (H m) L)
    {J Y : Iso (H 0) (H m)} (hj : J.toContinuousLinearMap = runTo A m)
    (hy : Y.toContinuousLinearMap = runTo B m) (promise : Set (Density (H 0).E)) :
    completeError (process P J) (process P Y) promise ≤ 2 * reachedCost A B b m := by
  apply (processedDistance P J Y promise).trans
  rw [hj,hy]
  exact mul_le_mul_of_nonneg_left (runEstimate A B b ha) zero_le_two

/-- A fixed finite set of masks is tested in one rectangle. Each mask
can have its own common channel, output system and promise. -/
theorem completeDesign {ι T Mask : Type} [Finite Mask] {l : Filter ι} {S : Set T}
    {U : Mask → ι → T → Stages H} {V : Mask → T → Stages H}
    (h : ∀ k, Reached l S b m (U k) (V k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ k, ∀ t ∈ S, ContractiveUntil (U k a t) m →
      ∀ (L : Hilbert) (P : Channel (H m) L) (J Y : Iso (H 0) (H m)),
      J.toContinuousLinearMap = runTo (U k a t) m → Y.toContinuousLinearMap = runTo (V k t) m →
      ∀ promise, completeError (process P J) (process P Y) promise < ε := by
  filter_upwards [wholeDesign h hε] with a ha k t ht hu L P J Y hj hy promise
  exact (completeRun _ _ b hu P hj hy promise).trans_lt (ha k t ht)

/-- Division is after the complete comparison. The lower bound p is
needed only for this step. -/
theorem conditionEstimate {ρ σ : Density K.E} {s t p δ : ℝ}
    (hp : 0 < p) (hs : p ≤ s)
    (h : ∀ T : Op K, ‖T‖ ≤ 1 → ‖s • ρ.read T - t • σ.read T‖ ≤ δ) :
    predual ρ σ ≤ 2 * δ / p := by
  have hd := h 1 ContinuousLinearMap.norm_id_le
  rw [readOne, readOne, ← sub_smul, norm_smul, norm_one, mul_one] at hd
  apply csSup_le (Set.nonempty_of_mem (zeroReading ρ σ))
  rintro _ ⟨T,_,hT,rfl⟩
  rw [le_div_iff₀ hp, mul_comm]
  apply (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
  rw [← Real.norm_of_nonneg (hp.le.trans hs), ← norm_smul, smul_sub, two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t • σ.read T) _).trans
  rw [← sub_smul, norm_smul, norm_sub_rev t s]
  exact add_le_add (h T hT)
    ((mul_le_of_le_one_right (norm_nonneg _) ((readBound σ T).trans hT)).trans hd)

end QG.Witness
