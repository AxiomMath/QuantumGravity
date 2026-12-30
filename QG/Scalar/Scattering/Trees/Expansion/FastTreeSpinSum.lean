import QG.Scalar.Scattering.Trees.Expansion.FastTreeBranch
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDual
import QG.Canonical.Scattering

/-! Fixed-spin expansion of the ordered walks across the intermediate clock. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Canonical
open private fastTreeSplit_summand_memLp fastTreeDual_spin_cons from QG.Scalar.Scattering.Trees.Expansion.FastTreeDual
open private fastTreeJoin_summand from QG.Scalar.Scattering.Trees.Expansion.FastTreeL2
open private planeTriple_ne_zero_ae from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private inductive BranchSpan {slots : ℕ} (initial : Spins slots → Prop) (c : Constants) (D : RareGapCut) (r s : ℕ → ℝ)
    (U : ℕ → Sector slots) (n : ℕ) (b : Bool) {m : ℕ} (i : Spins m) :
    (ℕ → Shell m → ℂ) → Prop where
  | atom {v} (h : FastTreeBranchFrom initial c D r s U n b i v) (hv : ∀ j, MemLp (v j) 2 volume) :
      BranchSpan initial c D r s U n b i v
  | zero : BranchSpan initial c D r s U n b i (fun _ _ => 0)
  | add {v w} (hv : BranchSpan initial c D r s U n b i v) (hw : BranchSpan initial c D r s U n b i w) :
      BranchSpan initial c D r s U n b i (fun j k => v j k + w j k)
  | smul (z : ℂ) {v} (hv : BranchSpan initial c D r s U n b i v) :
      BranchSpan initial c D r s U n b i (fun j k => z * v j k)
  | congr {v w} (hv : BranchSpan initial c D r s U n b i v) (he : ∀ j, v j =ᵐ[volume] w j) :
      BranchSpan initial c D r s U n b i w

variable {slots : ℕ} {initial : Spins slots → Prop} {c : Constants} {D : RareGapCut} {r s : ℕ → ℝ} {U : ℕ → Sector slots}
variable {m n : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell m → ℂ}

private theorem BranchSpan.memLp (h : BranchSpan initial c D r s U n b i v) :
    ∀ j, MemLp (v j) 2 volume := by
  induction h with
  | atom _ hv => exact hv
  | zero => exact fun _ => MemLp.zero
  | add _ _ hv hw => exact fun j => (hv j).add (hw j)
  | smul z _ hv => exact fun j => (hv j).const_mul z
  | congr _ he hv => exact fun j => (hv j).ae_eq (he j)

private theorem BranchSpan.sum {α : Type*} (I : Finset α) {f : α → ℕ → Shell m → ℂ}
    (h : ∀ x ∈ I, BranchSpan initial c D r s U n b i (f x)) :
    BranchSpan initial c D r s U n b i (fun j k => ∑ x ∈ I, f x j k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (BranchSpan.zero (initial := initial) (c := c) (D := D) (r := r) (s := s) (U := U) (n := n) (b := b) (i := i))
  | @insert x I hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private theorem BranchSpan.map {m' n' : ℕ} {b' : Bool} {i' : Spins m'}
    (T : (ℕ → Shell m → ℂ) → ℕ → Shell m' → ℂ)
    (h : BranchSpan initial c D r s U n b i v)
    (ha : ∀ w, FastTreeBranchFrom initial c D r s U n b i w → (∀ j, MemLp (w j) 2 volume) →
      BranchSpan initial c D r s U n' b' i' (T w))
    (hz : ∀ j, (fun _ => 0) =ᵐ[volume] T (fun _ _ => 0) j)
    (hadd : ∀ w w', (∀ j, MemLp (w j) 2 volume) → (∀ j, MemLp (w' j) 2 volume) →
      ∀ j, (fun k => T w j k + T w' j k) =ᵐ[volume] T (fun l k => w l k + w' l k) j)
    (hmul : ∀ z w j, (fun k => z * T w j k) =ᵐ[volume] T (fun l k => z * w l k) j)
    (heq : ∀ w w', (∀ j, w j =ᵐ[volume] w' j) → ∀ j, T w j =ᵐ[volume] T w' j) :
    BranchSpan initial c D r s U n' b' i' (T v) := by
  induction h with
  | atom hb hv => exact ha _ hb hv
  | zero => exact BranchSpan.zero.congr hz
  | add hw hw' ih ih' => exact (ih.add ih').congr (hadd _ _ hw.memLp hw'.memLp)
  | smul z _ ih => exact (ih.smul z).congr (hmul z _)
  | congr _ he ih => exact ih.congr (heq _ _ he)

private theorem BranchSpan.pull {m' n' : ℕ} {b' : Bool} {i' : Spins m'}
    (h : BranchSpan initial c D r s U n b i v) (F : Shell m' → Shell m)
    (hF : Measure.QuasiMeasurePreserving F volume volume) (K : ℕ → Shell m' → ℂ)
    (ha : ∀ w, FastTreeBranchFrom initial c D r s U n b i w → (∀ j, MemLp (w j) 2 volume) →
      BranchSpan initial c D r s U n' b' i' (fun j k => K j k * w j (F k))) :
    BranchSpan initial c D r s U n' b' i' (fun j k => K j k * v j (F k)) := by
  refine h.map (fun w j k => K j k * w j (F k)) ha ?_ ?_ ?_ ?_
  · exact fun j => .of_forall fun k => (mul_zero (K j k)).symm
  · exact fun w w' _ _ j => .of_forall fun k => (mul_add (K j k) (w j (F k)) (w' j (F k))).symm
  · exact fun z w j => .of_forall fun k => mul_left_comm z (K j k) (w j (F k))
  · exact fun _ _ he j => (hF.ae (he j)).mono fun k hk => congrArg (K j k * ·) hk

private theorem BranchSpan.perm (σ : Equiv.Perm (Fin m))
    (h : BranchSpan initial c D r s U n b (i ∘ σ) v) :
    BranchSpan initial c D r s U n b i (fun j k => v j (k ∘ σ)) := by
  simpa only [one_mul] using
    h.pull (· ∘ σ) (shell_perm_preserving σ).quasiMeasurePreserving (fun _ _ => 1)
      (i' := i) (n' := n) (b' := b) (fun w hw hmem => by
        have he : (i ∘ σ) ∘ σ.symm = i := funext fun l => congrArg i (σ.apply_symm_apply l)
        have hp := hw.perm σ
        rw [he] at hp
        simpa only [one_mul] using
          (BranchSpan.atom hp (fun j => (hmem j).comp_measurePreserving (shell_perm_preserving σ))))

private theorem BranchSpan.clock (h : BranchSpan initial c D r s U n false i v) :
    BranchSpan initial c D r s U n true i (fun j k => cis (-((s j-r j) * (total k).1)) * v j k) := by
  refine h.pull id (MeasurePreserving.id volume).quasiMeasurePreserving _ ?_
  intro w hw hmem
  exact .atom hw.clock (fun j => fastTreeClock_l2 (s j-r j)
    (u := fun k _ => w j k) (fun _ => hmem j) i)

private theorem kernel_ae_zero (V : FastTreeVertex) (j : ℕ) (x y d : Component)
    (he : ¬fastTreeEven x y d) :
    ∀ᵐ z : Space3 × Space3 ∂volume, V.kernel c (lateShear c).cut D j x y d z = 0 := by
  filter_upwards [planeTriple_ne_zero_ae] with z hz
  by_contra h
  exact he (V.even c (lateShear c).cut D j 1 x y d z hz h)

private theorem BranchSpan.split {t : Spins m} {x y d : Component} {w : ℕ → Shell (m+1) → ℂ}
    (h : BranchSpan initial c D r s U n b (Fin.cons d t) w) (V : FastTreeVertex) :
    BranchSpan initial c D r s U (n+1) b (Fin.cons x (Fin.cons y t))
      (fun j k => V.kernel c (lateShear c).cut D j x y d (k 0,k 1) * w j (fastTreeIncident k)) := by
  by_cases he : fastTreeEven x y d
  · refine h.pull fastTreeIncident (fastTreeIncident_quasi m) _ ?_
    intro v hv hmem
    exact .atom (hv.split V he) (fun j => fastTreeSplit_summand_memLp
      (V.regular c (lateShear c) D j) (u := fun k _ => v j k) (fun _ => hmem j) (fun _ => d) x y)
  · apply BranchSpan.zero.congr
    intro j
    filter_upwards [(fastTreePair_quasi m).ae (kernel_ae_zero (c := c) (D := D) V j x y d he)] with k hk
    simp only [hk, zero_mul]

private theorem ae_daughters {P : Shell (m+2) → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ k : Shell (m+1) ∂volume, ∀ᵐ p : Space3 ∂volume, P (fastTreeDaughters k p) := by
  have hp : ∀ᵐ q : Shell (m+1) × Space3 ∂((volume : Measure (Shell (m+1))).prod volume),
      P (fastTreeDaughters q.1 q.2) := by
    rw [← Measure.volume_eq_prod]
    simpa only [fastTreeChart_symm] using
      ((fastTreeChart_preserving m).symm (fastTreeChart m)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hp

private theorem BranchSpan.join {t : Spins m} {x y d : Component} {w : ℕ → Shell (m+2) → ℂ}
    (h : BranchSpan initial c D r s U n b (Fin.cons x (Fin.cons y t)) w) (V : FastTreeVertex) :
    BranchSpan initial c D r s U (n+1) b (Fin.cons d t)
      (fun j k => ∫ p : Space3, conj (V.kernel c (lateShear c).cut D j x y d (p,k 0-p)) *
        w j (fastTreeDaughters k p)) := by
  let K (j : ℕ) (k : Shell (m+1)) (p : Space3) :=
    conj (V.kernel c (lateShear c).cut D j x y d (p,k 0-p))
  let T (v : ℕ → Shell (m+2) → ℂ) (j : ℕ) (k : Shell (m+1)) :=
    ∫ p : Space3, K j k p * v j (fastTreeDaughters k p)
  change BranchSpan initial c D r s U (n+1) b (Fin.cons d t) (T w)
  by_cases he : fastTreeEven x y d
  · have hs (v : ℕ → Shell (m+2) → ℂ) (j : ℕ) (hm : MemLp (v j) 2 volume) :
        MemLp (T v j) 2 volume ∧ ∀ᵐ k : Shell (m+1) ∂volume,
          Integrable (fun p : Space3 => K j k p * v j (fastTreeDaughters k p)) :=
      fastTreeJoin_summand (V.regular c (lateShear c) D j)
        (u := fun k _ => v j k) (fun _ => hm) (Fin.cons d t) x y
    refine h.map T (fun v hv hm => .atom (hv.join V he) (fun j => (hs v j (hm j)).1)) ?_ ?_ ?_ ?_
    · exact fun j => .of_forall fun k => by simp only [T, mul_zero, integral_zero]
    · intro v v' hm hm' j
      filter_upwards [(hs v j (hm j)).2, (hs v' j (hm' j)).2] with k hk hk'
      simp only [T, mul_add, integral_add hk hk']
    · intro z v j
      refine .of_forall fun k => ?_
      simp only [T, ← integral_const_mul, mul_left_comm z]
    · intro v v' heq j
      filter_upwards [ae_daughters (heq j)] with k hk
      exact integral_congr_ae (hk.mono fun p hp => congrArg (K j k p * ·) hp)
  · apply BranchSpan.zero.congr
    intro j
    have hzero := (fastTreePair_quasi m).ae (kernel_ae_zero (c := c) (D := D) V j x y d he)
    filter_upwards [ae_daughters hzero] with k hk
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [hk] with p hp
    change V.kernel c (lateShear c).cut D j x y d (p,k 0-p) = 0 at hp
    change K j k p * w j (fastTreeDaughters k p) = 0
    simp only [K, hp, map_zero, zero_mul]

private theorem FastTreeWalk.branchSpan {ι : Type} {m₀ d : ℕ} {u : ℕ → ι → Sector m₀}
    {w : ℕ → ι → Sector m} (h : FastTreeWalk c D u d w)
    (hu : ∀ a i, BranchSpan initial c D r s U n b i (fun j k => u j a k i)) :
    ∀ a i, BranchSpan initial c D r s U (n+d) b i (fun j k => w j a k i) := by
  induction h with
  | start => simpa only [Nat.add_zero] using hu
  | zero => exact fun _ _ => .zero
  | add _ _ ih ih' => exact fun a i => (ih a i).add (ih' a i)
  | spin _ z ih => exact fun a i => (ih a i).smul (z i)
  | perm _ σ ih => exact fun a i => (ih a (i ∘ σ)).perm σ
  | @split m d w _ V ih =>
    intro a i
    rw [Nat.add_succ]
    exact BranchSpan.sum Finset.univ fun d' _ => by
      have h := (ih a (Fin.cons d' (Fin.tail (Fin.tail i)))).split (x := i 0) (y := i 1) V
      simpa only [fastTreeDual_spin_cons] using h
  | @join m d w _ V ih =>
    intro a i
    rw [Nat.add_succ]
    exact BranchSpan.sum Finset.univ fun x _ => BranchSpan.sum Finset.univ fun y _ => by
      have h := (ih a (Fin.cons x (Fin.cons y (Fin.tail i)))).join (d := i 0) V
      simpa only [Fin.cons_self_tail] using h
  | congr _ he ih =>
    exact fun a i => (ih a i).congr (fun j => (he j a).mono fun _ hk => congrFun hk i)

variable {a : ℕ → ℝ} {N : ℕ} {V : ℕ → Sector N}

private theorem BranchSpan.tendsto_pair {power : ℕ} {i : Spins N} {v : ℕ → Shell N → ℂ}
    (hw : BranchSpan initial c D r s U n true i v)
    (hV : ∀ j, MemLp (fun k => labTimedSector (s j) (V j) k i) 2 volume)
    (h : ∀ w, FastTreeBranchFrom initial c D r s U n true i w →
      (∀ j, MemLp (w j) 2 volume) →
      Tendsto (fun j => (∫ k, conj (labTimedSector (s j) (V j) k i) * w j k) /
        (a j : ℂ)^power) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ k, conj (labTimedSector (s j) (V j) k i) * v j k) /
      (a j : ℂ)^power) atTop (𝓝 0) := by
  let P (j : ℕ) (k : Shell N) := conj (labTimedSector (s j) (V j) k i)
  change Tendsto (fun j => (∫ k, P j k * v j k) / (a j : ℂ)^power) atTop (𝓝 0)
  induction hw with
  | atom hb hm => exact h _ hb hm
  | zero => simpa only [mul_zero, integral_zero, zero_div] using tendsto_const_nhds
  | @add v w hv hw ih ih' =>
    have hsum := ih.add ih'
    simp only [add_zero] at hsum
    refine hsum.congr fun j => ?_
    have hv' : Integrable (fun k => P j k * v j k) := (hV j).star.integrable_mul (hv.memLp j)
    have hw' : Integrable (fun k => P j k * w j k) := (hV j).star.integrable_mul (hw.memLp j)
    simp only [mul_add]
    rw [← add_div]
    exact congrArg (· / (a j : ℂ)^power) (integral_add hv' hw').symm
  | smul z _ ih =>
    have hz := (tendsto_const_nhds (x := z)).mul ih
    simp only [mul_zero] at hz
    refine hz.congr fun j => ?_
    simp only [mul_left_comm (P j _) z, integral_const_mul, mul_div_assoc]
  | congr _ he ih =>
    refine ih.congr fun j => ?_
    congr 1
    exact integral_congr_ae ((he j).mono fun k hk => congrArg (P j k * ·) hk)

/-- Expand both ordered walks into single paths, with arbitrary
incident spin restrictions and the original intermediate clock. The normalization can include
the degree of the incident column. -/
theorem FastTreeWalk.spin_pair_power {power d e : ℕ} {v : ℕ → Unit → Sector m} {w : ℕ → Unit → Sector N}
    (h₁ : FastTreeWalk c D (fun j _ => labTimedSector (r j) (U j)) d v)
    (h₂ : FastTreeWalk c D (fun j b => labTimedSector (s j-r j) (v j b)) e w)
    (hde : d+e = n) (hu : ∀ j, FastTreeL2 (U j)) (hv : ∀ j, FastTreeL2 (V j))
    (hs : ∀ j k i, ¬initial i → U j k i = 0)
    (h : ∀ (i : Spins N) (v : ℕ → Shell N → ℂ), FastTreeBranchFrom initial c D r s U n true i v →
      (∀ j, MemLp (v j) 2 volume) →
      Tendsto (fun j => (∫ k, conj (labTimedSector (s j) (V j) k i) * v j k) /
        (a j : ℂ)^power) atTop (𝓝 0)) :
    Tendsto (fun j => sectorInner (labTimedSector (s j) (V j)) (w j ()) /
      (a j : ℂ)^power) atTop (𝓝 0) := by
  have hstart (i : Spins slots) :
      BranchSpan initial c D r s U 0 false i (fun j k => labTimedSector (r j) (U j) k i) := by
    by_cases hi : initial i
    · exact .atom (.start i hi) (fun j => fastTreeClock_l2 (r j) (hu j) i)
    · exact BranchSpan.zero.congr fun j => .of_forall fun k => by
        simp only [labTimedSector, hs j k i hi, mul_zero]
  have hspan := h₂.branchSpan (fun b i =>
    (h₁.branchSpan (fun _ i => hstart i) b i).clock)
  simp only [Nat.zero_add, hde] at hspan
  have hV (j : ℕ) (i : Spins N) := fastTreeClock_l2 (s j) (hv j) i
  have hspin (i : Spins N) := (hspan () i).tendsto_pair (power := power) (a := a) (V := V)
    (fun j => hV j i) (h i)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hspin i)
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun j => ?_
  have hI (i : Spins N) : Integrable (fun k => conj (labTimedSector (s j) (V j) k i) * w j () k i) :=
    (hV j i).star.integrable_mul ((hspan () i).memLp j)
  rw [← Finset.sum_div, sectorInner, integral_finsetSum _ (fun i _ => hI i)]

/-- Expand both ordered walks into single paths, with arbitrary
incident spin restrictions and the original intermediate clock. -/
theorem FastTreeWalk.spin_pair {d e : ℕ} {v : ℕ → Unit → Sector m} {w : ℕ → Unit → Sector N}
    (h₁ : FastTreeWalk c D (fun j _ => labTimedSector (r j) (U j)) d v)
    (h₂ : FastTreeWalk c D (fun j b => labTimedSector (s j-r j) (v j b)) e w)
    (hde : d+e = n) (hu : ∀ j, FastTreeL2 (U j)) (hv : ∀ j, FastTreeL2 (V j))
    (hs : ∀ j k i, ¬initial i → U j k i = 0)
    (h : ∀ (i : Spins N) (v : ℕ → Shell N → ℂ), FastTreeBranchFrom initial c D r s U n true i v →
      Tendsto (fun j => (∫ k, conj (labTimedSector (s j) (V j) k i) * v j k) /
        (a j : ℂ)^n) atTop (𝓝 0)) :
    Tendsto (fun j => sectorInner (labTimedSector (s j) (V j)) (w j ()) /
      (a j : ℂ)^n) atTop (𝓝 0) := by
  exact h₁.spin_pair_power h₂ hde hu hv hs fun i v hb _ => h i v hb

/-- Fixed-spin degree-three branch decay implies decay of the ordered walk pairing. -/
theorem FastTreeDecay.of_branches {U : ℕ → Sector 2} {V : ℕ → Sector 3}
    (hu : ∀ j, FastTreeL2 (U j)) (hv : ∀ j, FastTreeL2 (V j))
    (hs : ∀ j, ScalarPair (U j)) (ht : ∀ j, TensorTriple (V j))
    (h : ∀ (i : Spins 3) (v : ℕ → Shell 3 → ℂ), (∀ l, i l ≠ sc) →
      FastTreeBranch c D r s U 3 true i v →
      Tendsto (fun j => (∫ k, conj (labTimedSector (s j) (V j) k i) * v j k) /
        (a j : ℂ)^3) atTop (𝓝 0)) :
    FastTreeDecay c D a r s U V := by
  intro m d e hde v w h₁ h₂
  refine h₁.spin_pair h₂ hde hu hv (initial := fun i => ∀ l, i l = sc) hs ?_
  intro i v hb
  by_cases hi : ∃ l, i l = sc
  · have hz (j : ℕ) (k : Shell 3) : labTimedSector (s j) (V j) k i = 0 := by
      simp only [labTimedSector, ht j k i hi, mul_zero]
    simpa only [hz, map_zero, zero_mul, integral_zero, zero_div] using tendsto_const_nhds
  · exact h i v (not_exists.mp hi) hb

end QG.Scalar.Scattering
