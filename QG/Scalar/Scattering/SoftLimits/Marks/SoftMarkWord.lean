import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStrip
import QG.Scalar.Scattering.Trees.Expansion.FastTreeSpinSum
import QG.Scalar.Scattering.Trees.Expansion.FastTreeTranspose

/-! Stripped ordered paths at one end. Each permutation belongs to
the immediately preceding operation. The power used to test the walk
also includes any incident raising. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest

variable {slots m n : ℕ} {c : Constants} {D : RareGapCut} {s a : ℕ → ℝ}
    {U : ℕ → Sector slots} {V : ℕ → Sector m} {b : Bool}
    {i : Spins m} {v : ℕ → Shell m → ℂ}

inductive SoftMarkWord (c : Constants) (D : RareGapCut) (s : ℕ → ℝ) (U : ℕ → Sector slots) :
    ℕ → {m : ℕ} → (ℕ → Shell m → ℂ) → Prop where
  | start (l : Spins slots) (σ : Equiv.Perm (Fin slots)) :
      SoftMarkWord c D s U 0 (softMarkPerm σ (fun j q => U j q l))
  | split {n m : ℕ} {w : ℕ → Shell (m+1) → ℂ} (h : SoftMarkWord c D s U n w)
      (X : SoftMarkArrow) (σ : Equiv.Perm (Fin (m+2))) :
      SoftMarkWord c D s U (n+1) (softMarkPerm σ (softMarkSplit c D X s w))
  | join {n m : ℕ} {w : ℕ → Shell (m+2) → ℂ} (h : SoftMarkWord c D s U n w)
      (X : SoftMarkArrow) (σ : Equiv.Perm (Fin (m+1))) :
      SoftMarkWord c D s U (n+1) (softMarkPerm σ (softMarkJoin c D X s w))

private theorem perm_comp (π τ : Equiv.Perm (Fin m)) (v : ℕ → Shell m → ℂ) :
    softMarkPerm π (softMarkPerm τ v) = softMarkPerm (τ.trans π) v := rfl

private theorem SoftMarkWord.perm (h : SoftMarkWord c D s U n v) (σ : Equiv.Perm (Fin m)) :
    SoftMarkWord c D s U n (softMarkPerm σ v) := by
  cases h with
  | start l τ => rw [perm_comp]; exact .start l _
  | split h X τ => rw [perm_comp]; exact .split h X _
  | join h X τ => rw [perm_comp]; exact .join h X _

theorem softMark_word (h : FastTreeBranchFrom (fun _ => True) c D s s U n b i v) :
    SoftMarkWord c D s U n (softMarkStrip s v) := by
  induction h with
  | start l =>
    rw [softMarkStrip_start]
    exact .start l (Equiv.refl _)
  | @perm _ _ _ _ w _ σ ih =>
    change SoftMarkWord _ _ _ _ _ (softMarkStrip s (softMarkPerm σ w))
    rw [softMarkStrip_perm]
    exact ih.perm σ
  | clock _ ih => rw [softMarkStrip_clock]; exact ih
  | split _ _ _ ih =>
    rw [softMarkStrip_split]
    exact ih.split _ (Equiv.refl _)
  | join _ _ _ ih =>
    rw [softMarkStrip_join]
    exact ih.join _ (Equiv.refl _)

theorem softMark_strip_lp {t : ℕ → ℝ} (h : ∀ j, MemLp (v j) 2 volume) :
    ∀ j, MemLp (softMarkStrip t v j) 2 volume := by
  intro j
  have he : Measurable (fun k : Shell m => cis (t j * (total k).1)) := by
    simp only [cis,fastTreeClock_total]
    fun_prop
  refine (h j).norm.mono' (he.aestronglyMeasurable.mul (h j).aestronglyMeasurable) ?_
  exact .of_forall fun k => by
    simp only [softMarkStrip,norm_mul,cis,Complex.norm_exp_I_mul_ofReal,one_mul,le_refl]

/-- Reverse the outgoing ordered walk and strip the terminal clock. -/
theorem softMark_word_test {power : ℕ} {W : ℕ → Unit → Sector slots}
    (h : FastTreeWalk c D (fun j _ => labTimedSector (s j) (V j)) n W)
    (hu : ∀ j, FastTreeL2 (U j)) (hv : ∀ j, FastTreeL2 (V j))
    (ht : ∀ (l : Spins m) (w : ℕ → Shell m → ℂ), SoftMarkWord c D s U n w →
      (∀ j, MemLp (w j) 2 volume) →
      Tendsto (fun j => (∫ k, conj (V j k l) * w j k) / (a j : ℂ)^power) atTop (𝓝 0)) :
    Tendsto (fun j => sectorInner (W j ()) (labTimedSector (s j) (U j)) /
      (a j : ℂ)^power) atTop (𝓝 0) := by
  let G (j : ℕ) (_ : Unit) := labTimedSector (s j) (U j)
  obtain ⟨Y,hY,he⟩ := h.transpose (fun j _ => fastTreeClock_l2 _ (hv j))
    (w := G) (fun j _ => fastTreeClock_l2 _ (hu j)) .start
  rw [zero_add] at hY
  have he' (j) : sectorInner (W j ()) (G j ()) =
      sectorInner (labTimedSector (s j) (V j)) (Y j ()) := by
    rw [← sectorInner_swap,he,sectorInner_swap]
  have he₀ (j) (b : Unit) : labTimedSector (s j-s j) (Y j b) = Y j b := by
    funext k l
    simp [labTimedSector,cis]
  have h₂ : FastTreeWalk c D (fun j b => labTimedSector (s j-s j) (Y j b)) 0 Y :=
    FastTreeWalk.start.congr fun j b => Eventually.of_forall fun _ => congrFun (he₀ j b) _
  simp_rw [show ∀ j, sectorInner (W j ()) (labTimedSector (s j) (U j)) =
    sectorInner (labTimedSector (s j) (V j)) (Y j ()) from he']
  refine hY.spin_pair_power h₂ (Nat.add_zero n) hu hv (initial := fun _ => True)
    (fun _ _ _ he => (he trivial).elim) ?_
  intro l w hw hm
  simp_rw [softMarkStrip_test s V w]
  exact ht l _ (softMark_word hw) (softMark_strip_lp hm)

end QG.Scalar.Scattering
