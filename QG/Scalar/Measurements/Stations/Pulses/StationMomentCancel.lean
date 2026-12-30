import QG.Scalar.Measurements.Stations.Pulses.StationMomentCancelDefs
import QG.Scalar.Measurements.Stations.Pulses.StationMomentPartition
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {β ι : Type}

private theorem stationMomentAt_slots (i : ι) (l : List β) (x : β × Bool → ι)
    (s : β × Bool → Bool) (m : β → Bool) :
    stationMomentAt i (stationMomentSlots l x s m) =
      l.flatMap (fun b => if m b then
        stationMomentAt i [(x (b,false),s (b,false)),(x (b,true),s (b,true))] else []) := by
  simp only [stationMomentAt, stationMomentSlots, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro b _
  cases m b <;> rfl

private theorem flatMap_single_contribution {α γ : Type} {b : α} {l : List α}
    (hl : l.Nodup) (hb : b ∈ l) (g : α → List γ) (hg : ∀ c, c ≠ b → g c = []) :
    l.flatMap g = g b := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    obtain ⟨hcl, hl⟩ := List.nodup_cons.mp hl
    by_cases hcb : c = b
    · subst c
      have hrest : l.flatMap g = [] :=
        List.flatMap_eq_nil_iff.mpr fun a ha => hg a (fun hab => hcl (hab ▸ ha))
      simp [hrest]
    · have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left (fun hbc => hcb hbc.symm)
      simp [hg c hcb, ih hl hbl]

variable [Fintype β] [Fintype ι]

/-- An isolated site contributes zero after centering the factor that contains it. -/
theorem stationMomentCancel (l : List β) (hl : l.Nodup) (hc : ∀ b, b ∈ l)
    (x : β × Bool → ι) (s : β × Bool → Bool) (τ : ι → List Bool → ℂ)
    (h₀ : ∀ i, τ i [] = 1) (h₁ : ∀ i t, τ i [t] = 0) (h : ¬ stationMomentPaired x) :
    stationMomentCentered l x s (stationMomentMean τ x s) τ = 0 := by
  unfold stationMomentPaired at h
  obtain ⟨b, hb⟩ := Classical.not_forall.mp h
  obtain ⟨t, ht⟩ := Classical.not_forall.mp hb
  let i := x (b,t)
  have hisolated (c : β) (u : Bool) (hcb : c ≠ b) : x (c,u) ≠ i :=
    fun hci => ht ⟨c, u, hcb, hci.symm⟩
  let block (j : ι) (c : β) : List Bool :=
    stationMomentAt j [(x (c,false),s (c,false)),(x (c,true),s (c,true))]
  have hat (m : β → Bool) :
      stationMomentAt i (stationMomentSlots l x s m) = if m b then block i b else [] := by
    rw [stationMomentAt_slots]
    exact flatMap_single_contribution hl (hc b) (fun c => if m c then block i c else [])
      (fun c hcb => by simp [block, stationMomentAt, hisolated c false hcb, hisolated c true hcb])
  let mean := stationMomentMean τ x s
  let weight (m : β → Bool) (c : β) : ℂ := if m c then 1 else -mean c
  let path (m : β → Bool) (j : ι) : ℂ := τ j (stationMomentAt j (stationMomentSlots l x s m))
  change (∑ m : β → Bool, (∏ c, weight m c) * ∏ j, path m j) = 0
  by_cases hsame : x (b,false) = x (b,true)
  · have hfalse : x (b,false) = i := by cases t <;> simp [i, hsame]
    have htrue : x (b,true) = i := hsame.symm.trans hfalse
    have hblock : block i b = [s (b,false), s (b,true)] := by
      simp [block, stationMomentAt, hfalse, htrue]
    have hmean : mean b = τ i [s (b,false), s (b,true)] := by
      simp [mean, stationMomentMean, hfalse, htrue]
    have hpath (m : β → Bool) : path m i = if m b then mean b else 1 := by
      dsimp only [path]
      rw [hat, hblock, hmean]
      cases m b <;> simp [h₀]
    have hpath_off (m n : β → Bool) (hagree : ∀ c, c ≠ b → m c = n c)
        (j : ι) (hj : j ≠ i) : path m j = path n j := by
      simp only [path, stationMomentAt_slots]
      congr 1
      apply List.flatMap_congr
      intro c _
      by_cases hcb : c = b
      · subst c
        simp [stationMomentAt, hfalse, htrue, Ne.symm hj]
      · rw [hagree c hcb]
    let flip (m : β → Bool) : β → Bool := Function.update m b (!(m b))
    have flip_at (m : β → Bool) : flip m b = !(m b) := by simp [flip]
    have flip_off (m : β → Bool) (c : β) (hcb : c ≠ b) : flip m c = m c := by simp [flip, hcb]
    apply Finset.sum_ninvolution flip
    · intro m
      let R := ∏ c ∈ Finset.univ.erase b, weight m c
      let Q := ∏ j ∈ Finset.univ.erase i, path m j
      have hfactor (n : β → Bool) (hagree : ∀ c, c ≠ b → n c = m c) :
          (∏ c, weight n c) * (∏ j, path n j) =
            (if n b then mean b else -mean b) * (R * Q) := by
        have hr : (∏ c ∈ Finset.univ.erase b, weight n c) = R := by
          apply Finset.prod_congr rfl
          intro c hc'
          simp [weight, hagree c (Finset.mem_erase.mp hc').1]
        have hq : (∏ j ∈ Finset.univ.erase i, path n j) = Q :=
          Finset.prod_congr rfl fun j hj => hpath_off n m hagree j (Finset.mem_erase.mp hj).1
        rw [← Finset.mul_prod_erase _ (weight n) (Finset.mem_univ b),
          ← Finset.mul_prod_erase _ (path n) (Finset.mem_univ i), hr, hq, hpath]
        cases hn : n b <;> simp [weight, hn, mul_assoc, mul_left_comm]
      rw [hfactor m (fun _ _ => rfl), hfactor (flip m) (flip_off m), flip_at]
      cases m b <;> simp [neg_mul]
    · intro m _ hfixed
      have heq : (!(m b)) = m b := (flip_at m).symm.trans (congrFun hfixed b)
      cases hm : m b <;> simp [hm] at heq
    · intro m
      exact Finset.mem_univ _
    · intro m
      funext c
      by_cases hcb : c = b
      · subst c
        rw [flip_at, flip_at, Bool.not_not]
      · rw [flip_off _ _ hcb, flip_off _ _ hcb]
  · have hsingle : τ i (block i b) = 0 := by
      cases t <;> simp [block, stationMomentAt, i, hsame, Ne.symm hsame, h₁]
    apply Finset.sum_eq_zero
    intro m _
    cases hm : m b with
    | false =>
      have hw : weight m b = 0 := by simp [weight, mean, stationMomentMean, hm, hsame]
      rw [← Finset.mul_prod_erase _ (weight m) (Finset.mem_univ b), hw, zero_mul, zero_mul]
    | true =>
      have hp : path m i = 0 := by simpa [path, hat, hm] using hsingle
      rw [← Finset.mul_prod_erase _ (path m) (Finset.mem_univ i), hp, zero_mul, mul_zero]

end QG.Scalar.Measurements.Stations
