import QG.Scalar.Fields.Occupation.NumberIsometry
import QG.Boson.Free

/-! The rounded and active energies on the installed sectors, and the
joint sharp mask before the triple spectral projection. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace QG.Scalar.Fields
open ScalarModel BH Boson

variable {H : Hilbert} {c : Constants} {x : Realized c}

def roundedObservable (c : Constants) : ShellObservable ℝ where
  value _ := Guard.A c
  measurable := measurable_guardA c
  perm _ σ k := Equiv.sum_comp σ fun i => rounded (frequency c (k i))

def ratioObservable (c : Constants) : ShellObservable ℝ where
  value _ := Guard.B c
  measurable := measurable_guardB c
  perm _ σ k := Equiv.sum_comp σ fun i => Guard.leg c (k i) ^ 2 / (1 + Guard.leg c (k i))

def roundedRatioObservable (c : Constants) : ShellObservable (ℝ × ℝ) where
  value _ k := (Guard.A c k, Guard.B c k)
  measurable n := (measurable_guardA c n).prodMk (measurable_guardB c n)
  perm n σ k := Prod.ext ((roundedObservable c).perm n σ k) ((ratioObservable c).perm n σ k)

def activeObservable (c : Constants) (b R : ℝ) : ShellObservable ℝ where
  value _ k := sumEnergy c k (scaledEdge b R)
  measurable n := measurable_activeEnergy c n b R
  perm _ σ k := Equiv.sum_comp σ fun i => scaledEdge b R (frequency c (k i))

theorem shell_diagonal (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (a : ShellObservable ℝ) :
    diagonal x (a.spectral S) (fun n k _ => a.value n k) := by
  intro D hD n v
  rw [hF]
  filter_upwards [a.spectral_event S D hD n v] with k hk j
  exact (congrFun hk j).trans (by split <;> rfl)

theorem rounded_diagonal (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    diagonal x ((roundedObservable c).spectral S) (fun _ k _ => Guard.A c k) :=
  shell_diagonal S hF _

theorem ratio_diagonal (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    diagonal x ((ratioObservable c).spectral S) (fun _ k _ => Guard.B c k) :=
  shell_diagonal S hF _

theorem active_diagonal (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (s : Schedule) (j : ℕ) :
    diagonal x ((activeObservable c (s.band j) (r j)).spectral S)
      (fun _ k _ => sumEnergy c k (scaledEdge (s.band j) (r j))) :=
  shell_diagonal S hF _

theorem shell_commute {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (S : Sectors H) (a : ShellObservable X) (b : ShellObservable Y)
    {D : Set X} {E : Set Y} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    Commute ((a.spectral S).P D) ((b.spectral S).P E) := by
  change (a.spectral S).P D * (b.spectral S).P E = (b.spectral S).P E * (a.spectral S).P D
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [a.spectral_event S D hD n ((b.spectral S).P E v),
    b.spectral_event S E hE n ((a.spectral S).P D v),
    a.spectral_event S D hD n v, b.spectral_event S E hE n v] with k had hbe ha hb
  simp only [mul_apply_eq_comp, had, hbe, ha, hb]
  split_ifs <;> rfl

abbrev GuardData := ℝ × ℝ × Space3 × ℝ

def guardObservable (c : Constants) (s : Schedule) : ShellObservable GuardData where
  value _ k := (Guard.A c k, Guard.B c k, c.length • (∑ i, k i), Guard.square c s k)
  measurable n := (measurable_guardA c n).prodMk ((measurable_guardB c n).prodMk
    (Measurable.prodMk (by fun_prop) (measurable_guardSquare c s n)))
  perm n σ k := by
    have ha : Guard.A c (k ∘ σ) = Guard.A c k := (roundedObservable c).perm n σ k
    have hb : Guard.B c (k ∘ σ) = Guard.B c k := (ratioObservable c).perm n σ k
    have he (j : ℕ) :
        (∑ i, if Guard.band c j ((k ∘ σ) i) then (Guard.leg c ((k ∘ σ) i)) ^ 2 else 0) =
          ∑ i, if Guard.band c j (k i) then (Guard.leg c (k i)) ^ 2 else 0 :=
      Equiv.sum_comp σ (fun i => if Guard.band c j (k i) then (Guard.leg c (k i)) ^ 2 else 0)
    simp only [Guard.square, ha, hb, he, show (∑ i, (k ∘ σ) i) = ∑ i, k i from Equiv.sum_comp σ k]

def sharpRegion (base J : ℝ) : Set GuardData :=
  {p | base ≤ p.1 ∧ 1 + p.2.1 ≤ p.1 ^ (3/4 : ℝ) ∧
    ‖p.2.2.1‖ ≤ p.1 / (1000 * Real.log p.1) ∧ J ≤ p.2.2.2}

private theorem sharpRegion_measurable (base J : ℝ) : MeasurableSet (sharpRegion base J) := by
  simp only [sharpRegion, Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | fun_prop

theorem measurable_sharp (c : Constants) (s : Schedule) (base J : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | Guard.sharp c s base J k} :=
  (sharpRegion_measurable base J).preimage ((guardObservable c s).measurable n)

variable (c : Constants) (s : Schedule) (base J : ℝ) (S : Sectors H)

def sharpProjection : Op H :=
  ((guardObservable c s).spectral S).P (sharpRegion base J)

theorem sharpProjection_wave (v : H.E) (n : ℕ) : ∀ᵐ k ∂volume,
    S.wave n (sharpProjection c s base J S v) k =
      if Guard.sharp c s base J k then S.wave n v k else 0 :=
  (guardObservable c s).spectral_event S _ (sharpRegion_measurable base J) n v

theorem sharpProjection_spec :
    IsSelfAdjoint (sharpProjection c s base J S) ∧
      sharpProjection c s base J S * sharpProjection c s base J S = sharpProjection c s base J S := by
  let A := (guardObservable c s).spectral S
  have hm := sharpRegion_measurable base J
  refine ⟨A.symm _ hm, ?_⟩
  rw [sharpProjection, ← A.inter _ _ hm hm, Set.inter_self]

theorem sharpProjection_commute {X : Type} [MeasurableSpace X] (a : ShellObservable X)
    {D : Set X} (hD : MeasurableSet D) :
    Commute (sharpProjection c s base J S) ((a.spectral S).P D) :=
  shell_commute S _ _ (sharpRegion_measurable base J) hD

end QG.Scalar.Fields
