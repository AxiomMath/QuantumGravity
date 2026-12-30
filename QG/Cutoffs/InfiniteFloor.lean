import QG.Cutoffs.ShapePhase
import QG.Cutoffs.LevelGrid

/-! The first quadratic floor at infinite degree. Recover a full energy graph pair on each
finite law. Charge the occupation form on a finite set first, without any count-dependent
cutoff. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Approximation

variable {c : Constants} {p : Plan c} {q : Degrees} {r : References p}

theorem PaddedData.infiniteNumber (D : PaddedData p q r) (a : Site) :
    let A := D.direct.regulator.law a none
    ∀ v y, Graph A.dyn.energy.operator v y →
      Summable (numberTerm c.quantum (p.coordinates a) v) ∧
      (r a).rate * ∑' m, numberTerm c.quantum (p.coordinates a) v m ≤
        (⟪v,y⟫_ℂ).re + A.bottom * ‖v‖ ^ 2 := by
  intro A v y hv
  let R := D.direct.regulator
  let l := degreeTail a p.series
  let _ := degreeNonempty a p.series
  obtain ⟨x,t,hg,hx,ht⟩ := rawRecovery (D.direct.degree.resolvents a) ((A.shifted _ _).mp hv)
  let e := fun m => (R.law a (some m)).bottom
  let z := fun m => t m - e m • x m
  have he : Tendsto e l (𝓝 A.bottom) := D.direct.degree.bottoms a
  have hz : Tendsto z l (𝓝 y) := by
    have hy := ht.sub (he.smul hx)
    rw [add_sub_cancel_right] at hy
    exact hy
  let f := numberTerm c.quantum (p.coordinates a)
  have hn (u) (m) : 0 ≤ f u m := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  obtain ⟨j,_,ha⟩ := someBox a
  have hsum (s : Finset (Occupation (a.g+a.s))) :
      ∑ m ∈ s, f v m ≤ ((⟪v,y⟫_ℂ).re + A.bottom * ‖v‖ ^ 2) / (r a).rate := by
    have hs : Tendsto (fun i => ∑ m ∈ s, f (x i) m) l (𝓝 (∑ m ∈ s, f v m)) :=
      tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul
        ((tendsto_const_nhds.inner (𝕜 := ℂ) hx).norm.pow 2)
    refine le_of_tendsto_of_tendsto hs
      ((((Complex.continuous_re.tendsto _).comp (hx.inner (𝕜 := ℂ) hz)).add
        (he.mul (hx.norm.pow 2))).div_const _) ?_
    refine degreeEventually.mpr ⟨q.J (max (counts a).index j),fun d hd he' _ w => ?_⟩
    let i := (d,w)
    have hy : Graph (R.law a (some i)).dyn.energy.operator (x i) (z i) :=
      ((R.law a (some i)).shifted _ _).mpr (by
        rw [show z i = t i - e i • x i from rfl]
        exact (sub_add_cancel (t i) (e i • x i)).symm ▸ hg i)
    have hL : R.law a (some i) = atDegree p (refVector r) a d he' w :=
      siteLaw_even _ _ _ _ _ he' _
    rw [hL] at hy
    obtain ⟨hf,hb⟩ := D.stages.finite_number a j ha d he' hd w _ _ hy
    refine (hf.sum_le_tsum s fun m _ => hn (x i) m).trans ((le_div_iff₀' (r a).positive).mpr ?_)
    change _ ≤ (⟪x i,z i⟫_ℂ).re + (R.law a (some i)).bottom * ‖x i‖ ^ 2
    rw [hL]
    exact hb
  exact ⟨summable_of_sum_le (hn v) hsum,(le_div_iff₀' (r a).positive).mp
    (Real.tsum_le_of_sum_le (hn v) hsum)⟩

/-- The floor in total number and the trial comparison hold
simultaneously, including the limiting shifted graph. -/
theorem PaddedData.numberAtLevel (D : PaddedData p q r) (a : Site) (j : ℕ)
    (ha : InBox a j) (l : Level)
    (hl : l = none ∨ ∃ d t, Even d ∧ q.J (max (counts a).index j) ≤ d ∧ l = some (d,t)) :
    let A := D.direct.regulator.law a l
    ∀ v y, Graph A.dyn.energy.operator v y →
      Summable (numberTerm c.quantum (p.coordinates a) v) ∧
      (r a).rate * ∑' m, numberTerm c.quantum (p.coordinates a) v m ≤
        (⟪v,y⟫_ℂ).re + A.bottom * ‖v‖ ^ 2 := by
  rcases hl with rfl | ⟨d,w,hd,hi,rfl⟩
  · exact D.infiniteNumber a
  · have he : D.direct.regulator.law a (some (d,w)) =
        atDegree p (refVector r) a d hd w :=
      siteLaw_even p (refVector r) _ a d hd w
    rw [he]
    exact D.stages.finite_number a j ha d hd hi w

theorem PaddedData.bottomAtLevel (D : PaddedData p q r) (a : Site) {j : ℕ} (hj : 1 ≤ j)
    (ha : InBox a j) (l : Level)
    (hl : l = none ∨ ∃ d t, Even d ∧ q.J (max (counts a).index j) ≤ d ∧ l = some (d,t)) :
    (D.direct.regulator.law a l).bottom ∈ Set.Icc (max 0 (r a).κ) (r a).limit := by
  let A := D.direct.regulator.law a l
  let v := A.dyn.S.vacuum
  have hg : Graph A.dyn.energy.operator v 0 :=
    (A.shifted _ _).mpr (by rw [zero_add]; exact A.attained)
  have hn := (D.numberAtLevel a j ha l hl v 0 hg).2
  rw [inner_zero_right,Complex.zero_re,zero_add,show ‖v‖ = 1 from vacuumNorm _,one_pow,mul_one] at hn
  have ht := (D.groundAtLevel a hj ha l hl).1
  exact ⟨max_le ((mul_nonneg (r a).positive.le (tsum_nonneg fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans hn) (bottom_floor ht),ht.cap⟩

/-- A vanishing trial ceiling on the count tail controls the unsubtracted bottoms for every
admissible degree or infinity. For the band choice one can use κ + Δ/8 ≤ δ ≤ 1/j. -/
theorem PaddedData.bottomCounts (D : PaddedData p q r) (bg bs : ℕ)
    (h : Tendsto (fun i : Setting bg bs p.series.threshold => (r (site i)).limit)
      (Setting.removal bg bs p.series.threshold) (𝓝 0)) :
    Tendsto (fun i : LevelSetting bg bs p.series.threshold =>
      (D.direct.regulator.law (site i.setting) i.level).bottom)
      (levelGrid bg bs p.series.threshold).tail (𝓝 0) := by
  have ht : Tendsto (fun i : LevelSetting bg bs p.series.threshold => i.setting)
      (levelGrid bg bs p.series.threshold).tail (Setting.removal bg bs p.series.threshold) :=
    tendsto_comap_iff.mpr tendsto_comap
  let j := max 1 (max bg bs)
  have he : ∀ᶠ i in (levelGrid bg bs p.series.threshold).tail,
      (D.direct.regulator.law (site i.setting) i.level).bottom ∈
        Set.Icc (max 0 (r (site i.setting)).κ) (r (site i.setting)).limit := by
    refine (levelGrid bg bs p.series.threshold).rectangle.mpr ⟨j,fun i hg _ => ?_⟩
    apply D.bottomAtLevel _ (le_max_left _ _) (settingBox i.setting)
    have hi : j ≤ (counts (site i.setting)).index :=
      le_trans hg (le_countIndex i.setting.g i.setting.s i.setting.g_pos).1
    rw [max_eq_left hi]
    rcases i.eligible with h0|⟨d,w,hd,hl,he⟩
    · exact Or.inl h0
    · have htq := congrFun (congrFun D.stages.threshold i.setting.g) i.setting.s
      exact Or.inr ⟨d,w,hd,htq.ge.trans hl,he⟩
  exact squeeze_zero' (he.mono fun _ h' => (le_max_left _ _).trans h'.1)
    (he.mono fun _ h' => h'.2) (h.comp ht)

end QG.Cutoffs
