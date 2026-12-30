import QG.Cutoffs.RadialData

/-! Identify every number graph by closing the next higher estimate
along moving compact samples. Applies to the ground column and to a
fixed input on the range of the right exponential. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {c : Constants} {r : Regulator c} {a : Site} {k : ℕ}
    {X W : ℕ × Wall → Values (r.H a)} {Y : Values (r.H a)} {v : (r.H a).E}

theorem ProductBounds.images (h : ProductBounds r a X)
    (hr : Runs (r.law a none).dyn Y v)
    (hu : RawLimit (F := fun _ => r.H a) (degreeTail a r.series)
      (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E) X Y)
    (hw : ∀ᶠ m in degreeTail a r.series, ∀ n w z,
      Graph (numberPower r a k) (X m n w z) (W m n w z)) :
    ∃ Z : Values (r.H a),
      (∀ n w z, Graph (numberPower r a k) (Y n w z) (Z n w z)) ∧
      ∀ n w K, IsCompact K → ContinuousOn (Z n w) K ∧
        TendstoUniformlyOn (fun m => W m n w) (Z n w) (degreeTail a r.series) K := by
  let _ := degreeNonempty a r.series
  have atPoint (n : ℕ) (w : Mixed n) (z : Sample n) :
      ∃ y, Graph (numberPower r a k) (Y n w z) y := by
    obtain ⟨y,hy,_⟩ := (h n w {z} isCompact_singleton).graphLimit tendsto_id
      (fun _ => ⟨z,rfl⟩) ((hu n w _ isCompact_singleton).tendsto_at (Set.mem_singleton z))
      k (w := fun m => W m n w z) (hw.mono fun _ hm => hm n w z)
    exact ⟨y,hy⟩
  choose Z hZ using atPoint
  refine ⟨Z,hZ,fun n w K hK => ?_⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm : MovingLimit (degreeTail a r.series) (fun m (t : K) => X m n w t)
      (fun t => Y n w t) :=
    movingOfUniform (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hu n w K hK))
      (continuousOn_iff_continuous_domRestrict.mp (hr.regular n w K hK))
  have hl : MovingLimit (degreeTail a r.series) (fun m (t : K) => W m n w t)
      (fun t => Z n w t) := by
    intro t
    obtain ⟨y,hy,hlim⟩ := (h n w K hK).graphLimit tendsto_fst Prod.snd (hm t)
      k (w := fun i => W i.1 n w i.2) ((tendsto_fst.eventually hw).mono fun i hi => hi n w i.2)
    rwa [graphUnique hy (hZ n w t)] at hlim
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr hl.continuous,
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hl.uniform⟩

variable {p : Plan c} {n : ℕ}

namespace RadialData
variable (I : RadialData p) (a : Site) (k : ℕ)

theorem finiteGraphs :
    ∀ᶠ m in degreeTail a p.series, ∀ n w z, Graph (numberPower I.regulator a k)
      (I.visits.values a m n w z) (I.visits.images k a m n w z) :=
  (evenTail a p.series).mono fun m hm n w => (I.visits.number a m.1 hm m.2 k n w).2

theorem graphLimits :
    ∃ Z : Values (p.H a),
      (∀ n w z, Graph (numberPower I.regulator a k) (I.values a n w z) (Z n w z)) ∧
      ∀ n w K, IsCompact K → ContinuousOn (Z n w) K ∧
        TendstoUniformlyOn (fun m => I.visits.images k a m n w) (Z n w) (degreeTail a p.series) K :=
  (I.bounds a).images (I.atSite a).1 (I.atSite a).2 (I.finiteGraphs a k)

def images : Values (p.H a) := (I.graphLimits a k).choose

theorem graph (w : Mixed n) (z : Sample n) :
    Graph (numberPower I.regulator a k) (I.values a n w z) (I.images a k n w z) :=
  (I.graphLimits a k).choose_spec.1 n w z

theorem imageLimit (w : Mixed n) {K : Set (Sample n)} (hK : IsCompact K) :
    ContinuousOn (I.images a k n w) K ∧
      TendstoUniformlyOn (fun m => I.visits.images k a m n w) (I.images a k n w)
        (degreeTail a p.series) K :=
  (I.graphLimits a k).choose_spec.2 n w K hK

theorem terms (L : Terms n) {K : Set (Sample n)} (hK : IsCompact K) :
    ContinuousOn (combine (I.images a k) L) K ∧
      TendstoUniformlyOn (fun m => combine (I.visits.images k a m) L)
        (combine (I.images a k) L) (degreeTail a p.series) K := by
  refine ⟨?_,uniformImages L fun w => (I.imageLimit a k w hK).2⟩
  induction L with
  | nil => exact continuousOn_const
  | cons b L ih =>
    rcases b with ⟨d,w⟩
    rw [show combine (I.images a k) ((d,w) :: L) =
      fun z => d • I.images a k n w z + combine (I.images a k) L z from
        funext (combineCons _ _ _ _)]
    exact ((I.imageLimit a k w hK).1.const_smul d).add ih

end RadialData
end QG.Cutoffs
