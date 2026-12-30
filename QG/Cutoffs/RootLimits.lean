import QG.Cutoffs.RootPowers

/-! Limit operators on all square-root damped inputs. The successive
graphs identify the operators before taking any operator norm limit. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {H : Hilbert} {ι : Type} {l : Filter ι} {A : ι → Op H} {C : ℝ}

theorem boundedPointwise [l.NeBot] {y : H.E → H.E}
    (ha : ∀ᶠ i in l, ‖A i‖ ≤ C) (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 (y v))) :
    ∃ B : Op H, ∀ v, B v = y v := by
  have hy : y ∈ closure (((↑) : Op H → H.E → H.E) '' Metric.closedBall 0 C) := by
    refine mem_closure_of_tendsto (tendsto_pi_nhds.mpr h) ?_
    filter_upwards [ha] with i hi
    exact ⟨A i,by simpa using hi,rfl⟩
  exact ⟨ContinuousLinearMap.ofMemClosureImageCoeBounded y
    (Metric.isBounded_closedBall (x := (0 : Op H)) (r := C)) hy,fun _ => rfl⟩

variable {c : Constants} {p : Plan c} {n : ℕ}

namespace RadialData
variable (I : RadialData p) (a : Site) (β : Decay)

theorem dampedBounds (v : (p.H a).E) :
    ProductBounds I.regulator a (fun m => atInput (I.visits.damped a m β 0) v) :=
  fun _ u _ hK => I.visits.dampedPowers (I.layers a) β (x := fun _ => v)
    (norm_nonneg _) (fun _ => le_rfl) hK (fun z => z.property) u

theorem smoothTail (v : (p.H a).E) :
    ∀ᶠ m in degreeTail a p.series, Runs (I.regulator.law a (some m)).dyn
      (atInput (I.visits.damped a m β 0) v) (rootInput c.quantum (p.coordinates a) β.val v) := by
  filter_upwards [I.finiteEq a,evenTail a p.series] with m hm he
  rw [hm]
  exact I.visits.dampedRuns a he m.2 β v

theorem smoothExists :
    ∃ Y : Products (p.H a), ∀ v,
      Runs (I.regulator.law a none).dyn (atInput Y v) (rootInput c.quantum (p.coordinates a) β.val v) ∧
      RawLimit (F := fun _ => p.H a) (degreeTail a p.series)
        (fun _ => LinearIsometryEquiv.refl ℂ _) (fun m => atInput (I.visits.damped a m β 0) v)
        (atInput Y v) := by
  let _ := degreeNonempty a p.series
  choose X hX using fun v => (I.limits a).2.1.products (I.smoothTail a β v)
    tendsto_const_nhds (I.dampedBounds a β v)
  have hb (n : ℕ) (w : Mixed n) (z : Sample n) :
      ∃ B : Op (p.H a), ∀ v, B v = X v n w z := by
    obtain ⟨_,_,hc⟩ := I.visits.dampedNorm (I.layers a) β 0 w (isCompact_singleton (x := z))
    exact boundedPointwise (A := fun m => I.visits.damped a m β 0 n w z)
      (hc.mono fun _ h => h z rfl)
      (fun v => ((hX v).2 n w {z} isCompact_singleton).tendsto_at rfl)
  choose B hB using hb
  refine ⟨B,fun v => ?_⟩
  have h : atInput B v = X v := funext fun n => funext fun w => funext fun z => hB n w z v
  constructor
  · exact h.symm ▸ (show Runs (I.regulator.law a none).dyn (X v)
      (rootInput c.quantum (p.coordinates a) β.val v) from (hX v).1)
  · rw [h]
    exact (hX v).2

def smooth : Products (p.H a) := (I.smoothExists a β).choose

theorem smoothedRuns (v : (p.H a).E) :
    Runs (I.regulator.law a none).dyn (atInput (I.smooth a β) v)
      (rootInput c.quantum (p.coordinates a) β.val v) :=
  ((I.smoothExists a β).choose_spec v).1

variable (k : ℕ)

theorem dampedExists :
    ∃ Z : Products (p.H a),
      (∀ n w z v, Graph (numberOp c.quantum (p.coordinates a) k)
        (I.smooth a β n w z v) (Z n w z v)) ∧
      ∀ v n w K, IsCompact K → ContinuousOn (atInput Z v n w) K ∧
        TendstoUniformlyOn (fun m => atInput (I.visits.damped a m β k) v n w) (atInput Z v n w)
          (degreeTail a p.series) K := by
  let W : (p.H a).E → ℕ × Wall → Values (I.regulator.H a) := fun v m =>
    atInput (I.visits.damped a m β k) v
  have hw (v : (p.H a).E) : ∀ᶠ m in degreeTail a I.regulator.series, ∀ n w z,
      Graph (numberPower I.regulator a k) (atInput (I.visits.damped a m β 0) v n w z)
        (W v m n w z) :=
    (evenTail a p.series).mono fun m he n w z => I.visits.dampedGraph a he m.2 β k n w z v
  choose Y hY using fun v : (p.H a).E =>
    (I.dampedBounds a β v).images (W := W v) (k := k) (I.smoothedRuns a β v)
      ((I.smoothExists a β).choose_spec v).2 (hw v)
  choose Z hZ using fun n w z =>
    boundedOnRange (A := I.smooth a β n w z) (numberOp_closed c.quantum (p.coordinates a) k)
      (u := fun v => Y v n w z) (fun v => (hY v).1 n w z)
  refine ⟨Z,fun n w z v => ?_,fun v => ?_⟩
  · rw [hZ]
    exact (hY v).1 n w z
  · rw [show atInput Z v = Y v from funext fun n => funext fun w => funext fun z => hZ n w z v]
    exact (hY v).2

def damped : Products (p.H a) := (I.dampedExists a β k).choose

theorem dampedGraph (n : ℕ) (w : Mixed n) (z : Sample n) (v : (p.H a).E) :
    Graph (numberOp c.quantum (p.coordinates a) k)
      (I.smooth a β n w z v) (I.damped a β k n w z v) :=
  (I.dampedExists a β k).choose_spec.1 n w z v

theorem dampedStrong (v : (p.H a).E) (w : Mixed n) {K : Set (Sample n)} (hK : IsCompact K) :
    ContinuousOn (atInput (I.damped a β k) v n w) K ∧
      TendstoUniformlyOn (fun m => atInput (I.visits.damped a m β k) v n w)
        (atInput (I.damped a β k) v n w) (degreeTail a p.series) K :=
  (I.dampedExists a β k).choose_spec.2 v n w K hK

theorem factor (w : Mixed n) (z : Sample n) :
    RightFactor c.quantum (p.coordinates a) (fun γ => I.damped a γ k n w z) :=
  RightFactor.ofGraphs fun γ v => ⟨_,(I.smoothedRuns a γ v).evaluates w z,
    I.dampedGraph a γ k n w z v⟩

end RadialData
end QG.Cutoffs
