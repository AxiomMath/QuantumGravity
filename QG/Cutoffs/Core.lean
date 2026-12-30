import QG.Cutoffs.Temporary
import QG.Oscillator.Wall

/-! Testing unsubtracted resolvents on the range of the whole Hermite
core. The jet representatives need only agree as real polynomials. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Geometry

variable {H : Hilbert} {hbar : ℝ} {n : ℕ}

def Applied (U : H.E ≃ₗᵢ[ℂ] Osc n) (hbar : ℝ) (q : ℕ → SymbolPoly n)
    (f : Wave n) (v : H.E) : Prop :=
  ∃ y : ℕ → H.E, (∀ d, Represents U (y d) (quantize hbar (q d) f)) ∧
    Tendsto y atTop (𝓝 v)

theorem appliedIff (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (q : ℕ → SymbolPoly n) (p : CorePoly n) (v : H.E) :
    Applied U hbar q (realize hbar p) v ↔
      Tendsto (fun d => core hh U (polyQuant hbar (q d) p)) atTop (𝓝 v) := by
  constructor
  · rintro ⟨y,hy,ht⟩
    exact ht.congr fun d => (represents_iff hh U _ _).mp
      (by rw [← quantize_realize hh]; exact hy d)
  · intro ht
    exact ⟨_, fun d => by rw [quantize_realize hh]; exact core_rep hh U _, ht⟩

/-- On-core closure for the series from convergence of the integer
partial sums. Odd and even degrees use the same limiting action. -/
theorem appliedCore (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    {q : ℕ → SymbolPoly n} {T : PartialOp H} {L : CorePoly n → H.E}
    (hl : ∀ p, Tendsto (fun d => core hh U (polyQuant hbar (q d) p)) atTop (𝓝 (L p)))
    (hg : ∀ v w, Graph T v w ↔
      (v,w) ∈ closure (Set.range fun p => (core hh U p, L p))) :
    OnCore T U hbar (Applied U hbar q) := by
  constructor
  · intro f hf
    obtain ⟨p,rfl⟩ := hermite_iff.mp hf
    exact ⟨_, _, core_rep hh U p, (appliedIff hh U _ _ _).mpr (hl p),
      (hg _ _).mpr (subset_closure ⟨p,rfl⟩)⟩
  · have he : {a : H.E × H.E | ∃ f, Hermite hbar f ∧ Represents U a.1 f ∧
        Applied U hbar q f a.2} = Set.range (fun p => (core hh U p, L p)) := by
      ext ⟨v,w⟩
      constructor
      · rintro ⟨f,hf,hv,hw⟩
        obtain ⟨p,rfl⟩ := hermite_iff.mp hf
        exact ⟨p, Prod.ext ((represents_iff hh U _ _).mp hv).symm
          (tendsto_nhds_unique (hl p) ((appliedIff hh U _ _ _).mp hw))⟩
      · rintro ⟨p,hp⟩
        rw [← hp]
        exact ⟨_, hermite_iff.mpr ⟨p,rfl⟩, core_rep hh U p, (appliedIff hh U _ _ _).mpr (hl p)⟩
    rw [he]
    exact hg

variable {c : Constants} {r : Regulator c} {a : Site}

theorem walledGraph (r : Regulator c) {d : ℕ} (he : Even d)
    (hd : r.series.threshold a.g a.s ≤ d) (s : Wall)
    {q : SymbolPoly (a.g+a.s)} (hq : Jet r.chart r.series (r.basis a) d q)
    (p : CorePoly (a.g+a.s)) :
    Graph (r.law a (some (d,s))).raw (core c.quantum (r.coordinates a) p)
      (core c.quantum (r.coordinates a) (polyQuant c.hbar q p) +
        wallImage c.quantum (r.coordinates a) r.series p (d,s)) := by
  obtain ⟨u,v,hu,hv,hcore,_,_⟩ := r.prescribed a d he hd s
  rw [r.axes] at hu
  rw [r.sameSpace] at hcore
  have hm := wall_unique hu hq hv (addWall_spec r.series d s q)
  have h := core_graph c.quantum (r.coordinates a) hcore p
  rw [polyQuant_eq_weyl, symbol_eq_of_real (fun x => congrFun hm (realPoint x)),
    ← polyQuant_eq_weyl, wall_quant_core c.quantum (r.coordinates a)] at h
  exact h

theorem walledApplied {q : ℕ → SymbolPoly (a.g+a.s)}
    (hq : ∀ d, Jet r.chart r.series (r.basis a) d (q d))
    {f : Wave (a.g+a.s)} (hf : Hermite c.hbar f) {v w : (r.H a).E}
    (hv : Represents (r.coordinates a) v f) (hw : Applied (r.coordinates a) c.hbar q f w) :
    ∃ y, (∀ᶠ m in degreeTail a r.series, Graph (r.law a (some m)).raw v (y m)) ∧
      Tendsto y (degreeTail a r.series) (𝓝 w) := by
  obtain ⟨p,rfl⟩ := hermite_iff.mp hf
  rw [(represents_iff c.quantum _ _ _).mp hv]
  have hd : Tendsto Prod.fst (degreeTail a r.series) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hu := ((appliedIff c.quantum _ _ _ _).mp hw).comp hd
  have ht := hu.add (wallImageZero c.quantum (r.coordinates a) r.series p a)
  rw [add_zero] at ht
  exact ⟨_, degreeEventually.mpr ⟨0, fun d _ he h s => walledGraph r he h s (hq d) p⟩, ht⟩

def CoreImages (r : Regulator c) (a : Site) : Prop :=
  ∀ f, Hermite c.hbar f → ∀ v, Represents (r.coordinates a) v f →
    ∃ y w, (∀ᶠ m in degreeTail a r.series, Graph (r.law a (some m)).raw v (y m)) ∧
      Tendsto y (degreeTail a r.series) (𝓝 w)

def RawAt (r : Regulator c) (a : Site) : Prop :=
  ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v) (degreeTail a r.series)
    (𝓝 (resolvent (r.law a none) v))

/-- Compactness and the ground estimates are unnecessary for this
direction. Apply the wall comparison to each individual graph pair. -/
theorem rawOfEntire {F : Point a → ℂ} (h : EntireSymbol r a F) :
    RawAt r a ∧ CoreImages r a := by
  obtain ⟨_,q,hq,_,hc,hd⟩ := h
  constructor
  · exact rawResolventOfCore (fun v w h => (hd v w).mp h)
      (fun _ ⟨_,hf,hv,hw⟩ => walledApplied hq hf hv hw)
  · intro f hf v hv
    obtain ⟨_,w,_,hw,_⟩ := hc f hf
    obtain ⟨y,hy,ht⟩ := walledApplied hq hf hv hw
    exact ⟨y,w,hy,ht⟩

end QG.Cutoffs
