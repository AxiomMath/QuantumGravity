import QG.Cutoffs.Mixed

/-! Compact comparison at one placement, including the energy pairing.
The comparison input only involves undifferentiated products. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Recognition

variable {H K : Hilbert} {hbar : ℝ} {D : Dynamics H hbar}
    {u v y w : H.E} {n : ℕ}

theorem rootOfGraph {A : Spectrum H} (hp : A.nonnegative) (h : Graph A.operator v y) :
    v ∈ A.root.domain := by
  let _ := A.finite v
  exact (rootDom hp v).mpr (((multMem A freqMeas v).mp h.choose).integrable
    (by norm_num)).re

/-- Polarization is linear on the right. In particular the extra energy
letter goes on the second product, after the last flight. -/
theorem energyPair {A : Spectrum H} (hp : A.nonnegative)
    (hu : Graph A.operator u w) (hv : Graph A.operator v y) :
    A.form u v ⟪u,y⟫_ℂ := by
  have hr := rootOfGraph hp hu
  have hs := rootOfGraph hp hv
  let x := A.root ⟨v,hs⟩
  have hx : Graph A.root v x := ⟨hs,rfl⟩
  have hxy : Graph A.root x y := by
    apply (Spectral.graphProduct radMeas radMeas hx).mpr
    refine (Spectral.graphCongr A (radMeas.mul radMeas) freqMeas ?_).mpr hv
    filter_upwards [positiveAE hp v] with e he
    simp only [Pi.mul_apply, rad, freq, ← Complex.ofReal_mul, Real.mul_self_sqrt he]
  refine ⟨_, x, ⟨hr,rfl⟩, hx, ?_⟩
  rw [← hxy.choose_spec]
  exact realSymmetric A measurable_id.sqrt ⟨u,hr⟩ ⟨x,hxy.choose⟩

theorem Runs.pair {X : Values H} (h : Runs D X) (L M : Terms n) (z : Sample n) :
    D.energy.form (combine X L z) (combine X M z)
      ⟪combine X L z, combine X (prepend .energy M) z⟫_ℂ :=
  energyPair D.positive (h.combineGraph .energy L z) (h.combineGraph .energy M z)

variable {ι : Type} {F : ι → Hilbert} {l : Filter ι} {U : ∀ i, Unitary (F i) K}
    {X : ∀ i, Values (F i)} {Y : Values K} {E : Dynamics K hbar}

/-- Strong comparison of undifferentiated words. Each compact family
includes all its Schwartz labels, directions, dates and real increments. -/
def RawLimit (l : Filter ι) (U : ∀ i, Unitary (F i) K)
    (X : ∀ i, Values (F i)) (Y : Values K) : Prop :=
  ∀ n (w : Mixed n) (B : Set (Sample n)), IsCompact B →
    TendstoUniformlyOn (fun i z => U i (X i n w z)) (Y n w) l B

theorem RawLimit.movingTerms (h : RawLimit l U X Y) (hy : Runs E Y)
    (L : Terms n) {B : Set (Sample n)} (hB : IsCompact B) {z : Sample n} (hz : z ∈ B) :
    Tendsto (fun p : ι × Sample n => U p.1 (combine (X p.1) L p.2))
      (l ×ˢ 𝓝[B] z) (𝓝 (combine Y L z)) := by
  induction L with
  | nil =>
    simp only [combineNil, map_zero]
    exact tendsto_const_nhds
  | cons a L ih =>
    rcases a with ⟨c,w⟩
    simp only [combineCons, map_add, map_smul]
    exact ((moving (h n w B hB) (hy.regular _ _ _ hB) hz).const_smul c).add ih

theorem RawLimit.terms (h : RawLimit l U X Y) (hy : Runs E Y)
    (L : Terms n) {B : Set (Sample n)} (hB : IsCompact B) :
    TendstoUniformlyOn (fun i z => U i (combine (X i) L z)) (combine Y L) l B :=
  compactUniform hB (hy.combineContinuous L hB) fun _ hz => h.movingTerms hy L hB hz

theorem RawLimit.pair (h : RawLimit l U X Y) (hy : Runs E Y)
    (L M : Terms n) {B : Set (Sample n)} (hB : IsCompact B) :
    TendstoUniformlyOn (fun i z => ⟪combine (X i) L z, combine (X i) M z⟫_ℂ)
      (fun z => ⟪combine Y L z, combine Y M z⟫_ℂ) l B := by
  apply compactUniform hB ((hy.combineContinuous L hB).inner (hy.combineContinuous M hB))
  intro z hz
  simpa only [LinearIsometryEquiv.inner_map_map] using
    (h.movingTerms hy L hB hz).inner (𝕜 := ℂ) (h.movingTerms hy M hB hz)

theorem RawLimit.columns (h : RawLimit l U X Y) {A : ∀ i, Dynamics (F i) hbar}
    (hx : ∀ᶠ i in l, Runs (A i) (X i)) (ha : ∀ i, HalfStep (A i))
    (hy : Runs E Y) (he : HalfStep E) :
    UniformColumns l A E U := by
  intro n w w' d d' B hB ε hε
  let L := derivatives hbar w d
  let M := derivatives hbar w' d'
  filter_upwards [hx, Metric.tendstoUniformlyOn_iff.mp (h.terms hy L hB) ε hε,
    Metric.tendstoUniformlyOn_iff.mp (h.terms hy M hB) ε hε,
    Metric.tendstoUniformlyOn_iff.mp (h.pair hy L (prepend .energy M) hB) ε hε]
    with i hi hu hv hb z hz
  refine ⟨_, _, _, _, _, _, hi.mixed (ha i) w d z, hi.mixed (ha i) w' d' z,
    hy.mixed he w d z, hy.mixed he w' d' z, ?_, ?_, hi.pair L M z, hy.pair L M z, ?_⟩
  · rw [← dist_eq_norm, dist_comm]
    exact hu z hz
  · rw [← dist_eq_norm, dist_comm]
    exact hv z hz
  · rw [← dist_eq_norm, dist_comm]
    exact hb z hz

end QG.Cutoffs
