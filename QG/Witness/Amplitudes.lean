import QG.Witness.StarSamples

/-! Scalar tests for a varying family of Hilbert spaces. Both finite
and entire oscillator laws have these successive graphs. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition Cutoffs

variable {hbar : ℝ} {ι : Type} {F : ι → Hilbert} {H : Hilbert} {l : Filter ι}
    {A : ∀ i, Dynamics (F i) hbar} {D : Dynamics H hbar}
    {X : ∀ i, Values (F i)} {Z : Values H} {U : ∀ i, Unitary (F i) H}

def Amplitudes (l : Filter ι) (A : ∀ i, Dynamics (F i) hbar) (D : Dynamics H hbar)
    (X : ∀ i, Values (F i)) (Z : Values H) : Prop :=
  ∀ n (w : Mixed n) K, IsCompact K →
    TendstoUniformlyOn (fun i z => ⟪(A i).S.vacuum,X i n w z⟫_ℂ)
      (fun z => ⟪D.S.vacuum,Z n w z⟫_ℂ) l K

variable (hx : ∀ i, Runs (A i) (X i)) (hz : Runs D Z)
include hx hz

theorem vacuumOfRaw (h : RawLimit l U X Z) :
    Tendsto (fun i => U i (A i).S.vacuum) l (𝓝 D.S.vacuum) := by
  let z := waitSample 0 0
  have ht := (h 1 [] {z} isCompact_singleton).tendsto_at (Set.mem_singleton z)
  rw [hz.start] at ht
  exact ht.congr fun i => congrArg (U i) ((hx i).start 1 z)

theorem amplitudesOfRaw (h : RawLimit l U X Z) : Amplitudes l A D X Z := by
  intro n w K hK
  have hv := vacuumOfRaw hx hz h
  apply compactUniform hK (continuousOn_const.inner (hz.regular n w K hK))
  intro z hm
  simpa only [Function.comp_apply, LinearIsometryEquiv.inner_map_map] using
    (hv.comp tendsto_fst).inner (𝕜 := ℂ) (moving (h n w K hK) (hz.regular n w K hK) hm)

namespace Amplitudes
variable (h : Amplitudes l A D X Z)
include h

set_option synthInstance.maxSize 1024 in
theorem pairing {n m k : ℕ} (u : Mixed n) (v : Mixed m)
    (p : Sample k → Sample n) (q : Sample k → Sample m) (hp : Continuous p) (hq : Continuous q)
    {K : Set (Sample k)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i z => ⟪X i n u (p z),X i m v (q z)⟫_ℂ)
      (fun z => ⟪Z n u (p z), Z m v (q z)⟫_ℂ) l K := by
  let f (z : Sample k) := pairedSample (p z) (q z)
  have hc : Continuous f := pairedContinuous.comp (hp.prodMk hq)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (h _ (pairedWord u v) _ (hK.image hc)) ε hε] with i hi z hm
  rw [pairedMoment hz,pairedMoment (hx i)]
  exact hi _ (Set.mem_image_of_mem _ hm)

theorem norms (n : ℕ) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i z => ‖X i n w z‖) (fun z => ‖Z n w z‖) l K := by
  have hu := h.pairing hx hz w w id id continuous_id continuous_id hK
  have hc := hz.regular n w K hK
  apply compactUniform hK hc.norm
  intro z hm
  have ht := ((Complex.continuous_re.tendsto _).comp (moving hu (hc.inner hc) hm)).sqrt
  simpa only [Function.comp_apply,id_eq,← RCLike.re_to_complex,inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)] using ht

end Amplitudes
end QG.Witness
