import QG.Witness.Amplitudes
import QG.Cutoffs.Identification

/-! Test scalar vacuum amplitudes of single words. The phase
comparison at the same site is visible across distinct levels. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {bg bs : ℕ}
  {X : FiniteValues r} {Z : Values C.H} {U : Placement r C}

abbrev sampleLaw (r : Regulator c) (i : Setting bg bs r.series.threshold) :=
  (r.law (site i) (actualLevel i)).dyn

abbrev sampleWord (r : Regulator c) (X : FiniteValues r)
    (i : Setting bg bs r.series.threshold) := X (site i) (i.degree,i.wall)

def VacuumMoments (r : Regulator c) (C : Continuum c.hbar)
    (X : FiniteValues r) (Z : Values C.H) : Prop :=
  ∀ bg bs n (w : Mixed n) K, IsCompact K →
    TendstoUniformlyOn (fun i : Setting bg bs r.series.threshold =>
      fun z => ⟪(sampleLaw r i).S.vacuum,sampleWord r X i n w z⟫_ℂ)
      (fun z => ⟪C.D.S.vacuum,Z n w z⟫_ℂ) (Setting.removal bg bs r.series.threshold) K

def CompatibleGrounds (r : Regulator c) : Prop :=
  ∀ bg bs, Tendsto (fun i : Setting bg bs r.series.threshold =>
    dist (sampleLaw r i).S.vacuum (sampleLaw r (atReference i)).S.vacuum)
    (Setting.removal bg bs r.series.threshold) (𝓝 0)

/-- Both normalized vacua live on the one site Hilbert space. A single
real cross-level overlap tests the relative phase. -/
theorem overlapIff : CompatibleGrounds r ↔
    ∀ bg bs, Tendsto (fun i : Setting bg bs r.series.threshold =>
      (⟪(sampleLaw r i).S.vacuum,(sampleLaw r (atReference i)).S.vacuum⟫_ℂ).re)
      (Setting.removal bg bs r.series.threshold) (𝓝 1) := by
  refine forall_congr' fun g => forall_congr' fun s => ?_
  let d (i : Setting g s r.series.threshold) :=
    dist (sampleLaw r i).S.vacuum (sampleLaw r (atReference i)).S.vacuum
  let a (i : Setting g s r.series.threshold) :=
    (⟪(sampleLaw r i).S.vacuum,(sampleLaw r (atReference i)).S.vacuum⟫_ℂ).re
  have he (i) : d i ^ 2 = 2 - 2 * a i := by
    unfold d
    erw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),vacuumNorm,vacuumNorm,RCLike.re_to_complex]
    unfold a
    ring
  change Tendsto d _ (𝓝 0) ↔ Tendsto a _ (𝓝 1)
  constructor
  · intro h
    have ht := (h.pow 2).const_sub 2
    have hh := ht.div_const 2
    norm_num at hh
    exact hh.congr fun i => by linarith [he i]
  intro h
  have ht := ((h.const_mul 2).const_sub 2).sqrt
  norm_num at ht
  exact ht.congr fun i => by rw [← he]; exact Real.sqrt_sq (show 0 ≤ d i from dist_nonneg)

theorem CompatibleGrounds.probes (h : CompatibleGrounds r) (hx : FiniteRuns r X)
    (bg bs : ℕ) (f : Label) :
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      dist (probe (sampleWord r X i) f) (siteProbe r X (site i) f))
      (Setting.removal bg bs r.series.threshold) (𝓝 0) := by
  apply (h bg bs).congr
  intro i
  change _ = dist (probe (sampleWord r X i) f) (probe (sampleWord r X (atReference i)) f)
  have hr (j : Setting bg bs r.series.threshold) : Runs (sampleLaw r j) (sampleWord r X j) :=
    hx (site j) j.degree j.even j.later j.wall
  erw [probe_eq (hr i),probe_eq (hr (atReference i)),Dynamics.displaced,Dynamics.displaced,
    sampleLaw,sampleLaw,sameDisplacement r (site i) (actualLevel i),
    sameDisplacement r (site (atReference i)) (actualLevel (atReference i))]
  exact ((r.law (site i) none).dyn.S.act (.disp f)).isometry.dist_eq _ _ |>.symm

variable (hx : FiniteRuns r X) (hz : Runs C.D Z)
include hx hz

theorem placedLimit.moments (h : placedLimit r C U X Z) :
    VacuumMoments r C X Z ∧ CompatibleGrounds r := by
  have runs {g s : ℕ} (i : Setting g s r.series.threshold) :
      Runs (sampleLaw r i) (sampleWord r X i) :=
    hx (site i) i.degree i.even i.later i.wall
  constructor
  · exact fun g s => amplitudesOfRaw runs hz (h g s)
  intro g s
  have he := vacuumOfRaw runs hz (h g s)
  have ht := he.dist (he.comp referenceLimit)
  rw [dist_self] at ht
  exact ht.congr fun i => (U (site i)).isometry.dist_eq _ _

namespace VacuumMoments
variable (h : VacuumMoments r C X Z)
include h

omit hx hz in
theorem amplitudes (bg bs : ℕ) :
    Amplitudes (F := fun i => r.H (site i)) (Setting.removal bg bs r.series.threshold)
      (sampleLaw r) C.D (sampleWord r X) Z :=
  h bg bs

theorem pairing {n m k : ℕ} (bg bs : ℕ) (u : Mixed n) (v : Mixed m)
    (p : Sample k → Sample n) (q : Sample k → Sample m) (hp : Continuous p) (hq : Continuous q)
    {K : Set (Sample k)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i : Setting bg bs r.series.threshold => fun z =>
      ⟪sampleWord r X i n u (p z),sampleWord r X i m v (q z)⟫_ℂ)
      (fun z => ⟪Z n u (p z), Z m v (q z)⟫_ℂ) (Setting.removal bg bs r.series.threshold) K :=
  (h.amplitudes bg bs).pairing (fun i => hx (site i) i.degree i.even i.later i.wall)
    hz u v p q hp hq hK

theorem norms (bg bs n : ℕ) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i : Setting bg bs r.series.threshold =>
      fun z => ‖sampleWord r X i n w z‖) (fun z => ‖Z n w z‖)
      (Setting.removal bg bs r.series.threshold) K :=
  (h.amplitudes bg bs).norms (fun i => hx (site i) i.degree i.even i.later i.wall) hz n w K hK

theorem scalar (hg : CompatibleGrounds r) : ScalarTests r C X Z := by
  refine ⟨h.norms hx hz,?_⟩
  intro g s f n w K hK
  have hc := hz.regular n w K hK
  have hu := h.pairing hx hz g s [.disp 0] w (fun _ => waitSample f 0) id
    continuous_const continuous_id hK
  have he : C.D.displaced f = Z 1 [.disp 0] (waitSample f 0) := (probe_eq hz f).symm
  rw [he]
  apply compactUniform hK (continuousOn_const.inner hc)
  intro z hm
  refine (moving hu (continuousOn_const.inner hc) hm).congr_dist ?_
  have ht := ((hg.probes hx g s f).comp tendsto_fst).mul
    (moving (h.norms hx hz g s n w K hK) hc.norm hm)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) ht
  simp only [Function.comp_apply,id_eq,dist_eq_norm,← inner_sub_left]
  exact norm_inner_le_norm _ _

end VacuumMoments

end QG.Witness
