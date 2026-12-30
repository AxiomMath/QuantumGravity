import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparable
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfinityDerivative

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

namespace FlightFrameSeparable

variable {F : E → Space3 → Space3 → ℂ} {G : Space3 → ℂ}

private theorem fderiv_real_mul_sum {ι : Type*} [Fintype ι]
    {p : ι → E → ℝ} (a : ι → ℂ) {x : E}
    (hp : ∀ j, DifferentiableAt ℝ (p j) x) (v : E) :
    fderiv ℝ (fun z => ∑ j, (p j z : ℂ) * a j) x v =
      ∑ j, (fderiv ℝ (p j) x v : ℂ) * a j := by
  have hTerm (j : ι) := (Complex.ofRealCLM.hasFDerivAt.comp x (hp j).hasFDerivAt).mul_const (a j)
  have hDiff (j : ι) : DifferentiableAt ℝ (fun z => (p j z : ℂ) * a j) x :=
    (hTerm j).differentiableAt
  rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hDiff j), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (DFunLike.congr_fun (hTerm j).fderiv v).trans (mul_comm _ _)


theorem smooth (h : FlightFrameSeparable I F G) :
    ContDiffOn ℝ ∞ (fun q : E × Space3 × Space3 => F q.1 q.2.1 q.2.2)
      (I ×ˢ univ ×ˢ {0}ᶜ) ∧ ContDiffOn ℝ ∞ G {0}ᶜ := by
  obtain ⟨ι, hι, p, c, a, hp, ha, hf, hg⟩ := h
  have hTerm (j : ι) :
      ContDiffOn ℝ ∞ (fun q : E × Space3 × Space3 => (p j q.1 q.2.1 : ℂ) * a j q.2.2)
        (I ×ˢ univ ×ˢ {0}ᶜ) := by
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_).mul ?_
    · exact (hp j).smooth.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
        (fun _ hq => ⟨hq.1, hq.2.1⟩)
    · exact (ha j).comp contDiffOn_snd.snd (fun _ hq => hq.2.2)
  refine ⟨(ContDiffOn.sum (s := Finset.univ) (fun j _ => hTerm j)).congr ?_,
    (ContDiffOn.sum (s := Finset.univ)
      (fun j _ => (contDiffOn_const (c := (c j : ℂ))).mul (ha j))).congr ?_⟩
  · rintro ⟨t, x, k⟩ hq
    exact hf t hq.1 x k hq.2.2
  · exact fun k hk => hg k hk

theorem position (h : FlightFrameSeparable I F G) (hI : IsOpen I) (i : Axis) :
    FlightFrameSeparable I (fun t x k => fderiv ℝ (fun z => F t z k) x (axis i)) 0 := by
  obtain ⟨ι, hι, p, c, a, hp, ha, hf, hg⟩ := h
  refine ⟨ι, hι, fun j t => partialD (p j t) i, 0, a,
    fun j => FlightFrameAtInfinity.vanishing ((hp j).diff hI i), ha, ?_, ?_⟩
  · intro t ht x k hk
    have he : (fun z => F t z k) = (fun z => ∑ j, (p j t z : ℂ) * a j k) :=
      funext fun z => hf t ht z k hk
    have hP (j : ι) : ContDiff ℝ ∞ (p j t) :=
      contDiffOn_univ.mp ((hp j).smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => show (t, z) ∈ I ×ˢ univ from ⟨ht, hz⟩))
    change fderiv ℝ (fun z => F t z k) x (axis i) =
      ∑ j, (fderiv ℝ (p j t) x (axis i) : ℂ) * a j k
    rw [he]
    exact fderiv_real_mul_sum (fun j => a j k) (fun j => (hP j).differentiable (by simp) x) _
  · intro k hk
    simp

theorem parameter (h : FlightFrameSeparable I F G) (hI : IsOpen I) (v : E) :
    FlightFrameSeparable I (fun t x k => fderiv ℝ (fun s => F s x k) t v) 0 := by
  obtain ⟨ι, hι, p, c, a, hp, ha, hf, hg⟩ := h
  refine ⟨ι, hι, fun j t x => fderiv ℝ (fun s => p j s x) t v, 0, a,
    fun j => FlightFrameAtInfinity.vanishing ((hp j).parameter hI v), ha, ?_, ?_⟩
  · intro t ht x k hk
    have he : (fun s => F s x k) =ᶠ[𝓝 t] (fun s => ∑ j, (p j s x : ℂ) * a j k) :=
      mem_of_superset (hI.mem_nhds ht) fun s hs => hf s hs x k hk
    have hP (j : ι) : ContDiffOn ℝ ∞ (fun s => p j s x) I :=
      (hp j).smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs => ⟨hs, mem_univ x⟩)
    change fderiv ℝ (fun s => F s x k) t v =
      ∑ j, (fderiv ℝ (fun s => p j s x) t v : ℂ) * a j k
    rw [he.fderiv_eq]
    exact fderiv_real_mul_sum (fun j => a j k)
      (fun j => ((hP j).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)) v
  · intro k hk
    simp

theorem momentumDerivative (h : FlightFrameSeparable I F G) (v : Space3) :
    FlightFrameSeparable I (fun t x k => fderiv ℝ (F t x) k v)
      (fun k => fderiv ℝ G k v) := by
  obtain ⟨ι, hι, p, c, a, hp, ha, hf, hg⟩ := h
  have hOpen : IsOpen ({0}ᶜ : Set Space3) := isClosed_singleton.isOpen_compl
  have hSum {A : Space3 → ℂ} (b : ι → ℂ) (k : Space3) (hk : k ≠ 0)
      (hA : ∀ z, z ≠ 0 → A z = ∑ j, b j * a j z) :
      fderiv ℝ A k v = ∑ j, b j * fderiv ℝ (a j) k v := by
    have hMem : k ∈ ({0}ᶜ : Set Space3) := hk
    have hNear := hOpen.mem_nhds hMem
    have he : A =ᶠ[𝓝 k] (fun z => ∑ j, b j * a j z) :=
      mem_of_superset hNear fun z hz => hA z hz
    have hTerm (j : ι) :=
      (((ha j).contDiffAt hNear).differentiableAt (by simp)).hasFDerivAt.const_mul (b j)
    rw [he.fderiv_eq, fderiv_fun_sum (fun j _ => (hTerm j).differentiableAt),
      sum_apply]
    exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (hTerm j).fderiv v
  exact ⟨ι, hι, p, c, fun j k => fderiv ℝ (a j) k v, hp,
    fun j => ((ha j).fderiv_of_isOpen hOpen (m := ∞) (by simp)).clm_apply contDiffOn_const,
    fun t ht x k hk => hSum (fun j => p j t x) k hk (hf t ht x),
    fun k hk => hSum (fun j => c j) k hk hg⟩

end FlightFrameSeparable

end QG.Scalar.Fields
