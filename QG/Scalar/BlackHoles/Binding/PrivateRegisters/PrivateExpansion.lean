import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Closedness of expansions in a fixed finite family with coefficients
depending on one observation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.PrivateExpansion

/-- The coefficients are shared by all points with the same observation,
up to one exceptional null set. -/
def Expands {A B ι : Type*} [MeasurableSpace A] [Fintype ι]
    (μ : Measure A) (W : A → ι → ℂ) (obs : A → B) (g : A → ℂ) : Prop :=
  ∃ f : B → ι → ℂ, g =ᵐ[μ] fun x => ∑ i, f (obs x) i * W x i

variable {A B ι : Type*} [MeasurableSpace A] [Fintype ι]
  (μ : Measure A) (W : A → ι → ℂ) (obs : A → B)

theorem expands_congr {g h : A → ℂ} (hgh : g =ᵐ[μ] h) (hh : Expands μ W obs h) :
    Expands μ W obs g := by
  obtain ⟨f, hf⟩ := hh
  exact ⟨f, hgh.trans hf⟩

/-- Almost-everywhere pointwise limits retain the expansion. On each
observation fibre, restrict to the common set of equality and convergence. -/
theorem expands_of_ae_tendsto {g : ℕ → A → ℂ} {v : A → ℂ}
    (hg : ∀ j, Expands μ W obs (g j))
    (hv : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (v x))) :
    Expands μ W obs v := by
  choose f hf using hg
  let Fibre (b : B) := {x : A // obs x = b ∧
    (∀ j, g j x = ∑ i, f j (obs x) i * W x i) ∧
    Tendsto (fun j => g j x) atTop (𝓝 (v x))}
  let T (b : B) : (ι → ℂ) →ₗ[ℂ] (Fibre b → ℂ) :=
    { toFun := fun a x => ∑ i, a i * W x.val i
      map_add' := by
        intro a a'
        funext x
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro z a
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hcoeff (b : B) : ∃ a : ι → ℂ, ∀ x : Fibre b, v x.val = ∑ i, a i * W x.val i := by
    have hclosed : IsClosed ((T b).range : Set (Fibre b → ℂ)) :=
      (T b).range.closed_of_finiteDimensional
    have hlim : Tendsto (fun j (x : Fibre b) => g j x.val) atTop (𝓝 (fun x => v x.val)) :=
      tendsto_pi_nhds.mpr fun x => x.property.2.2
    have hmem (j : ℕ) : (fun x : Fibre b => g j x.val) ∈ (T b).range := by
      refine ⟨f j b, ?_⟩
      funext x
      change (∑ i, f j b i * W x.val i) = g j x.val
      simpa only [x.property.1] using (x.property.2.1 j).symm
    have hV : (fun x : Fibre b => v x.val) ∈ (T b).range :=
      hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
    obtain ⟨a, ha⟩ := hV
    exact ⟨a, fun x => (congrFun ha x).symm⟩
  choose F hF using hcoeff
  refine ⟨F, ?_⟩
  filter_upwards [ae_all_iff.mpr hf, hv] with x hx ht
  exact hF (obs x) ⟨x, rfl, hx, ht⟩

/-- The submodule of L² classes admitting the prescribed expansion. -/
def expansionSubmodule : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | Expands μ W obs g}
  zero_mem' :=
    ⟨fun _ _ => 0, (Lp.coeFn_zero ℂ 2 μ).trans (ae_of_all _ fun x => by simp)⟩
  add_mem' := by
    rintro g h ⟨f, hf⟩ ⟨p, hp⟩
    refine ⟨fun b => f b + p b, ?_⟩
    filter_upwards [Lp.coeFn_add g h, hf, hp] with x hgh hfx hpx
    change (g + h : Lp ℂ 2 μ) x = ∑ i, (f (obs x) + p (obs x)) i * W x i
    rw [hgh, Pi.add_apply, hfx, hpx]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a g ⟨f, hf⟩
    refine ⟨fun b => a • f b, ?_⟩
    filter_upwards [Lp.coeFn_smul a g, hf] with x hag hfx
    change (a • g : Lp ℂ 2 μ) x = ∑ i, (a • f (obs x)) i * W x i
    rw [hag, Pi.smul_apply, hfx]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem mem_expansionSubmodule {g : Lp ℂ 2 μ} :
    g ∈ expansionSubmodule μ W obs ↔ Expands μ W obs g := Iff.rfl

/-- An L²-norm limit of expansions still admits the same expansion family. -/
theorem expands_of_tendsto {g : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hg : ∀ j, Expands μ W obs (g j)) (hv : Tendsto g atTop (𝓝 v)) :
    Expands μ W obs v := by
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  exact expands_of_ae_tendsto μ W obs (fun j => hg (φ j)) hφ

theorem isClosed_expansionSubmodule : IsClosed (expansionSubmodule μ W obs : Set (Lp ℂ 2 μ)) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  exact expands_of_tendsto μ W obs hg hlim

section Indicator

open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X]
  {ν : Measure X}

/-- For a continuous linear map on Bochner L², testing the expansion on
finite-measure indicators from a dense linear span suffices. -/
theorem expands_of_indicator_generators (L : Lp E 2 ν →L[ℂ] Lp ℂ 2 μ)
    (generators : Set E) (hgen : Dense (Submodule.span ℂ generators : Set E))
    (hL : ∀ v ∈ generators, ∀ {s : Set X} (hs : MeasurableSet s) (hν : ν s ≠ ∞),
      Expands μ W obs (L (indicatorConstLp 2 hs hν v))) (u : Lp E 2 ν) :
    Expands μ W obs (L u) := by
  let G := (expansionSubmodule μ W obs).comap L.toLinearMap
  have hG : IsClosed (G : Set (Lp E 2 ν)) :=
    (isClosed_expansionSubmodule μ W obs).preimage L.continuous
  change u ∈ G
  refine Lp.induction (by simp) (fun v => v ∈ G) ?_ ?_ hG u
  · intro v s hs hν
    let T := indicatorMap (E := E) hs hν.ne
    let V := G.comap T.toLinearMap
    have hV : IsClosed (V : Set E) := hG.preimage T.continuous
    have hspan : Submodule.span ℂ generators ≤ V :=
      Submodule.span_le.mpr fun w hw => hL w hw hs hν.ne
    have hv : v ∈ V := closure_minimal hspan hV (hgen v)
    exact hv
  · intro f g _ _ _ hf hg
    exact G.add_mem hf hg

end Indicator


end QG.Scalar.Binding.PrivateExpansion
