import QG.Approximation.Regulators.SectionPolynomials
import QG.Approximation.Regulators.Observed

/-! Pass from a core trial to an observation of any realization with that graph, including every selected oscillator behind a final wall. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Geometry

variable {H : Hilbert} {n g s : ℕ} {hbar : ℝ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {r : Reference hh U} {T : CoreOp n} {O : ScalarModel.Oscillator H hbar g s}

abbrev Reference.Sees (r : Reference hh U) (T : CoreOp n)
    (O : ScalarModel.Oscillator H hbar g s) :=
  Observed (occupationBasis hh U) (core hh U r.r) r.κ r.Δ (coreEntry hh U T) O

theorem Reference.Trial.sees (h : r.Trial T)
    (hc : MatrixColumns O.raw (occupationBasis hh U) (coreEntry hh U T))
    (hk : IsGraphCore O.raw (Submodule.span ℂ (Set.range (occupationBasis hh U)) : Set H.E))
    (hp : Cutoffs.Oriented O.dyn (core hh U r.r)) : r.Sees T O := by
  have hg := columns_coreEntry hh U hc
  refine ⟨hc,hk,⟨r.gap,r.unit,⟨_,hg _,h.cap.le⟩,?_⟩,hp⟩
  let S : Set (H.E × H.E) := {p | r.κ * ‖p.1‖^2 +
    r.Δ * (‖p.1‖^2 - ‖⟪core hh U r.r,p.1⟫_ℂ‖^2) ≤ (⟪p.1,p.2⟫_ℂ).re}
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  intro x y hy
  refine closure_minimal (t := S) ?_ hs ((hk _ _).mp hy)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ Submodule.span ℂ (Set.range (occupationBasis hh U)) at hx
  rw [span_occupationBasis] at hx
  obtain ⟨p,rfl⟩ := hx
  change Graph O.raw _ y at hy
  rw [graphUnique hy (hg p)]
  exact (le_max_right _ _).trans (h.lower p)

theorem graph_core_of_quant {q : SymbolPoly n} {A : PartialOp H}
    (h : OnCore A U hbar (fun f y => Represents U y (quantize hbar q f))) :
    IsGraphCore A (Submodule.span ℂ (Set.range (occupationBasis hh U)) : Set H.E) := by
  intro x y
  have hk := (onCore_iff hh U A q).mp h
  refine ⟨fun hg => closure_mono ?_ ((hk x y).mp hg),
    fun hg => (hk x y).mpr (closure_mono ?_ hg)⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨by rw [span_occupationBasis]; exact ⟨p,rfl⟩,core_graph hh U h p⟩
  rintro ⟨z,v⟩ ⟨hz,hv⟩
  rw [span_occupationBasis] at hz
  obtain ⟨p,rfl⟩ := hz
  exact ⟨p,Prod.ext rfl (graphUnique (core_graph hh U h p) hv)⟩

theorem sees_wall {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {r : Reference hh U}
    {B : Resolution g s} {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly (g+s)}
    (hm : FiniteModel hh B U b d w q (core hh U r.r) O)
    (ht : CoreTrial hh U (addWall b d w q) r.r r.κ r.Δ) :
    r.Sees (polyQuant hbar q + (w.val * b.wall d) • radialOp hbar (d/2+1)) O := by
  have he : polyQuant hbar (addWall b d w q) = polyQuant hbar q +
      (w.val * b.wall d) • radialOp hbar (d/2+1) := by
    rw [addWall_quant]
    apply LinearMap.ext
    intro p
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Complex.coe_smul]
    rfl
  rw [← he]
  exact ⟨coreEntry_columns hh U hm.wall.graph,graph_core_of_quant hm.wall.onCore,
    ht.trial hm.wall,hm.phase⟩

end QG.Approximation
