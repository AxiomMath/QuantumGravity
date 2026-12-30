import QG.Canonical.BlackHoles.RegularEnergy
import QG.Spectral.Forms

/-! Operator graph readback from a polarized action on the installed compression's form core. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

/-- A represented polarized action on the original free spectral form core
determines the operator graph of the installed corrected compression. -/
theorem corrected_compression_graph_of_form_core
    (d : Canonical.BH.Compression x J s) {v w : x.H.E} (hv : v ∈ d.C.root.domain)
    (hAction : ∀ u : d.C.root.domain, core x (u : x.H.E) →
      ⟪w, (u : x.H.E)⟫_ℂ = ⟪d.C.root ⟨v, hv⟩, d.C.root u⟫_ℂ) :
    Graph d.C.operator v w := by
  let hC := d.form.1
  let q := d.C.root ⟨v, hv⟩
  have hr : IsSelfAdjoint d.C.root := d.C.real Real.sqrt (by fun_prop)
  apply (rootSquare hC v w).mpr
  refine ⟨q, ⟨hv, rfl⟩, (selfAdjointGraph hr q w).mpr ?_⟩
  intro u y hu
  have he : d.C.root ⟨u, hu.choose⟩ = y := hu.choose_spec
  obtain ⟨u', hCore, hIn, hOut⟩ := d.form.2.2.2.2 ⟨u, hu.choose⟩
  rw [he] at hOut
  exact tendsto_nhds_unique
    (((tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) hIn).congr
      fun j => hAction (u' j) (hCore j))
    ((tendsto_const_nhds (x := q)).inner (𝕜 := ℂ) hOut)

end QG.Scalar.Geometry
