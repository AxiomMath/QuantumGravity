import QG.Recognition.RootLimits
import QG.Recognition.Smoothing
import QG.Recognition.Vacuum
import QG.Recognition.Charges

/-! Polarized form convergence and necessity on the supplied, possibly
non-surjectively embedded arrays. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : Identifications A C}

theorem formReal {B : Spectrum H} (hp : B.nonnegative) {x : H.E} {z : ℂ}
    (h : B.form x x z) : z.re = ∫ e, e ∂B.law x := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  have he : v = u := hv.choose_spec.symm.trans (graphValue hu hv.choose)
  rw [he, ← rootMoment hp hu]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) u

theorem tailsOfForms (hp : Products A C J) (hg : GroundLimits A C J) (hf : FormLimits A C) :
    CoherentTails A := by
  intro z
  let x := C.D.displaced z
  let u := fun i => (A.osc i).dyn.displaced z
  have hμ (i : A.grid.Index) : IsFiniteMeasure ((A.osc i).dyn.energy.law (u i)) :=
    (A.osc i).dyn.energy.finite _
  apply tailsOfMean (fun i => positiveAE (A.osc i).dyn.positive (u i)) (positiveAE C.D.positive x)
    (fun i => (rootDom (A.osc i).dyn.positive _).mp ((A.osc i).formVectors z))
    (weakCoherent hp hg z) ((rootDom C.D.positive _).mp (C.core.1 z))
  obtain ⟨f, b, hi, he, hl⟩ := hf z z
  rw [← formReal C.D.positive he]
  exact ((Complex.continuous_re.tendsto _).comp hl).congr fun i =>
    formReal (A.osc i).dyn.positive (hi i)

theorem formsOfTails (hp : Products A C J) (hg : GroundLimits A C J) (ht : CoherentTails A) :
    FormLimits A C := by
  let y := fun (z : Label) i => (A.osc i).dyn.energy.root ⟨_, (A.osc i).formVectors z⟩
  let v := fun z => C.D.energy.root ⟨_, C.core.1 z⟩
  have hy (z : Label) (i : A.grid.Index) :
      Graph (A.osc i).dyn.energy.root ((A.osc i).dyn.displaced z) (y z i) :=
    ⟨(A.osc i).formVectors z, rfl⟩
  have hv (z : Label) : Graph C.D.energy.root (C.D.displaced z) (v z) := ⟨C.core.1 z, rfl⟩
  have hl (z : Label) := rootTransfer hp (u := fun i => (A.osc i).dyn.displaced z)
    (includedColumn hp hg [.disp z]) (hy z) (hv z) (ht z)
  intro z w
  refine ⟨fun i => ⟪y z i, y w i⟫_ℂ, ⟪v z, v w⟫_ℂ,
    fun i => ⟨_, _, hy z i, hy w i, rfl⟩, ⟨_, _, hv z, hv w, rfl⟩, ?_⟩
  simpa only [LinearIsometry.inner_map_map] using (hl z).inner (𝕜 := ℂ) (hl w)

theorem necessaryK3 (h : IsLimit A C J) : K3 A C.kernel :=
  ⟨tailsOfForms h.products h.grounds h.forms, (coreIffLaws C.D (continuumTotal C)).mp C.core⟩

theorem necessity (A : Arrays hbar) : Necessity A :=
  fun C _ h => ⟨necessaryK1 h, necessaryK2 C, necessaryK3 h, necessaryK4 C⟩

end QG.Recognition
