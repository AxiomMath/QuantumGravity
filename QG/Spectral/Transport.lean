import QG.ScalarModel.Fock
import QG.Recognition.JointDomains

/-! Spectral transport on the original carrier. Intertwining is required only
on measurable sets. The domain statements include vectors outside the graph. -/

noncomputable section
open MeasureTheory
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {A B : Spectral H X} {U : Unitary H H} {f : X → ℂ}

theorem transportRefl (A : Spectral H X) :
    Transported A A (LinearIsometryEquiv.refl ℂ H.E) :=
  fun _ _ _ => rfl

theorem transportSymm (h : Transported A B U) : Transported B A U.symm := by
  intro s hs v
  apply U.injective
  rw [h _ hs, U.apply_symm_apply, U.apply_symm_apply]

theorem transportLaw (h : Transported A B U) (v : H.E) :
    B.law (U v) = A.law v := by
  let := B.finite (U v)
  let := A.finite v
  refine finiteMeasureExt fun s hs => ?_
  rw [B.mass _ _ hs, A.mass _ _ hs, ← h _ hs, U.norm_map]

theorem transportBounded (h : Transported A B U) (hf : IsBoundedBorel f) (v : H.E) :
    U (A.bounded f v) = B.bounded f (U v) :=
  (transferBounded (transportLaw h) hf v).symm

theorem transportGraph (h : Transported A B U) (hf : Measurable f) (v w : H.E) :
    Graph (A.mult f) v w ↔ Graph (B.mult f) (U v) (U w) :=
  transferGraph (transportLaw h) hf v w

theorem transportMem (h : Transported A B U) (hf : Measurable f) (v : H.E) :
    v ∈ (A.mult f).domain ↔ U v ∈ (B.mult f).domain := by
  rw [A.domain _ hf, B.domain _ hf, transportLaw h]

/-- A prescribed target resolution may already be present (e.g. Fock.energy).
Only its measurable projections need agree with those of the marginal. -/
theorem transportMarginal {D : Spectral H Y} {q : X → Y} (hq : Measurable q)
    (h : ∀ s, MeasurableSet s → ∀ v, U (A.P (q ⁻¹' s) v) = D.P s (U v)) :
    Transported (marginal A hq).spectral D U :=
  h

theorem energyGraph {hbar : ℝ} (F : Fock H hbar) (v w : H.E) :
    Graph F.energy.operator v w ↔ Graph (F.charge.mult fun p => (p.1 : ℂ)) v w := by
  have h := transportMarginal (A := F.charge) (D := F.energy)
    (U := LinearIsometryEquiv.refl ℂ H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op H => T u) (F.totalEnergy s hs).symm)
  exact (transportGraph h freqMeas v w).symm.trans
    (marginalGraph _ measurable_fst freqMeas v w)

end QG.Spectral
