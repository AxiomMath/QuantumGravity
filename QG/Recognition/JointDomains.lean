import QG.Recognition.Operators
import QG.Recognition.Energy

/-! The energy is the first joint multiplier, including its domain.
The cone gives the momentum bound and the joint ground equation. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {H : Hilbert}
    {hbar : ℝ}

theorem marginalGraph (B : Spectral H X) {q : X → Y} (hq : Measurable q)
    {f : Y → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph ((marginal B hq).spectral.mult f) v w ↔ Graph (B.mult (f ∘ q)) v w := by
  have he (n : ℕ) : cut f n ∘ q = cut (f ∘ q) n := by
    ext x
    by_cases h : ‖f (q x)‖ ≤ n <;> simp [cut, band, h]
  rw [graphCuts _ hf, graphCuts B (hf.comp hq)]
  simp only [marginalBounded B hq (cutBB hf _), he]

theorem projectionsCommute (B : Spectral H X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) : Commute (B.P s) (B.P t) := by
  show B.P s * B.P t = B.P t * B.P s
  rw [← B.inter _ _ hs ht, Set.inter_comm, B.inter _ _ ht hs]

variable (C : Continuum hbar)

theorem jointEnergy : C.D.energy.operator = C.charge.mult (fun p => (p.1 : ℂ)) := by
  let B := (marginal C.charge measurable_fst).spectral
  have hl (v : C.H.E) : B.law v = C.D.energy.law v := by
    let := B.finite v
    let := C.D.energy.finite v
    refine finiteMeasureExt fun s hs => ?_
    rw [B.mass _ _ hs, C.D.energy.mass _ _ hs, C.energy s hs]
    rfl
  apply graphExt
  intro v w
  exact (transferGraph (B := C.D.energy) (L := B) (U := LinearIsometryEquiv.refl ℂ C.H.E)
    hl freqMeas v w).trans (marginalGraph C.charge measurable_fst freqMeas v w)

theorem coneAE (v : C.H.E) : ∀ᵐ p ∂C.charge.law v, p ∈ cone := by
  rw [ae_iff]
  exact (lawZero _ measurableCone.compl v).mpr (by rw [C.future, zero_apply])

theorem momentumControl (i : Axis) {v w : C.H.E} (h : Graph C.D.energy.operator v w) :
    ∃ u, Graph (C.momentum i) v u ∧ ‖u‖ ≤ ‖w‖ := by
  let e := fun p : Four => (p.1 : ℂ)
  let f := fun p : Four => (p.2 i : ℂ)
  have he : Measurable e := by unfold e; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  rw [jointEnergy] at h
  have hb : ∀ᵐ p ∂C.charge.law v, ‖f p‖ ^ 2 ≤ ‖e p‖ ^ 2 := by
    filter_upwards [coneAE C v] with p hp
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show ‖f p‖ = ‖p.2 i‖ from Complex.norm_real _, show ‖e p‖ = ‖p.1‖ from Complex.norm_real _]
    exact (PiLp.norm_apply_le p.2 i).trans ((show ‖p.2‖ ≤ p.1 from hp).trans (le_abs_self p.1))
  have hi := (C.charge.domain e he v).mp h.choose
  have hf' : Integrable (fun p => ‖f p‖ ^ 2) (C.charge.law v) := by
    apply hi.mono' (hf.norm.pow_const 2).aestronglyMeasurable
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
  have hv := (C.charge.domain f hf v).mpr hf'
  let u := C.charge.mult f ⟨v, hv⟩
  have hu : Graph (C.charge.mult f) v u := ⟨hv, rfl⟩
  refine ⟨u, hu, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [graphNorm _ hf hu, graphNorm _ he h]
  exact integral_mono_ae hf' hi hb

theorem momentumVacuum (i : Axis) : Graph (C.momentum i) C.D.S.vacuum 0 := by
  obtain ⟨u, hu, he⟩ := momentumControl C i C.D.zero
  rwa [norm_le_zero_iff.mp (he.trans_eq norm_zero)] at hu

end QG.Recognition
