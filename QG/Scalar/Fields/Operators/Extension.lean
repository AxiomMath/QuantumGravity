import QG.Scalar.Fields.Operators.Lines
import QG.Boson.Boundary
import QG.Witness.Continuum

/-! The physical and ordinary fields at a prescribed identification. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Witness

variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

/-- Transport of the entire maximal Stone graph by a change of coordinates. -/
theorem carried_stone {A : Spectrum H} {U : ℝ → Unitary H H} (J : Unitary H H)
    (h : Stone A U) : Stone (carriedPVM J A).spectral (fun t => conjugate J (U t)) := by
  apply stoneOfGroup
  intro t v
  obtain ⟨v, rfl⟩ := J.surjective v
  exact (conjugate_apply J _ v).trans ((congrArg J (h.1 t v)).trans
    (Spectral.transportBounded (carried J A) (waveBB t) v))

/-- Outside the amplitude space use the zero line to totalize the two maps. -/
private theorem exists_generators (f : Amp) :
    ∃ p : Spectrum H × Spectrum H, Amplitude f →
      Stone p.1 (fun t => a.W S b (t • f)) ∧
      Stone p.2 (fun t => S.displacement (t • f)) := by
  by_cases hf : Amplitude f
  · obtain ⟨P, Q, h⟩ := lines a S b hf
    exact ⟨(P, Q), fun _ => h⟩
  · obtain ⟨P, Q, _⟩ := lines a S b zero_amplitude
    exact ⟨(P, Q), fun h => (hf h).elim⟩

def generators (f : Amp) : Spectrum H × Spectrum H :=
  (exists_generators a S b f).choose

theorem generators_spec {f : Amp} (hf : Amplitude f) :
    Stone (generators a S b f).1 (fun t => a.W S b (t • f)) ∧
    Stone (generators a S b f).2 (fun t => S.displacement (t • f)) :=
  (exists_generators a S b f).choose_spec hf

variable (x : Realized c) (A : Shear c) (T : Sectors x.H) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary T B)

/-- No conditions on the spectral identification or fit are needed for this extension. -/
def fieldAt (hx : x.θ.boundary = A.boundary T B) : Field x where
  W f := conjugate x.J (A.W T B f)
  Φ f := (carriedPVM x.J (generators A T B f).1).spectral
  freeΦ f := (generators A T B f).2
  extend z := by
    ext v
    have h : x.θ.boundary.cut.W z = A.W T B (amplitude c.hbar z) := by rw [hx]; rfl
    refine Eq.trans ?_ (x.Q.fields z v).symm
    rw [h]
    rfl
  dense _ hf := label_limit c.quantum hf
  strong _ _ h v := (x.J.continuous.tendsto _).comp (cut_strong A T B h (x.J.symm v))
  physical _ hf := carried_stone x.J (generators_spec A T B hf).1
  ordinary _ hf := by
    have hd : x.F.D = T.displacement := by unfold Realized.F; rw [hx]; rfl
    rw [hd]
    exact (generators_spec A T B hf).2

/-- Every extension determined by the same physical kicks agrees on all amplitudes. -/
theorem extension_unique (w w' : Field x) {f : Amp} (hf : Amplitude f) : w.W f = w'.W f := by
  obtain ⟨z, h⟩ := w.dense f hf
  ext v
  apply tendsto_nhds_unique _ (w'.strong _ _ h v)
  refine (w.strong _ _ h v).congr fun n => ?_
  rw [Function.comp_apply, w.extend, w'.extend]

include hx in
theorem field_action (w : Field x) {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    w.W f (x.J v) = x.J (A.W T B f v) := by
  rw [extension_unique x w (fieldAt x A T B hx) hf]
  exact conjugate_apply x.J _ v

include hx in
theorem field_ordinary (w : Field x) {f : Amp} (hf : Amplitude f) :
    Stone (w.freeΦ f) (fun t => T.displacement (t • f)) := by
  have hd : x.F.D = T.displacement := by unfold Realized.F; rw [hx]; rfl
  simpa only [hd] using w.ordinary f hf

/-- Equality of scalar spectral laws implies equality of every measurable graph,
including the unbounded generators. -/
theorem stone_law {P Q : Spectrum H} {U V : ℝ → Unitary H H}
    (hP : Stone P U) (hQ : Stone Q V) (J : Unitary H H)
    (h : ∀ t v, V t (J v) = J (U t v)) (v : H.E) : Q.law (J v) = P.law v := by
  let := P.finite v
  let := Q.finite (J v)
  apply Measure.ext_of_charFun
  funext t
  rw [← waveChar, ← waveChar, ← boundedDiag _ (waveBB _), ← boundedDiag _ (waveBB _)]
  unfold wave
  rw [← hP.1, ← hQ.1, h, J.inner_map_map]

include hx in
theorem field_law (w : Field x) {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    (w.Φ f).law (x.J v) = (generators A T B f).1.law v :=
  stone_law (generators_spec A T B hf).1 (w.physical f hf) x.J
    (fun t => field_action x A T B hx w (line_valid hf t)) v

include hx in
theorem field_graph (w : Field x) {f : Amp} (hf : Amplitude f) {p : ℝ → ℂ}
    (hp : Measurable p) (v y : x.H.E) :
    Graph ((generators A T B f).1.mult p) v y ↔ Graph ((w.Φ f).mult p) (x.J v) (x.J y) :=
  transferGraph (field_law x A T B hx w hf) hp v y

end QG.Scalar.Fields
