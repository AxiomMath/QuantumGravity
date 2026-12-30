import QG.Approximation.GramKernels.PairingForms

/-! Apply the same scalar formula to the actual maximal Stone fields and to the continuum after compression of the labels. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

open QG.Oscillator

variable {ι : Type} {H : Hilbert} {A : Snapshot H} {G : FormPair}
    {x y : H.E} {z : ι → Label} {a b : Label}

variable {h : ℝ} {c : Constants} {D : Dynamics H h} {n m : ℕ} {V : ActivePlane}

theorem field_symm (E : Spectrum H) : E.operator.IsFormalAdjoint E.operator :=
  symmetricOfSelfAdjoint (E.real (fun x => x) measurable_id)

theorem full_law (hs : D.S.sigma = sigma) : WeylLaw (current D) (fullForm h) where
  inverse z x := D.S.cancel (.disp z) x
  product z w x := by
    rw [fullForm,qForm_twist]
    have he := D.S.weyl z w x
    rw [hs] at he
    unfold sigma at he
    rw [flat_eq_inner,flat_eq_inner] at he
    exact he
  field z x y hg := ((D.stone z).2 x y).mpr hg
  symm z := field_symm (D.field z)

theorem site_law (hh : 0 < h) (B : Resolution n m) (U : H.E ≃ₗᵢ[ℂ] Osc (n+m)) :
    WeylLaw (finiteCut hh B U) (siteForm h B) where
  inverse := disp_cancel hh B U
  product z w x := by
    rw [siteForm,qForm_twist]
    exact disp_weyl hh B U z w x
  field z x y hg := ((fields_stone hh B U z).2 x y).mpr hg
  symm z := field_symm (fields hh B U z)

def ActivePlane.restrict (V : ActivePlane) (A : Snapshot H) : Snapshot H :=
  ⟨fun z => A.W (V.pr z),fun z => A.X (V.pr z)⟩

theorem ActivePlane.law (V : ActivePlane) (hs : D.S.sigma = sigma) :
    WeylLaw (V.restrict (current D)) (activeForm h V) := by
  have ha := full_law hs
  refine ⟨fun z x => ?_,fun z w x => ?_,fun z x y hg => ?_,fun z => ha.symm _⟩
  · simp only [restrict,map_neg]
    exact ha.inverse _ _
  · simp only [restrict,map_add]
    exact ha.product _ _ _
  simp only [restrict,map_smul]
  exact ha.field (V.pr z) x y hg

theorem ActivePlane.rule (V : ActivePlane) (A : Snapshot H) (e : Pulse) :
    (V.restrict A).rule e = A.rule (e.relabel V.pr) := by cases e <;> rfl

theorem ActivePlane.act (V : ActivePlane) (A : Snapshot H) (w : List Pulse) (x : H.E) :
    (V.restrict A).act w x = A.act (w.map (Pulse.relabel V.pr)) x := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Snapshot.act,List.map_cons,Snapshot.act,ih,V.rule]

theorem ActivePlane.ready (V : ActivePlane) (hx : A.ReadyAt x) :
    (V.restrict A).ReadyAt x := by
  intro a w
  rw [V.rule,V.act,V.act,List.map_cons]
  exact hx _ _

theorem ActivePlane.fix (V : ActivePlane) (a : PhaseSpace V.dim) :
    V.pr (V.label a) = V.label a := by
  change (V.write (V.read (V.write a.fst)),V.write (V.read (V.write a.snd))) = _
  rw [V.read_write,V.read_write]
  rfl

theorem ActivePlane.vacua (V : ActivePlane) {C : Continuum h} (x y : C.H.E) :
    vacuumPair (V.restrict (current C.D)) (activeForm h V) (V.average C.D x) (V.average C.D y) := by
  intro z
  rw [activeForm_eq,fullForm_eq,← V.label_point,V.label_norm,V.label_skew,quarter_diag,
    Complex.ofReal_zero,mul_zero,add_zero,Complex.ofReal_pow,← weightG_cast]
  exact V.vacuum C.D C.skew C.strong C.zeroLabel x y (V.point z)

end QG.Approximation
