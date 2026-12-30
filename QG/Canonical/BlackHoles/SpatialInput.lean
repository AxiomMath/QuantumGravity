import QG.ScalarModel.BlackHoles.ScalarSample

/-! The residual position coordinate and the converted incident carrier
are common to the releases and the frozen opening. -/

noncomputable section
open scoped InnerProductSpace Classical
open MeasureTheory
namespace QG.Canonical.SpatialInput
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {e : ℝ}

def translate (x : Realized c) (Y : Space3) : Op x.H :=
  x.F.charge.bounded (character c.hbar (0,c.length • Y))

/-- The label used by the frozen operator retains both partition labels,
both occupancy flags and the signed prompt record. -/
abbrev OldLabel := ℕ × ℝ × ℝ × Bool × Bool × Bool × Front.Readout

def oldLabel (q : Front.Fine) : OldLabel :=
  (q.1.1,total q.1,q.1.2.2.1,q.1.2.2.2.2.2.1,q.1.2.2.2.2.2.2,q.2.1,q.2.2)

structure Residual (x : Realized c) where
  split : Split x.H x.H x.H
  read : ℕ → ℝ → ℝ → x.H.E →ₗ[ℂ] (Front.Fine × Space3 → x.H.E)
  full : ℕ → ℝ → ℝ → x.H.E →ₗ[ℂ] (Front.Fine × Space3 → x.H.E)

/-- The number projection counts the modes in the indicated band.
Particles in the other modes do not affect this projection. -/
structure BandNumber (x : Realized c) (band : Set Space3) where
  number : Spectrum x.H
  coordinates : ∀ S, MeasurableSet S → ∀ v n, ∀ᵐ k ∂(volume : Measure (Shell n)),
    x.F.wave n (number.P S v) k =
      if ((Finset.univ.filter (fun a => k a ∈ band)).card : ℝ) ∈ S then x.F.wave n v k else 0

/-- Identify the carriers after the prescribed incident conversion. The
vacuum vector fixes the phase of the identification, while the same
four converted currents and unused modes act on every fibre. -/
structure Incident (input : ∀ X, FourCurrents x e X) where
  H : Hilbert
  port : Fin 4 → Channel H x.H
  unused : Channel H x.H
  identify : ∀ X, Unitary (input X).ports H
  onPort : ∀ X j U v, identify X (((input X).output j).pull U v) =
    (port j).pull U (identify X v)
  onUnused : ∀ X U v, identify X ((input X).unused.pull U v) = unused.pull U (identify X v)
  vacuum : H.E
  keepsVacuum : ∀ X, identify X ((input X).analyse x.o) = vacuum
  field : Unitary H x.H
  fieldVacuum : field vacuum = x.o

/-- Express the four converted currents on the fixed incident factor in
the spatial tensor coordinates. -/
def Incident.toPorts {input : ∀ X, FourCurrents x e X} (I : Incident input) (X : Space3) :
    Unitary x.H (input X).ports := I.field.symm.trans (I.identify X).symm

/-- The spatial chart has already analysed the incident field. Undo that
identification before applying a row whose domain is the raw field. -/
def Incident.raw {input : ∀ X, FourCurrents x e X} (I : Incident input) (X : Space3) : Op x.H :=
  (input X).analyse.toContinuousLinearMap.adjoint.comp (I.toPorts X).toLinearIsometry.toContinuousLinearMap

theorem Incident.raw_identified {input : ∀ X, FourCurrents x e X} (I : Incident input)
    (X : Space3) (v : x.H.E) :
    I.raw X (I.field (I.identify X ((input X).analyse v))) = v := by
  simp only [Incident.raw, Incident.toPorts, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
  exact DFunLike.congr_fun (input X).analyse.adjoint_comp_self v

theorem Incident.raw_vacuum {input : ∀ X, FourCurrents x e X} (I : Incident input)
    (X : Space3) : I.raw X x.o = x.o := by
  simpa only [I.keepsVacuum, I.fieldVacuum] using I.raw_identified X x.o

def Incident.weyl {input : ∀ X, FourCurrents x e X} (I : Incident input) (X : Space3) (g : Amp) : Op x.H :=
  let T := I.toPorts X
  let U := input X
  let other := fun k => if frequency c k ∈ Set.Ioo e (2*e) then 0 else g k
  T.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((List.ofFn fun j : Fin 4 => (U.output j).pull (unitaryOp (x.F.D (convert c e X j g)))).prod *
      U.unused.pull (unitaryOp (x.F.D other))).comp T.toLinearIsometry.toContinuousLinearMap)

end QG.Canonical.SpatialInput
