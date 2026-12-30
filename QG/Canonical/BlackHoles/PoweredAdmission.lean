import QG.Canonical.CommonAdmission
import QG.Canonical.BlackHoles.EngineFrame
import QG.Canonical.BlackHoles.NativeEngine

/-! Store the finite public setting before testing any of the two releases' joint
conclusions. -/

noncomputable section
open scoped Classical
namespace QG.Canonical.BH.Driven
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : Barrier}
    {f : Factors x} {B : System w f J F} {b : Radius} {p : Body.Calibration b}
    {M : Body.Assignment f p} {A : Occupation B} {i : Bool} {R : ℝ}
    {d : Mesh} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}

/-- The enumeration depends only on the planned finite timing. -/
def settingNumber (z : Q.Settings) : ℕ := (Fintype.equivFin Q.Settings z).val

theorem settingUnique {z y : Q.Settings}
    (e : settingNumber (Q := Q) z = settingNumber (Q := Q) y) : z = y :=
  (Fintype.equivFin Q.Settings).injective (Fin.ext e)

variable {z : Q.Settings} (V : Run Q z)

def driveKey (z : Q.Settings) (k n : ℕ) (γ : ℝ) : Admission.Command :=
  .drive ⟨k, n, ε, γ, R⟩ i (settingNumber (Q := Q) z)

/-- The field stock already contains the pulse. The same flat end,
stored draw, autonomous hardware and full terminal operation serve
the loaded trial and its separately prepared armed blank. -/
def grantedRun (D : Admission.Rule x) (k n : ℕ) (γ : ℝ) : Prop :=
  let key := driveKey (Q := Q) z k n γ
  let history : Admission.Record := (settingNumber (Q := Q) z, 0)
  EngineTransport V ∧
    NativePowered V history (D.operate key)

end QG.Canonical.BH.Driven
