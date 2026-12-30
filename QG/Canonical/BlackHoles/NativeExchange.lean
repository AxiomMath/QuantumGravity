import QG.Canonical.CommonAdmission
import QG.Canonical.BlackHoles.NativeBare
import QG.Canonical.BlackHoles.ExchangeAdmission
import QG.Canonical.ChargeCeilings

/-! The exchange is an instantaneous bounded operation on the registered field and the
memory. Read both arms on the reached joint output before any further operation. -/

noncomputable section
namespace QG.Canonical.NativeExchange
open ScalarModel ScalarModel.BH.Body ScalarModel.Null ExchangeAdmission Recognition Witness

variable {c : Constants} {x : Realized c} {F : ScalarModel.BH.Barrier} {R T a₁ a₂ : ℝ}
  {s : Span F} {l : Catch s R T a₁ a₂} {H : Harmonics}
  (W : Swap x H l) (physical : Bool)

def field (j : Native.Index x) (L : ℝ) : Op x.H :=
  isometry (x.Q.embed j.site).symm.toLinearIsometry
    (j.energy.bounded fun e => (ChargeCeilings.Kind.positive.cap L e : ℂ))

def terminal (I : Native.Index x → Instrument x.H W.kit.H Admission.Record Unit) : Prop :=
  ∀ j E X, ((I j).event (0,0) E).pull X =
    ((instrument W physical).event (0,0) E).pull X

/-- A common count threshold for loaded and blank. Compare the charge
vectors at each fixed ceiling so their squared norms and first moments
refer to the very same output. -/
def readings (u : x.H.E) (load : Native.Index x → x.H.E) (P : Op x.H) : Prop :=
  ∀ L : ℝ, ∀ ε > (0 : ℝ), Native.EventuallyBoth (x := x) fun j =>
    ∀ (v z : x.H.E), (v = u ∧ z = load j) ∨ (v = x.o ∧ z = NativeBare.vacuum j) →
      let y := W.finish physical v
      let w := W.finish physical z
      let f := fun e => (ChargeCeilings.Kind.positive.cap L e : ℂ)
      let pressure := W.kit.split.left.pull P
      let memory := W.kit.split.right.pull (W.kit.A.bounded f)
      ‖w - y‖ < ε ∧ ‖ev w pressure - ev y pressure‖ < ε ∧
      ‖W.kit.split.left.pull (field j L) w -
        W.kit.split.left.pull (x.D.energy.bounded f) y‖ < ε ∧
      ‖memory w - memory y‖ < ε

def Installed (D : Admission.Rule x) (k : Admission.Command) (u : x.H.E)
    (load : Native.Index x → x.H.E) (P : Op x.H) : Prop :=
  ∃ (Q : FreeCharge W) (hu : ‖u‖ = 1),
    FiniteBill W Q physical u ∧ FiniteBill W Q physical x.o ∧
    D.operate k (request W Q physical u hu) (terminal W physical) ∧
    D.operate k (blankRequest W Q physical) (terminal W physical) ∧
    readings W physical u load P

theorem Installed.granted {D : Admission.Rule x} {k : Admission.Command}
    {u : x.H.E} {load : Native.Index x → x.H.E} {P : Op x.H}
    (h : Installed W physical D k u load P) : Granted W u P physical (D.grant k) := by
  obtain ⟨Q, hu, a, b, g, g₀, _⟩ := h
  exact ⟨Q, hu, a, b, g.1, g₀.1, pressureRead W Q u hu P physical⟩

end QG.Canonical.NativeExchange
