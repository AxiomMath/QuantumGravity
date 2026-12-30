import QG.Approximation.GramKernels.ProbeSmooth
import QG.Approximation.GramKernels.WeylPair

/-! The scalar script evaluates the full mixed matrix coefficient. Each derivative is taken on the actual Stone domain of the suffix. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {ι : Type} {H : Hilbert} {A : Snapshot H} {G : FormPair}
    {x y : H.E} {z : ι → Label} {a b : Label}

namespace WeylLaw

variable (law : WeylLaw A G)
include law

theorem derivative {u : List Pulse} (hz : A.ReadyAt y) (x : H.E) (a : Label) :
    HasDerivAt (fun t : ℝ => ⟪x,A.W (t • a) (A.act u y)⟫_ℂ)
      (Complex.I * ⟪x,A.act (.field a :: u) y⟫_ℂ) 0 := by
  have h := law.field a _ _ (hz (.field a) u)
  simpa only [inner_smul_right,inner_zero_left,add_zero] using
    (hasDerivAt_const (0:ℝ) x).inner ℂ h

theorem compute [Fintype ι] (hv : vacuumPair A G x y) (z : ι → Label)
    (b : Label) (hb : A.ReadyAt (A.W b y)) (w : Script ι) (a : Label) :
    ⟪A.W a x,A.act (Script.play w z) (A.W b y)⟫_ℂ =
      (shared G a b * ⟪x,y⟫_ℂ) * Script.test w (readings G z a b) := by
  induction w generalizing a with
  | nil => exact (law.start hv a b).trans (mul_one _).symm
  | cons e w ih =>
    obtain ⟨d,i⟩ := e
    have he (t : ℝ) :
        ⟪A.W a x,A.W (t • z i) (A.act (Script.play w z) (A.W b y))⟫_ℂ =
          (shared G a b * ⟪x,y⟫_ℂ) *
            Script.insert i (Script.test w) (readings G z a b) t := by
      rw [law.shift,ih,readings_turn,Script.insert,
        ← mul_assoc,← mul_assoc,shared_scale G z a b i t]
      ring
    cases d
    · change ⟪_,A.act (.move (z i) :: _) _⟫_ℂ = _
      rw [Snapshot.act_move]
      simpa only [one_smul,Script.test,Script.play] using he 1
    have hd := law.derivative (u := Script.play w z) hb (A.W a x) (z i)
    simp_rw [he] at hd
    have h := hd.unique ((Script.hasDeriv w _ _).const_mul _)
    change ⟪_,A.act (.field (z i) :: Script.play w z) _⟫_ℂ = _
    rw [Script.test]
    calc
      _ = -Complex.I * (Complex.I * ⟪A.W a x,A.act
          (.field (z i) :: Script.play w z) (A.W b y)⟫_ℂ) := by
        rw [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
      _ = _ := by rw [h]; ring

end WeylLaw
end QG.Approximation
