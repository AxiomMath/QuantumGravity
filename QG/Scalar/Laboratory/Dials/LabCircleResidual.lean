import QG.Scalar.Laboratory.Dials.LabCircleLiftDerivative
import QG.Scalar.Laboratory.Dials.LabCircleMatrix

/-! The compressed drive has the same diagonal frequencies as the translated
pulse. Only its potential contributes to the column residual. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

def labCirclePotentialColumn (C : Circle D S ε y g t) {r : ℕ} (k : Frequency r)
    (u : Frequency r → x.H.E) : x.H.E :=
  (16 : ℝ)⁻¹ • ∫ z in (-8 : ℝ)..8, cis (-ω k*z) • C.B z (∑ l, cis (ω l*z) • u l)

def labCircleColumnError {C : Circle D S ε y g t} (P : Trajectory C)
    {r : ℕ} (Q : Op x.H) (a : ℝ) (v : ℝ → x.H.E) (k : Frequency r) : x.H.E :=
  labCircleLiftColumn C k a (fun θ => C.B (a/S+θ) (P.U θ a (v θ))) -
    labCirclePotentialColumn C k (fun l => Q (labCircleLiftColumn C l a (fun θ => P.U θ a (v θ))))

/-- The derivative on the addressed stock is the finite dial action plus the
potential residual. The diagonal cancels exactly, including stock projection. -/
theorem labCircle_liftPacket_residual {C : Circle D S ε y g t} (P : Trajectory C)
    {a : ℝ} (ha : a ∈ Ioo (-S) (4*S)) {r : ℕ} (B : DialBank x r) (s : Preset)
    {d : Op x.H} (hd : blockClock B C d s)
    {v : ℝ → x.H.E} (hv : Continuous v) :
    HasDerivAt (fun b => liftPacket B C s b (fun θ => P.U θ b (v θ)))
      ((-Complex.I / (S : ℂ)) •
        (d (liftPacket B C s a (fun θ => P.U θ a (v θ))) +
          ∑ k, B.V s k (labCircleColumnError P B.Q a v k))) a := by
  let F (k : Frequency r) := labCircleLiftColumn C k a (fun θ => P.U θ a (v θ))
  let G (k : Frequency r) := labCircleLiftColumn C k a (fun θ => C.B (a/S+θ) (P.U θ a (v θ)))
  let M (k : Frequency r) := labCirclePotentialColumn C k (fun l => B.Q (F l))
  have h := labCircle_liftPacket_deriv P ha B s hv
  change HasDerivAt _ ((-Complex.I / (S : ℂ)) • ∑ k, B.V s k (ω k • F k + G k)) a at h
  change HasDerivAt _ ((-Complex.I / (S : ℂ)) •
    (d (∑ k, B.V s k (F k)) + ∑ k, B.V s k (G k - M k))) a
  convert h using 1
  rw [labDialColumns_apply B hd]
  simp_rw [labCircle_entry_apply_sum]
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change B.V s k (ω k • B.Q (F k) + M k) + B.V s k (G k - M k) =
    B.V s k (ω k • F k + G k)
  simp only [← Complex.coe_smul, map_add, map_sub, map_smul, labDialColumn_project]
  abel

end QG.Scalar.Laboratory
