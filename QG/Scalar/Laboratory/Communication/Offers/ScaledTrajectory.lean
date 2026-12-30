import QG.Scalar.Laboratory.Communication.Offers.ScaledCircle
import QG.Canonical.Passage

/-! The physical time on each transported clock fibre is divided by
the stage dilation. The normalized offset stays fixed. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory.ScaledTrajectory

open ScalarModel Boson Recognition Canonical.Timing
open ScalarModel.Lab (Ordinary Step Means)
open ScaledSpares ScaledGate ScaledCircle

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L ε : ℝ}
  {O : Ordinary A} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}
  (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hL : 0 < L) (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)
  {C : Circle O 1 ε y g slots}

local notation "Uₗ" => S.scaling L
local notation "C₁" => circle a S b hx hL hq hp C

/-- Conjugate the actual unitary trajectory by the Fock dilation and
evaluate it at the scaled physical date. -/
def trajectory (P : Trajectory C) : Trajectory C₁ where
  U θ t := carryUnitary Uₗ (P.U θ (t / L))
  initial θ hθ v := by
    obtain ⟨v, rfl⟩ := (Uₗ).surjective v
    rw [carryUnitary_at, neg_div, div_self hL.ne', P.initial θ hθ v]
  continuous v := by
    change Continuous (fun z : ℝ × ℝ => Uₗ (P.U z.1 (z.2 / L) ((Uₗ).symm v)))
    exact (Uₗ).continuous.comp ((P.continuous ((Uₗ).symm v)).comp
      (continuous_fst.prodMk (continuous_snd.div_const L)))
  derivative θ hθ t ht v := by
    obtain ⟨v, rfl⟩ := (Uₗ).surjective v
    have hDate : t / L ∈ Icc (-1 : ℝ) (4 * 1) := by
      refine ⟨(le_div_iff₀ hL).mpr ?_, (div_le_iff₀ hL).mpr ?_⟩
      · simpa only [neg_mul, one_mul] using ht.1
      · simpa only [mul_one] using ht.2
    have hTime : HasDerivAt (fun r : ℝ => r / L) L⁻¹ t := by
      simpa only [id_eq, one_div] using (hasDerivAt_id t).div_const L
    have hOld := (P.derivative θ hθ (t / L) hDate v).scomp t hTime
    have hCarry := ((unitaryOp Uₗ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hOld
    change HasDerivAt (fun r : ℝ => Uₗ (P.U θ (r / L) v))
      (Uₗ (L⁻¹ • ((-Complex.I / (1 : ℂ)) • C.B (t / L / 1 + θ) (P.U θ (t / L) v)))) t at hCarry
    simp only [carryUnitary_at, circle_B, carryAt]
    simpa only [div_one, ← Complex.coe_smul, map_smul, Complex.ofReal_inv,
      smul_smul, div_eq_mul_inv, inv_one, mul_one, mul_comm _ (-Complex.I)] using hCarry

theorem trajectory_U (P : Trajectory C) (θ t : ℝ) (v : x.H.E) :
    (trajectory a S b hx hL hq hp P).U θ t (Uₗ v) =
      Uₗ (P.U θ (t / L) v) := carryUnitary_at Uₗ _ v

end QG.Scalar.Measurements.Laboratory.ScaledTrajectory
