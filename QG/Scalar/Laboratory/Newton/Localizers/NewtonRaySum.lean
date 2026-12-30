import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup

/-! The local row before subtraction in `sp:I:qu:outer-guards`. Only bounded energy and
finite count are used to read its sum. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At an energy clip read the actual row on the same count cut and
the same splitting windows as the inner product. Both signs of the
physical window enter the projected shell. -/
def NewtonRaySum {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    (H : Bool → ℕ → ℕ → Op completedHilbert) : Prop :=
  let w := Z.window
  let R (n : ℕ) := (2:ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  ∀ᶠ j : ℕ in atTop, ∀ i : Bool, ∀ᶠ d : ℝ in atTop,
    ∃ U : ℕ → Op completedHilbert,
      (∀ n u v, ⟪u, U n v⟫_ℂ =
        wickVertexDyadic_windowForm cube c (ramp c) (profile c) (R n) (ℓ n) (w.I n)
          completedSectors (w.cap n) (w.F n) d u v) ∧
      let P := (base c).F.energy.P (Iic d)
      ∀ m v, finiteCount (base c) m v → P v = v →
        HasSum (fun n : ℕ =>
          if Nat.sqrt (w.d+n) % 2 = (if i then 1 else 0) ∧ (r j)^(2/3:ℝ) ≤ R n then
            wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/R n) (w.C₂/(R n)^2)
              (U n + (U n).adjoint) v
          else 0) (P (H i m j v))

/-- Every tested window is late, and its local threshold is below
the lower of the two square gaps used on the partial orbits. -/
theorem newton_ray_meeting (c : Constants) {A : ℕ → Prop} (h : ∀ᶠ j in atTop, A j)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d → d ≤ B*L →
      ∀ j, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
        A j ∧ (r j)^(2/3:ℝ) ≤ L^(183/256:ℝ) := by
  obtain ⟨j₁,late⟩ := eventually_atTop.mp h
  have hm := mass_pos c
  have growth := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 183/256-2/3)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (8*(c.mass*r j₁)/b),
    growth.eventually_ge_atTop ((8*B/c.mass)^(2/3:ℝ))] with L hL hMin hScale
  intro d hd hD j hj
  have mono : StrictMono r := pow_right_strictMono₀ (by norm_num)
  have hMin' := (div_le_iff₀ hb).mp hMin
  rw [mul_comm L b] at hMin'
  have hj₁ : j₁ ≤ j := mono.le_iff_le.mp ((mul_le_mul_iff_right₀ hm).mp
    (by linarith only [hMin',hd,hj.1]))
  have hMax : r j ≤ 8*B/c.mass*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm (r j),mul_assoc]
    exact hj.2.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
  refine ⟨late j hj₁,?_⟩
  calc
    _ ≤ (8*B/c.mass*L)^(2/3:ℝ) := Real.rpow_le_rpow (radialDyad_pos j).le hMax (by norm_num)
    _ = (8*B/c.mass)^(2/3:ℝ)*L^(2/3:ℝ) := Real.mul_rpow (by positivity) hL.le
    _ ≤ L^(183/256-2/3:ℝ)*L^(2/3:ℝ) := mul_le_mul_of_nonneg_right hScale (by positivity)
    _ = _ := by rw [← Real.rpow_add hL,sub_add_cancel]

end QG.Scalar.Laboratory
