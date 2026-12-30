import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeAnnulus
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPrice

/-! Pointwise size and list length of the slow cosine modes. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Fields
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh
open private slow_cube_scale_pos slow_cube_width_pos slow_cube_ring_bounds slow_cube_log_sqrt
  from QG.Scalar.Integration.SlowRows.RegisteredSlowCubeAnnulus

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Uniform pointwise bound for every mode of a meeting cell. -/
def slowCubeBound (N k : ℕ) : ℝ :=
  (Real.sqrt ((96 * N : ℝ) * r k * (1 + Real.log (r k)))) ^ 3

private theorem slow_cube_sqrt_le_log (k : ℕ) :
    Real.sqrt (Real.log (r k)) ≤ 1 + Real.log (r k) := by
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith only [hlog, sq_nonneg (Real.log (r k))]

theorem slow_cube_mode_sup {N k : ℕ} (C : WickVertexCubeFamily N) (hk : 2 ≤ r k)
    (l : WickVertexCubeLabel N)
    (hl : ∃ p ∈ WickVertexShellCell.region (⟨l.ring, l.cell⟩ : WickVertexShellCell N),
      p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k))
    (x : Space3) (a : Component) : ‖C.mode l x a‖ ≤ slowCubeBound N k := by
  let w := (2 : ℝ)^l.ring * (1 / (N : ℝ))
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw : 0 < w := by unfold w; positivity
  have hr := radialDyad_pos k
  have hlog : 0 < Real.log (r k) := Real.log_pos (by linarith)
  have hLo := (slow_cube_ring_bounds C.positive hk ⟨l.ring, l.cell⟩ hl).1
  have hW : 1 ≤ w * ((48 * N : ℝ) * r k * (1 + Real.log (r k))) := calc
    1 ≤ (2 : ℝ)^l.ring * (48 * r k * Real.sqrt (Real.log (r k))) :=
      (div_le_iff₀ (by positivity : 0 < 48 * r k * Real.sqrt (Real.log (r k)))).mp hLo
    _ ≤ (2 : ℝ)^l.ring * (48 * r k * (1 + Real.log (r k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (slow_cube_sqrt_le_log k) (by positivity))
        (by positivity)
    _ = _ := by unfold w; field_simp [hN.ne']
  have hPrice : 2 / w ≤ (96 * N : ℝ) * r k * (1 + Real.log (r k)) := by
    apply (div_le_iff₀ hw).mpr
    nlinarith only [hW]
  refine (wickVertexDyadic_modeSup C l x a).trans ?_
  change (Real.sqrt 2 / Real.sqrt w) ^ 3 ≤ slowCubeBound N k
  unfold slowCubeBound
  apply pow_le_pow_left₀ (by positivity) _ 3
  rw [← Real.sqrt_div (by norm_num : 0 ≤ (2 : ℝ))]
  exact Real.sqrt_le_sqrt hPrice

theorem slow_cube_bound_sq (N k : ℕ) :
    (slowCubeBound N k) ^ 2 ≤ (96 * N : ℝ)^3 * (r k)^3 * (1 + Real.log (r k))^3 := by
  have hr := radialDyad_pos k
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  unfold slowCubeBound
  rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  simp only [mul_pow, le_refl]

theorem slow_cube_cover_card {N k : ℕ} (C : WickVertexCubeFamily N) (hk : 2 ≤ r k)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ v ∈ I, ∃ x ∈ v.region, x ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k)) :
    (I.card : ℝ) ≤ 200 * (1 + Real.log (r k)) *
      Fintype.card {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N} := by
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  refine (wickVertexDyadic_cover_card C.positive (slow_cube_scale_pos k) (slow_cube_width_pos k) I hI).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hL := (slow_cube_log_sqrt hk).trans
    (mul_le_mul_of_nonneg_left (slow_cube_sqrt_le_log k) (by norm_num : (0 : ℝ) ≤ 2))
  unfold slowCubeWidth
  linarith

end QG.Scalar.Integration.RegisteredSplitting
