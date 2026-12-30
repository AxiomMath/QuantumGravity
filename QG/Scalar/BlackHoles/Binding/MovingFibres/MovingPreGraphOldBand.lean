import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPreGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveRows

/-! The old head band from the reserve rows of the same dyad and the actual
closed scalar-defect window. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open QG.Canonical.MovingProduct (Cell)

namespace QG.Scalar.Binding.MovingPreGraph

open MovingShiftGraph (HeadBand kineticBand oldWeight)
open MovingVacancyGeometry (defectReference oldStrip lateStrip)
open PhysicalBindingShiftGraph (vacancy_fixes_energy)
open private mass_pos rowSpan_fixes_energy from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private sharp_midpoint scale_le_dyad from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
open private lower_le_edge from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh
open private hard_kappa_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

private theorem cell_weight {a : Cell} (ha : 10 ≤ a.scaleIndex) :
    (1 / 10 : ℝ) ^ (5 / 3 : ℝ) * oldWeight a.dyad ≤ a.scale ^ (5 / 3 : ℝ) ∧
      a.scale ^ (5 / 3 : ℝ) ≤ 4 ^ (5 / 3 : ℝ) * oldWeight a.dyad := by
  have hmid : r a.dyad / 5 ≤ a.mid := by
    unfold Cell.mid
    linarith only [lower_le_edge a a.index, lower_le_edge a (a.index + 1)]
  have hlow : (1 / 10 : ℝ) * r a.dyad ≤ a.scale := by
    have hscale : 0 ≤ a.scale := by change 0 ≤ (a.scaleIndex : ℝ) ^ 4; positivity
    linarith only [hmid, (sharp_midpoint ha).2, hscale]
  have hr : 0 ≤ r a.dyad := zero_le_one.trans (r_one_le _)
  have hs : 0 ≤ a.scale := (mul_nonneg (by norm_num) hr).trans hlow
  constructor
  · rw [oldWeight, ← Real.mul_rpow (by norm_num : 0 ≤ (1 / 10 : ℝ)) hr]
    exact Real.rpow_le_rpow (mul_nonneg (by norm_num) hr) hlow (by norm_num)
  · rw [oldWeight, ← Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hr]
    exact Real.rpow_le_rpow hs (scale_le_dyad ha) (by norm_num)

private theorem one_le_weight (j : ℕ) : 1 ≤ oldWeight j := by
  unfold oldWeight
  exact Real.one_le_rpow (r_one_le j) (by norm_num)

private theorem energy_mem_band {lo hi W e : ℝ}
    (hl : lo * W ≤ e) (hu : e ≤ hi * W) : c.mass * e ∈ kineticBand c lo hi W := by
  change (c.mass * lo) * W ≤ c.mass * e ∧ c.mass * e ≤ (c.mass * hi) * W
  simpa only [mul_assoc] using
    And.intro (mul_le_mul_of_nonneg_left hl (mass_pos (c := c)).le)
      (mul_le_mul_of_nonneg_left hu (mass_pos (c := c)).le)

/-- Derive one common band for all old heads. The physical split supplies a
convergent reserve sum confined to the head's dyad and its exact scalar defect
read. A nonzero defect uses the same lower-price condition as the physical
defect recoil construction. -/
def old_head_band {P : ℕ → Op x.H} {lower : ℕ → ℝ} {first : ℕ}
    {E : Cell → Hilbert} (J : ∀ a, Iso (E a) x.H)
    (rows : MovingReserveRows.InRows J p first) (hfirst : 10 ≤ first)
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first)
    (price : ∃ C > (0 : ℝ), ∀ j, |lower j - defectReference p j| ≤ C)
    (split : ∀ j (v : x.H.E), ∃ (u e : x.H.E) (coeff : ∀ a, (E a).E),
      HasSum (fun a : Cell => if a.dyad = j then J a (coeff a) else 0) u ∧
      (MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (.defect j)).reads e ∧
      (e ≠ 0 → r j / 4 ≤ lower j) ∧ P j v = u + e) :
    HeadBand x (fun j v => P j v) oldWeight := by
  classical
  let K := (Body.kappa p true) ^ (-8 / 3 : ℝ) / 25
  let R := p.κ ^ (-8 / 3 : ℝ)
  let C := Classical.choose price
  have hC : 0 < C := (Classical.choose_spec price).1
  have hprice : ∀ j, |lower j - defectReference p j| ≤ C := (Classical.choose_spec price).2
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (hard_kappa_pos p) _) (by norm_num)
  have hR : 0 < R := Real.rpow_pos_of_pos p.price.1 _
  let rowLo := R * (1 / 10 : ℝ) ^ (5 / 3 : ℝ) / 4
  let rowHi := 2 * R * 4 ^ (5 / 3 : ℝ)
  let defectLo := K / (1 + 4 * C)
  let defectHi := K + C + 1
  let lo := min rowLo defectLo
  let hi := max rowHi defectHi
  have hden : 0 < 1 + 4 * C := by linarith
  have hrowLo : 0 < rowLo :=
    div_pos (mul_pos hR (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
  have hdefectLo : 0 < defectLo := div_pos hK hden
  have hlo : 0 < lo := lt_min hrowLo hdefectLo
  have hlhi : lo ≤ hi := by
    refine (min_le_right _ _).trans (_root_.le_trans ?_ (le_max_right _ _))
    have hle : defectLo ≤ K := (div_le_iff₀ hden).mpr (by nlinarith [mul_pos hK hC])
    exact hle.trans (by dsimp [defectHi]; linarith)
  refine ⟨lo, hi, hlo, hlhi, ?_⟩
  intro j v
  obtain ⟨u, e, coeff, hsum, hread, hrecoil, hsplit⟩ := split j v
  let S := kineticBand c lo hi (oldWeight j)
  have hS : MeasurableSet S := measurableSet_Icc
  have hw : 0 ≤ oldWeight j := zero_le_one.trans (one_le_weight j)
  have hrow_fixed (a : Cell) :
      x.F.energy.P S (if a.dyad = j then J a (coeff a) else 0) =
        (if a.dyad = j then J a (coeff a) else 0) := by
    by_cases hj : a.dyad = j
    · rw [ite_eq_left hj]
      by_cases hz : J a (coeff a) = 0
      · rw [hz, map_zero]
      obtain ⟨hstart, hrow⟩ := rows a (coeff a) hz
      have hweight := cell_weight (hfirst.trans hstart)
      rw [hj] at hweight
      refine rowSpan_fixes_energy hS ?_ hrow
      intro n hard g k σ h
      have hmem := enclosure a.scaleIndex hstart true hard n univ g k σ h
      have hlow : rowLo * oldWeight j ≤ Body.energy c k := by
        calc
          _ = R * ((1 / 10 : ℝ) ^ (5 / 3 : ℝ) * oldWeight j) / 4 := by
            dsimp [rowLo]
            ring
          _ ≤ R * a.scale ^ (5 / 3 : ℝ) / 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hweight.1 hR.le) (by norm_num)
          _ ≤ _ := hmem.1
      have hhigh : Body.energy c k ≤ rowHi * oldWeight j := by
        calc
          _ ≤ 2 * R * a.scale ^ (5 / 3 : ℝ) := hmem.2
          _ ≤ 2 * R * (4 ^ (5 / 3 : ℝ) * oldWeight j) :=
            mul_le_mul_of_nonneg_left hweight.2 (mul_nonneg (by norm_num) hR.le)
          _ = _ := by dsimp [rowHi]; ring
      exact energy_mem_band ((mul_le_mul_of_nonneg_right (min_le_left _ _) hw).trans hlow)
        (hhigh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
    · rw [ite_eq_right hj, map_zero]
  have hu : x.F.energy.P S u = u :=
    ((hsum.mapL (x.F.energy.P S)).congr_fun (fun a => (hrow_fixed a).symm)).unique hsum
  have he : x.F.energy.P S e = e := by
    by_cases he : e = 0
    · rw [he, map_zero]
    have hlower := hrecoil he
    have hnear : |lower j - K * oldWeight j| ≤ C := by
      have href : defectReference p j = K * oldWeight j := by
        dsimp [defectReference, K, oldWeight]
        ring
      simpa only [href] using hprice j
    have hdefect_lower : defectLo * oldWeight j ≤ lower j := by
      dsimp [defectLo]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hone : 1 / 4 ≤ lower j := by linarith only [hlower, r_one_le j]
      have hC' := mul_le_mul_of_nonneg_left hone (show 0 ≤ 4 * C by positivity)
      nlinarith only [(abs_le.mp hnear).1, hC']
    have hdefect_upper : lower j + 1 ≤ defectHi * oldWeight j := by
      have hC' := mul_le_mul_of_nonneg_left (one_le_weight j) (show 0 ≤ C + 1 by positivity)
      dsimp [defectHi]
      nlinarith only [(abs_le.mp hnear).2, hC']
    refine vacancy_fixes_energy _ hS ?_ hread
    intro d hd
    change lower j ≤ d ∧ d ≤ lower j + 1 at hd
    exact energy_mem_band
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hw).trans (hdefect_lower.trans hd.1))
      (hd.2.trans (hdefect_upper.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)))
  change x.F.energy.P S (P j v) = P j v
  rw [hsplit, map_add, hu, he]

end QG.Scalar.Binding.MovingPreGraph
