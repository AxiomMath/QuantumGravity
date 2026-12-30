import QG.Canonical.CellRegion
import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

/-! The square floor on the radial supports and the two-cell interval cover. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.Canonical.RadialDelay
open QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem broad_square_floor (c : Constants) (W : Canonical.RadialDelay.Windows) (start : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} {k : Shell n},
      energy c k ≤ L^(101/100 : ℝ) →
      (k ∈ windowSet c W n ∨ Canonical.CellRegion.carrier c W start k) →
      (c.mass/c.hbar)^2 / (1+(W.stage L : ℝ)) ≤ responseSquareObservable.value n k := by
  obtain ⟨B, hSlow⟩ := eventually_atTop.1 W.slow
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop B,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 98/100)).eventually_ge_atTop 3]
    with L hL hB hLarge
  intro n k hCap hRegion
  let x := (n : ℝ)^(1/4 : ℝ)
  let E := energy c k
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hEnergy : E = (c.hbar/c.mass)*(∑ i, ‖k i‖) := by
    dsimp only [E]
    rw [energy, Boson.freeTotal_time, ← Finset.mul_sum]
    ring
  have hE₀ : 0 ≤ E := by
    rw [hEnergy]
    exact mul_nonneg (div_nonneg c.quantum.le hm.le) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hx₀ : 0 ≤ x := by positivity
  have hxFour : x^4 = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hData : 5 ≤ n ∧ 1/(1+(W.stage x : ℝ)) ≤ E^2/n ∧ x ≤ L := by
    rcases hRegion with hWin | hCell
    · have hn : 5 ≤ n := hWin.1
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hFloor : 1/(1+(W.stage x : ℝ)) ≤ E^2/n := hWin.2.2.1.1
      refine ⟨hn, hFloor, le_of_not_gt ?_⟩
      intro hxL
      have hStage : (W.stage x : ℝ) ≤ 1 + Real.log (1+x) := hSlow x (hB.trans hxL.le)
      have hLog : Real.log (1+x) ≤ x := by
        linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)]
      have hStageBound : 1+(W.stage x : ℝ) ≤ 3*x := by
        linarith only [hStage, hLog, hL.trans hxL.le]
      have hE₂ : E^2 ≤ L^(202/100 : ℝ) := calc
        _ ≤ (L^(101/100 : ℝ))^2 := pow_le_pow_left₀ hE₀ hCap 2
        _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
      have hPower : L^(202/100 : ℝ)*3 ≤ L^3 := calc
        _ ≤ L^(202/100 : ℝ)*L^(98/100 : ℝ) :=
          mul_le_mul_of_nonneg_left hLarge (by positivity)
        _ = _ := by rw [← Real.rpow_add hL₀]; norm_num [Real.rpow_natCast]
      have hCount : (n : ℝ) ≤ E^2*(1+(W.stage x : ℝ)) := by
        simpa only [one_mul] using (div_le_div_iff₀ (by positivity) hn₀).mp hFloor
      have hImpossible : (n : ℝ) < x^4 := calc
        _ ≤ E^2*(1+(W.stage x : ℝ)) := hCount
        _ ≤ L^(202/100 : ℝ)*(3*x) := mul_le_mul hE₂ hStageBound (by positivity) (by positivity)
        _ = (L^(202/100 : ℝ)*3)*x := by ring
        _ ≤ L^3*x := mul_le_mul_of_nonneg_right hPower hx₀
        _ < x^3*x := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxL hL₀.le (by decide))
          (hL₀.trans hxL)
        _ = _ := by ring
      exact (not_lt_of_ge hxFour.le) hImpossible
    · have hCount : (n : ℝ) ≤ E^3 := hCell.2.2.1
      have hBound : (n : ℝ) ≤ L^(4 : ℝ) := calc
        _ ≤ E^3 := hCount
        _ ≤ (L^(101/100 : ℝ))^3 := pow_le_pow_left₀ hE₀ hCap 3
        _ = L^(303/100 : ℝ) := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      refine ⟨hCell.2.1, ?_, ?_⟩
      · rw [one_div]
        exact hCell.2.2.2.1
      · calc
          x ≤ (L^(4 : ℝ))^(1/4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hBound (by norm_num)
          _ = L := by rw [← Real.rpow_mul hL₀.le]; norm_num
  obtain ⟨hn, hFloor, hxL⟩ := hData
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hStage : (W.stage x : ℝ) ≤ W.stage L := by exact_mod_cast W.increasing hxL
  have hUnscale : (c.mass/c.hbar)*E = ∑ i, ‖k i‖ := by
    rw [hEnergy]
    field_simp [hm.ne', c.quantum.ne']
  have hCS : (∑ i, ‖k i‖)^2 ≤ (n : ℝ)*responseSquareObservable.value n k := by
    simpa only [responseSquareObservable, Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => ‖k i‖))
  calc
    _ = (c.mass/c.hbar)^2*(1/(1+(W.stage L : ℝ))) := by rw [← mul_div_assoc, mul_one]
    _ ≤ (c.mass/c.hbar)^2*(1/(1+(W.stage x : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add le_rfl hStage))
        (sq_nonneg _)
    _ ≤ (c.mass/c.hbar)^2*(E^2/n) := mul_le_mul_of_nonneg_left hFloor (sq_nonneg _)
    _ = (∑ i, ‖k i‖)^2/n := by rw [← mul_div_assoc, ← mul_pow, hUnscale]
    _ ≤ _ := (div_le_iff₀ hn₀).mpr (by simpa only [mul_comm] using hCS)

theorem broad_interval_grid :
    ∀ᶠ L : ℝ in atTop, ∃ I : Finset (Set ℝ),
      (I.card : ℝ) ≤ L ∧
      (∀ s ∈ I, ∃ lo hi : ℝ, s = Icc lo hi ∧ 0 ≤ lo ∧ lo ≤ hi ∧
        hi ≤ L^(1/100 : ℝ) ∧ hi-lo ≤ L^(-1/3 : ℝ)) ∧
      ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(9/1000 : ℝ) →
        hi-lo ≤ L^(-2/5 : ℝ) → ∃ s ∈ I, Icc lo hi ⊆ s := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).eventually_ge_atTop 3]
    with L hL hLarge
  let mesh := L^(-2/5 : ℝ)
  let cap := L^(9/1000 : ℝ)
  let q := cap/mesh
  let cell (i : ℕ) := Icc ((i : ℝ)*mesh) (((i : ℝ)+2)*mesh)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hMesh : 0 < mesh := Real.rpow_pos_of_pos hL₀ _
  have hCap : 0 < cap := Real.rpow_pos_of_pos hL₀ _
  have hq₀ : 0 ≤ q := div_nonneg hCap.le hMesh.le
  have hq : q = L^(409/1000 : ℝ) := by
    dsimp only [q, cap, mesh]
    rw [div_eq_mul_inv, ← Real.rpow_neg hL₀.le, ← Real.rpow_add hL₀]
    norm_num
  have hAbsorb {a b : ℝ} (hab : a + 1/1000 ≤ b) : 3*L^a ≤ L^b := calc
    _ ≤ L^(1/1000 : ℝ)*L^a := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = L^(a+1/1000) := by rw [Real.rpow_add hL₀, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hab
  refine ⟨(Finset.range (⌊q⌋₊+1)).image cell, ?_, ?_, ?_⟩
  · have hCard : (((Finset.range (⌊q⌋₊+1)).image cell).card : ℝ) ≤
        ((⌊q⌋₊ : ℕ) : ℝ)+1 := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range (⌊q⌋₊+1)))
    calc
      _ ≤ ((⌊q⌋₊ : ℕ) : ℝ)+1 := hCard
      _ ≤ q+1 := add_le_add (Nat.floor_le hq₀) le_rfl
      _ ≤ 3*q := by linarith only [hq ▸ Real.one_le_rpow hL (show (0 : ℝ) ≤ 409/1000 by norm_num)]
      _ ≤ L^(1 : ℝ) := by rw [hq]; exact hAbsorb (by norm_num)
      _ = L := Real.rpow_one L
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    have hiq : (i : ℝ) ≤ q := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
      (Nat.floor_le hq₀)
    have hMeshCap : mesh ≤ cap := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    refine ⟨(i : ℝ)*mesh, ((i : ℝ)+2)*mesh, rfl, by positivity,
      mul_le_mul_of_nonneg_right (by linarith) hMesh.le, ?_, ?_⟩
    · have hqMesh : q*mesh = cap := div_mul_cancel₀ _ hMesh.ne'
      calc
        _ ≤ (q+2)*mesh := mul_le_mul_of_nonneg_right (add_le_add hiq le_rfl) hMesh.le
        _ = cap+2*mesh := by rw [add_mul, hqMesh]
        _ ≤ 3*cap := by linarith only [hMeshCap]
        _ ≤ _ := hAbsorb (by norm_num)
    · calc
        _ = 2*mesh := by ring
        _ ≤ 3*mesh := by linarith only [hMesh]
        _ ≤ _ := hAbsorb (by norm_num)
  · intro lo hi hLo hOrd hHi hWidth
    change hi-lo ≤ mesh at hWidth
    let i := ⌊lo/mesh⌋₊
    have hiq : i ≤ ⌊q⌋₊ := Nat.floor_mono
      ((div_le_div_iff_of_pos_right hMesh).mpr (hOrd.trans hHi))
    refine ⟨cell i, Finset.mem_image.mpr ⟨i,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hiq), rfl⟩, Icc_subset_Icc ?_ ?_⟩
    · exact (le_div_iff₀ hMesh).mp (Nat.floor_le (div_nonneg hLo hMesh.le))
    · have hFloor : lo < ((i : ℝ)+1)*mesh :=
        (div_lt_iff₀ hMesh).mp (Nat.lt_floor_add_one (lo/mesh))
      calc
        hi ≤ lo+mesh := by linarith only [hWidth]
        _ ≤ ((i : ℝ)+1)*mesh+mesh := add_le_add hFloor.le le_rfl
        _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
