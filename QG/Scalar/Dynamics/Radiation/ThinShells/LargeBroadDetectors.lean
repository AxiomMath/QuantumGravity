import QG.Scalar.Laboratory.Newton.Probes.NewtonHitArc
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenu
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadSelectedIncident

/-! Finite selected-occupation detector menus for broad incident inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A fixed finite menu at each dyad detects the compactly controlled
incident labels at every inverse power. Its projections annihilate the
total count at the dyad floor and belong to the selected band on every
finite count cut. -/
theorem broad_selected_detectors (c : Constants) (C : ℕ → Set RealFrameAmbient)
    (hC : ∀ j, TotallyBounded (C j)) :
    ∃ G : ℕ → Set (Op completedHilbert),
      (∀ j, (G j).Finite ∧ ∀ P ∈ G j, IsStarProjection P ∧
        P * (completedSectors.fock c.hbar).number.P (Iic (r j)) = 0 ∧
        ∀ n, newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace (newtonHitBand c j) n) ∧
      ∀ {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, Tendsto L atTop atTop →
        BroadInputs (base c) L R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ j, (L n)^(99/100 : ℝ) / 8 ≤ c.mass * r j → c.mass * r j ≤ 8 * L n →
        ∀ f : Amp, Amplitude f → ampLp (dilate (L n) f) ∈ C j →
        (L n)^(-1/16 : ℝ) ≤ normAmp ((newtonHitBand c j).indicator (dilate (L n) f)) →
        ∃ P ∈ G j,
          let u := completedSectors.scaling (L n) (completedSectors.displacement (L n • f) (v n))
          ‖u - P u‖ ≤ (L n)^(-p) * D n := by
  have hDyad (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hBand (j : ℕ) : MeasurableSet (newtonHitBand c j) :=
    (show Measurable (frequency c) from measurable_const.mul measurable_norm) measurableSet_Icc
  let η (j : ℕ) := (r j)^(-(3/32 : ℝ))
  have hη (j : ℕ) : 0 < η j := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hDyad j)) _
  choose E hE hCover using fun j => broad_compact_modes (hBand j) (hC j) (hη j)
  let mode (j : ℕ) (g : ↥(E j)) (_ : Fin 1) := g.val
  have hmValid (j : ℕ) (g : ↥(E j)) (i : Fin 1) : Amplitude (mode j g i) :=
    (hE j g.val g.property).1
  have hmOrtho (j : ℕ) (g : ↥(E j)) (i k : Fin 1) :
      pairAmp (mode j g i) (mode j g k) = if i = k then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim i k)]
    exact (hE j g.val g.property).2.1
  let cap (j : ℕ) : ℕ := ⌊(r j)^(3/2 : ℝ)⌋₊
  let P (j : ℕ) (g : ↥(E j)) :=
    1 - newton_hit_occupation_cut completedSectors (mode j g) (hmValid j g) (hmOrtho j g) (cap j)
  refine ⟨fun j => range (P j), ?_, ?_⟩
  · intro j
    refine ⟨finite_range _, ?_⟩
    rintro _ ⟨g, rfl⟩
    refine ⟨newton_hit_occupation_complement_star _ _ _ _, ?_,
      newton_hit_detector (mode j g) (hmValid j g) (hmOrtho j g)
        (fun _ => (hE j g.val g.property).2.2) _⟩
    let N := (completedSectors.fock c.hbar).number
    have hZero : P j g * N.P (Iic ((r j)^(3/2 : ℝ))) = 0 :=
      newton_hit_occupation_complement_number _ _ _ c
        (Real.rpow_nonneg (zero_le_one.trans (hDyad j)) _)
    have hSub : Iic (r j) ⊆ Iic ((r j)^(3/2 : ℝ)) :=
      Iic_subset_Iic.mpr (Real.self_le_rpow_of_one_le (hDyad j) (by norm_num))
    have hProj : N.P (Iic ((r j)^(3/2 : ℝ))) * N.P (Iic (r j)) = N.P (Iic (r j)) := by
      rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hSub]
    change P j g * N.P (Iic (r j)) = 0
    rw [← hProj, ← mul_assoc, hZero, zero_mul]
  intro L R D v hL h p hp
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let A := (8 * c.mass)⁻¹
  let K₀ := 8 / c.mass
  let K := max K₀ (K₀^(3/2 : ℝ))
  have hA : 0 < A := inv_pos.mpr (by positivity)
  have hK₀ : 0 < K₀ := div_pos (by norm_num) hMass
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  have hUpperGrowth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 97/3200)).comp hL
  have hLowerGrowth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).comp hL
  have hUpperRate := hUpperGrowth.eventually_ge_atTop (2 * A^(-(3/32 : ℝ)))
  have hLowerRate := hLowerGrowth.eventually_ge_atTop (K₀^(3/32 : ℝ))
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hUpperRate, hLowerRate,
    h.selected_suppression hL hK hp] with n hl hUpper hLower hSuppress
  intro j hLo hHi f hf hfC hfNorm
  let l := L n
  let B := r j
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hB : 0 < B := zero_lt_one.trans_le (hDyad j)
  have hBA : A * l^(99/100 : ℝ) ≤ B := by
    dsimp only [A]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : 0 < 8 * c.mass)).mpr
    nlinarith only [(div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hLo]
  have hBK : B ≤ K₀ * l := by
    dsimp only [K₀]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hMass).mpr (by simpa only [mul_comm B] using hHi)
  have hMenuMargin : 2 * η j ≤ l^(-1/16 : ℝ) := calc
    _ ≤ 2 * (A * l^(99/100 : ℝ))^(-(3/32 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hBA (by norm_num)) (by norm_num)
    _ = (2 * A^(-(3/32 : ℝ))) * l^(-297/3200 : ℝ) := by
      rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hl₀.le, mul_assoc]
      norm_num
    _ ≤ l^(97/3200 : ℝ) * l^(-297/3200 : ℝ) :=
      mul_le_mul_of_nonneg_right hUpper (by positivity)
    _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  have hWeylMargin : l^(-1/8 : ℝ) ≤ η j := calc
    _ = l^(-(1/32 : ℝ)) * l^(-(3/32 : ℝ)) := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ K₀^(-(3/32 : ℝ)) * l^(-(3/32 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Real.rpow_neg hl₀.le, Real.rpow_neg hK₀.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hK₀ _) hLower
    _ = (K₀ * l)^(-(3/32 : ℝ)) := (Real.mul_rpow hK₀.le hl₀.le).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hB hBK (by norm_num)
  have hCap : (cap j : ℝ) ≤ K * l^(3/2 : ℝ) := calc
    _ ≤ B^(3/2 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ (K₀ * l)^(3/2 : ℝ) := Real.rpow_le_rpow hB.le hBK (by norm_num)
    _ = K₀^(3/2 : ℝ) * l^(3/2 : ℝ) := Real.mul_rpow hK₀.le hl₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨g, hg, hOverlap⟩ := hCover j (dilate l f) (dilate_valid hl₀ hf) hfC
    (hMenuMargin.trans hfNorm)
  let z : ↥(E j) := ⟨g, hg⟩
  refine ⟨P j z, mem_range_self _, ?_⟩
  intro u
  change ‖u - (u - newton_hit_occupation_cut completedSectors (mode j z)
    (hmValid j z) (hmOrtho j z) (cap j) u)‖ ≤ _
  rw [sub_sub_cancel]
  exact hSuppress hB (hBK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl₀.le))
    (hBand j) (fun _ hk => hk.1) (mode j z) (hmValid j z) (hmOrtho j z)
    (fun _ => (hE j g hg).2.2) 0 hf (hWeylMargin.trans hOverlap) hCap

end QG.Scalar.Dynamics.Radiation
