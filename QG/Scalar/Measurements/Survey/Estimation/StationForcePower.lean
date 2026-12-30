import QG.Scalar.Measurements.Survey.Estimation.StationForceCount
import QG.Scalar.Measurements.Survey.Estimation.StationForceLow
import QG.Scalar.Measurements.Survey.Estimation.StationForceShift

/-! The centered occupation has weak powers on displaced finite free grades. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Scattering QG.Canonical.StationFlags
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Recognition

private theorem forcePowerStep (n : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (V : Unitary x.H x.H) (g : AxisIndex ι → Amp) (f : Amp), Amplitude f →
    (∀ j, Amplitude (g j)) → (∀ j, normAmp (g j) ≤ A) →
    (∀ j (t : ℝ) v, w.W (t • axis T j) (V v) = V (x.F.D (t • g j) v)) →
    let m := fun j => 2 * (pairAmp f (g j)).im
    let μ := (1/2:ℝ) * ∑ j, (m j)^2
    let W := fun v => V (F.displacement f v)
    ∀ v ∈ orderedLow F n, ∃ s : x.H.E,
      s ∈ orderedLow F (n+2) ∧
      (∀ a b, ⟪T.V a b,W s⟫_ℂ =
        (((∑ i, (a i:ℝ))-μ:ℝ):ℂ) * ⟪T.V a b,W v⟫_ℂ) ∧
      ‖s‖ ≤ C * (∑ j, (1+|m j|)) * ‖v‖ := by
  obtain ⟨C₀, hC₀, low₀⟩ := stationForceLow n
  obtain ⟨C₁, hC₁, low₁⟩ := stationForceLow (n+1)
  let B₀ := C₀ * A
  let B₁ := C₁ * A
  have hB₀ : 0 ≤ B₀ := mul_nonneg hC₀ hA
  have hB₁ : 0 ≤ B₁ := mul_nonneg hC₁ hA
  let D := (1/2 : ℝ) * (B₁ * B₀) + 1/4
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let C := D + B₀
  refine ⟨C, add_nonneg hD hB₀, ?_⟩
  intro c x w ι _ T F hF V g f hf hg hnorm hV m μ W v hv
  have hStone (j : AxisIndex ι) : Stone (w.freeΦ (g j))
      (fun t : ℝ => F.displacement (t • g j)) := by
    have h := w.ordinary (g j) (hg j)
    rw [hF] at h
    exact h
  choose y hy hyLow hyNorm using fun j => low₀ F (hg j) (hStone j) v hv
  choose z hz hzLow hzNorm using fun j => low₁ F (hg j) (hStone j) (y j) (hyLow j)
  have hY (j : AxisIndex ι) : ‖y j‖ ≤ B₀ * ‖v‖ :=
    (hyNorm j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnorm j) hC₀) (norm_nonneg _))
  have hZ (j : AxisIndex ι) : ‖z j‖ ≤ (B₁ * B₀) * ‖v‖ := calc
    _ ≤ B₁ * ‖y j‖ := (hzNorm j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnorm j) hC₁) (norm_nonneg _))
    _ ≤ B₁ * (B₀ * ‖v‖) := mul_le_mul_of_nonneg_left (hY j) hB₁
    _ = _ := (mul_assoc _ _ _).symm
  let q (j : AxisIndex ι) := (1/2:ℝ) • z j + m j • y j
  let s := ∑ j, (q j - (1/4:ℝ) • v)
  let U := unitaryOp ((F.displacement f).trans V)
  have hr (j : AxisIndex ι) : Amplitude (axis T j) := by
    rcases j with ⟨i, _ | _⟩
    · exact (T.skew.1 i).1
    · exact (T.skew.1 i).2
  have hFirst (j : AxisIndex ι) : Graph (w.Φ (axis T j)).operator (W v)
      (W (y j + m j • v)) :=
    stationForceShift F hF V (hg j) (hr j) hf (hV j) (hy j)
  have hSecond (j : AxisIndex ι) : Graph (w.Φ (axis T j)).operator (W (y j + m j • v))
      (W ((2:ℝ) • q j + (m j)^2 • v)) := by
    have ha : Graph (w.freeΦ (g j)).operator (y j + m j • v) (z j + m j • y j) := by
      apply graphMem.mpr
      simpa only [Prod.smul_mk, Prod.mk_add_mk, Complex.coe_smul] using
        (w.freeΦ (g j)).operator.graph.add_mem (graphMem.mp (hz j))
          ((w.freeΦ (g j)).operator.graph.smul_mem (m j : ℂ) (graphMem.mp (hy j)))
    have h := stationForceShift F hF V (hg j) (hr j) hf (hV j) ha
    change Graph (w.Φ (axis T j)).operator (W (y j + m j • v))
      (W (z j + m j • y j + m j • (y j + m j • v))) at h
    have he : (2:ℝ) • q j + (m j)^2 • v =
        z j + m j • y j + m j • (y j + m j • v) := by
      dsimp only [q]
      simp only [smul_add, smul_smul, pow_two, two_mul (m j), add_smul]
      norm_num
      abel
    rwa [he]
  have hCard : (∑ _ : AxisIndex ι, (1/4:ℝ)) = (1/2:ℝ) * (Fintype.card ι : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsEq : s = (∑ j, q j) - ((1/2:ℝ) * (Fintype.card ι : ℝ)) • v := by
    dsimp only [s]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hCard]
  have hCancel :
      (1/2:ℝ) • ((∑ j, W ((2:ℝ) • q j + (m j)^2 • v)) -
          (Fintype.card ι : ℝ) • W v) - μ • W v = W s := by
    change (1/2:ℝ) • ((∑ j, U ((2:ℝ) • q j + (m j)^2 • v)) -
        (Fintype.card ι : ℝ) • U v) - μ • U v = U s
    rw [← map_sum, ← U.map_smul_of_tower, ← map_sub, ← U.map_smul_of_tower,
      ← U.map_smul_of_tower, ← map_sub, hsEq]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, smul_sub, smul_add,
      smul_smul, smul_smul, smul_smul]
    dsimp only [μ]
    norm_num
    abel
  have hWeak (a : ι → ℕ) (b : T.rem.E) :
      ⟪T.V a b,W s⟫_ℂ = (((∑ i, (a i:ℝ))-μ:ℝ):ℂ) * ⟪T.V a b,W v⟫_ℂ := by
    have h := (stationForceCount T (fun _ _ => 0) (W v) _ _ hFirst hSecond μ).2 a b
    rw [hCancel] at h
    exact h
  have hLow : s ∈ orderedLow F (n+2) := by
    refine Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hzLow j))
      (Submodule.smul_mem _ _ (orderedLow_mono F (by omega : n+1 ≤ n+2) (hyLow j))))
      (Submodule.smul_mem _ _ (orderedLow_mono F (by omega : n ≤ n+2) hv))
  have hTerm (j : AxisIndex ι) : ‖q j - (1/4:ℝ) • v‖ ≤ C * (1 + |m j|) * ‖v‖ := calc
    _ ≤ ‖(1/2:ℝ) • z j‖ + ‖m j • y j‖ + ‖(1/4:ℝ) • v‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1/2:ℝ) * ((B₁ * B₀) * ‖v‖) + |m j| * (B₀ * ‖v‖) + (1/4:ℝ) * ‖v‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),
        abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hZ j) (by norm_num))
        (mul_le_mul_of_nonneg_left (hY j) (abs_nonneg _))) le_rfl
    _ = (D + B₀ * |m j|) * ‖v‖ := by dsimp only [D]; ring
    _ ≤ (C + C * |m j|) * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right
        (add_le_add (le_add_of_nonneg_right hB₀)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (abs_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  refine ⟨s, hLow, hWeak, ?_⟩
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hTerm j).trans_eq (by
    rw [← Finset.sum_mul, ← Finset.mul_sum]))

theorem stationForcePower (n k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (V : Unitary x.H x.H) (g : AxisIndex ι → Amp) (f : Amp), Amplitude f →
    (∀ j, Amplitude (g j)) → (∀ j, normAmp (g j) ≤ A) →
    (∀ j (t : ℝ) v, w.W (t • axis T j) (V v) = V (x.F.D (t • g j) v)) →
    let m := fun j => 2 * (pairAmp f (g j)).im
    let μ := (1/2:ℝ) * ∑ j, (m j)^2
    let W := fun v => V (F.displacement f v)
    ∀ v ∈ orderedLow F n, ∃ z : x.H.E,
      (∀ a b, ⟪T.V a b,z⟫_ℂ =
        ((((∑ i, (a i:ℝ))-μ)^k:ℝ):ℂ) * ⟪T.V a b,W v⟫_ℂ) ∧
      ‖z‖ ≤ C * (∑ j, (1+|m j|))^k * ‖v‖ := by
  induction k generalizing n with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro c x w ι _ T F hF V g f hf hg hnorm hV m μ W v hv
    refine ⟨W v, fun a b => by simp only [pow_zero, Complex.ofReal_one, one_mul], ?_⟩
    simp only [W, LinearIsometryEquiv.norm_map, pow_zero, one_mul, le_refl]
  | succ k ih =>
    obtain ⟨C₀, hC₀, hstep⟩ := forcePowerStep n A hA
    obtain ⟨C₁, hC₁, hpow⟩ := ih (n+2)
    refine ⟨C₁*C₀, mul_nonneg hC₁ hC₀, ?_⟩
    intro c x w ι _ T F hF V g f hf hg hnorm hV m μ W v hv
    obtain ⟨s, hsLow, hs, hsNorm⟩ := hstep T F hF V g f hf hg hnorm hV v hv
    obtain ⟨z, hz, hzNorm⟩ := hpow T F hF V g f hf hg hnorm hV s hsLow
    refine ⟨z, ?_, ?_⟩
    · intro a b
      have hs' : ⟪T.V a b,W s⟫_ℂ = (((∑ i, (a i:ℝ))-μ:ℝ):ℂ) * ⟪T.V a b,W v⟫_ℂ :=
        hs a b
      have hz' : ⟪T.V a b,z⟫_ℂ = ((((∑ i, (a i:ℝ))-μ)^k:ℝ):ℂ) * ⟪T.V a b,W s⟫_ℂ :=
        hz a b
      rw [hz', hs', ← mul_assoc, ← Complex.ofReal_mul, ← pow_succ]
    · let e := ∑ j, (1 + |m j|)
      have he : 0 ≤ e := Finset.sum_nonneg fun j _ => by positivity
      change ‖z‖ ≤ C₁ * C₀ * e^(k+1) * ‖v‖
      calc
        _ ≤ C₁ * e^k * ‖s‖ := hzNorm
        _ ≤ C₁ * e^k * (C₀ * e * ‖v‖) :=
          mul_le_mul_of_nonneg_left hsNorm (mul_nonneg hC₁ (pow_nonneg he _))
        _ = _ := by rw [pow_succ]; ring

end QG.Scalar.Measurements.Stations
