import QG.Scalar.Scattering.Clustering.FastCubicScale
import QG.Scalar.Scattering.LateTime.Angles.LateLabJet

/-! Uniform first-order bounds for the physical cubic vertex on the splitting plane. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields

private def lateGapPlane_map : (Space3 × Space3) →L[ℝ] WickVertexMomenta :=
  (fst ℝ Space3 Space3).prod
    ((snd ℝ Space3 Space3).prod (fst ℝ Space3 Space3 + snd ℝ Space3 Space3))

/-- A single constant controls the value and first derivative of every physical
vertex component when all three plane momenta have norms in `[δ, 2]`. -/
theorem late_gap_plane (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p : Space3 × Space3,
      (∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) → ∀ x y d : Component,
        LateLabJet (fun q => relativeEntry_wickShell_physicalVertex c x y d (wickVertexPlane q))
          p (C / δ ^ 4) := by
  classical
  choose A hA hjet using fun s : Component × Component × Component =>
    relativeEntry_wickShell_physicalVertexJet_bound c s.1 s.2.1 s.2.2 1
  let K := ∑ s, A s
  have hK : 0 ≤ K := Finset.sum_nonneg fun s _ => hA s
  let M := max 1 ‖lateGapPlane_map‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨128 * K * M, by positivity, ?_⟩
  intro δ hδ p hp x y d
  have h₁ : ‖p.1‖ ∈ Icc δ 2 := hp 0
  have h₂ : ‖p.2‖ ∈ Icc δ 2 := hp 1
  have h₃ : ‖p.1 + p.2‖ ∈ Icc δ 2 := by
    have h := hp 2
    change ‖-p.1 - p.2‖ ∈ Icc δ 2 at h
    rwa [← neg_add', norm_neg] at h
  let r := relativeEntry_wickShellShellRadius (wickVertexPlane p)
  have hr₁ : δ ≤ r := by
    change δ ≤ Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + ‖p.1 + p.2‖ ^ 2)
    apply Real.le_sqrt_of_sq_le
    linarith only [pow_le_pow_left₀ hδ.1.le h₁.1 2, sq_nonneg ‖p.2‖,
      sq_nonneg ‖p.1 + p.2‖]
  have hr₂ : r ≤ 4 := by
    change Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + ‖p.1 + p.2‖ ^ 2) ≤ 4
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁.2 2,
      pow_le_pow_left₀ (norm_nonneg _) h₂.2 2, pow_le_pow_left₀ (norm_nonneg _) h₃.2 2]
  have hr₀ : 0 < r := hδ.1.trans_le hr₁
  -- Fix the dilation at the base point before taking the plane derivative.
  let a := r⁻¹
  have ha : 0 < a := inv_pos.mpr hr₀
  have ha₁ : 1 / 4 ≤ a := by
    simpa only [one_div] using inv_anti₀ hr₀ hr₂
  have ha₂ : a ≤ δ⁻¹ := inv_anti₀ hδ.1 hr₁
  let L := a • lateGapPlane_map
  have hL (q : Space3 × Space3) : L q = a • wickVertexPlane q := rfl
  have hRad : relativeEntry_wickShellShellRadius (L p) = 1 := by
    rw [hL]
    simp only [relativeEntry_wickShellShellRadius, Prod.smul_fst, Prod.smul_snd,
      norm_smul, Real.norm_of_nonneg ha.le, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    change r⁻¹ * r = 1
    exact inv_mul_cancel₀ hr₀.ne'
  let ℓ := 4 / δ
  have hℓ : 1 ≤ ℓ := (le_div_iff₀ hδ.1).mpr (by linarith [hδ.2])
  have hLeg {v : Space3} (hv : δ ≤ ‖v‖) : 1 / ℓ ≤ ‖a • v‖ := by
    rw [show 1 / ℓ = δ / 4 by simp [ℓ]]
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc
      δ / 4 = (1 / 4) * δ := by ring
      _ ≤ a * ‖v‖ := mul_le_mul ha₁ hv hδ.1.le ha.le
  have hActive : WickShellActive ℓ (L p) := by
    refine ⟨?_, ?_⟩
    · change relativeEntry_wickShellShellRadius (L p) ∈ Icc (1 / 4 : ℝ) 1
      rw [hRad]
      exact ⟨by norm_num, le_rfl⟩
    · rw [hRad, hL]
      exact ⟨hLeg h₁.1, hLeg h₂.1, hLeg h₃.1⟩
  let V := relativeEntry_wickShell_physicalVertex c x y d
  have hAK : A (x, y, d) ≤ K := Finset.single_le_sum (fun s _ => hA s) (Finset.mem_univ _)
  obtain ⟨hV, hBounds⟩ := hjet (x, y, d) hℓ (L p) hActive
  have hJet : LateLabJet V (L p) (K * ℓ ^ 3) := by
    refine ⟨hV.of_le (by simp), ?_, ?_⟩
    · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact (hBounds 0 (by decide)).trans (mul_le_mul_of_nonneg_right hAK (by positivity))
    · rw [← norm_iteratedFDeriv_one]
      exact (hBounds 1 le_rfl).trans (mul_le_mul_of_nonneg_right hAK (by positivity))
  have hMotion : LateMotion L p (M / δ) := by
    refine (LateMotion.linear L p).mono ?_
    calc
      ‖L‖ = a * ‖lateGapPlane_map‖ := by
        rw [show L = a • lateGapPlane_map from rfl, norm_smul, Real.norm_of_nonneg ha.le]
      _ ≤ δ⁻¹ * M := mul_le_mul ha₂ (le_max_right _ _) (norm_nonneg _) (inv_nonneg.mpr hδ.1.le)
      _ = M / δ := by rw [div_eq_mul_inv, mul_comm]
  have hPrice : 1 ≤ M / δ := (le_div_iff₀ hδ.1).mpr
    (by simpa only [one_mul] using hδ.2.trans hM)
  have hPull := LateLabJet.comp hMotion hJet hPrice
  have hRoot : 1 / 2 ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by linarith)
  let b : ℂ := (Real.sqrt a : ℂ)⁻¹
  have hb : ‖b‖ ≤ 2 := by
    rw [show b = (Real.sqrt a : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg a)]
    simpa only [one_div, inv_inv] using
      inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hRoot
  have hScaled : LateLabJet (fun q => b * V (L q)) p (2 * (K * ℓ ^ 3 * (M / δ))) := by
    refine ⟨contDiffAt_const.mul hPull.1, ?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul hb hPull.2.1 (norm_nonneg _) (by norm_num)
    · rw [fderiv_const_mul (hPull.1.differentiableAt one_ne_zero), norm_smul]
      exact mul_le_mul hb hPull.2.2 (norm_nonneg _) (by norm_num)
  have he : (fun q => b * V (L q)) = fun q => V (wickVertexPlane q) := by
    funext q
    rw [hL, show a • wickVertexPlane q = wickVertexPlane (a • q) by
      simp only [wickVertexPlane, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add]]
    dsimp only [V, b]
    rw [fastCubic_scale c ha, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'), one_mul]
  rw [he] at hScaled
  exact hScaled.mono (le_of_eq (by dsimp only [ℓ]; ring))

end QG.Scalar.Scattering
