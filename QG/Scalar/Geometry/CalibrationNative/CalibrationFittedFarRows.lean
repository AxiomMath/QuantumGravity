import QG.Scalar.Geometry.CalibrationNative.CorrectedShiftedSquareRows

/-! The two outer free windows make the far part of the fitted series rapid
in each ordinary graph on a column with centered free moments. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral
open ScalarModel.BH hiding Windows
open Canonical.BH (Windows)
open QG.Scalar.Fields
open private chiBB fit_norm_le scale_pos mass_pos from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private chi_high wide_high from QG.Scalar.Geometry.CalibrationNative.CorrectedOperatorSeries
open private schedule_sq_partial from QG.Scalar.Fields.Occupation.LocalizerSum
open private bounded_real_adj from QG.Scalar.Geometry.CalibrationNative.CorrectedWeightedSeries
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

private theorem fittedFarRow_gap
    {a A u v R b r e : ℝ} (ha : 0 < a) (hu : 0 < u) (hR : 0 < R) (hr : 0 < r)
    (hlo : a*r ≤ e) (hhi : e ≤ A*r) (hb : b ∈ Icc (u*R) (v*R))
    (hFar : (r ≤ R ∧ A*r ≤ u*R/2) ∨ (R ≤ r ∧ v*R ≤ a*r/2)) :
    (min a u / 2)*R ≤ |e-b| ∧ (min a u / 2)*r ≤ |e-b| := by
  have hmin : 0 ≤ min a u / 2 := by positivity
  rcases hFar with ⟨hrR, hAr⟩ | ⟨hRr, har⟩
  · have h : (min a u / 2)*R ≤ b-e := by
      have hh := mul_le_mul_of_nonneg_right (min_le_right a u) hR.le
      linarith [hb.1]
    have habs := h.trans (show b-e ≤ |e-b| by linarith [neg_le_abs (e-b)])
    exact ⟨habs, (mul_le_mul_of_nonneg_left hrR hmin).trans habs⟩
  · have h : (min a u / 2)*r ≤ e-b := by
      have hh := mul_le_mul_of_nonneg_right (min_le_left a u) hr.le
      linarith [hb.2]
    have habs := h.trans (le_abs_self _)
    exact ⟨(mul_le_mul_of_nonneg_left hRr hmin).trans habs, habs⟩

private theorem fittedFarSandwich_graph {H : Hilbert} (E : Spectrum H)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) {A K κ R r b : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hκ : 0 < κ) (hR : 0 < R) (hr : 1 ≤ r)
    (hfK : ∀ e, ‖f e‖ ≤ K)
    (hBand : ∀ e, f e ≠ 0 → 0 ≤ e ∧ e ≤ A*r)
    (hGap : ∀ e, f e ≠ 0 → κ*R ≤ |e-b| ∧ κ*r ≤ |e-b|)
    (D : Op H) (q n : ℕ) {v z : H.E}
    (hz : Graph (E.mult fun e => ((e - b : ℝ) : ℂ)^(n+q+2)) v z) :
    E.graphBound q (r • E.bounded f (D (E.bounded f v)))
      ((1+A)^q * K^2 * ‖D‖ * κ⁻¹^(n+q+2) * (R^n)⁻¹ * r⁻¹ * ‖z‖) := by
  let g (e : ℝ) : ℂ := (e-b : ℝ)
  let P := K * ((κ*R)^n * (κ*r)^(q+2))⁻¹
  let w := D (E.bounded f v)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hg : Measurable g := by dsimp [g]; fun_prop
  obtain ⟨a, ha, haN⟩ := graphOfDomination hf.1 (hg.pow_const _) hz
    (show 0 ≤ P by dsimp [P]; positivity) (ae_of_all _ fun e => by
      by_cases he : f e = 0
      · simp [he]
        positivity [show 0 ≤ P by dsimp [P]; positivity]
      · obtain ⟨h₁,h₂⟩ := hGap e he
        have hp : (κ*R)^n * (κ*r)^(q+2) ≤ |e-b|^(n+q+2) := by
          rw [show (|e-b|)^(n+q+2) = (|e-b|)^n * (|e-b|)^(q+2) by rw [← pow_add, Nat.add_assoc]]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
            (by positivity) (by positivity)
        have hPos : 0 < (κ*R)^n * (κ*r)^(q+2) := by positivity
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, g]
        calc
          _ ≤ K := hfK e
          _ = P * ((κ*R)^n * (κ*r)^(q+2)) := by dsimp [P]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by dsimp [P]; positivity))
  have hIn : ‖E.bounded f v‖ ≤ P * ‖z‖ := by
    rwa [graphUnique (graphBounded E hf v) ha]
  obtain ⟨u, hu, huN⟩ := graphOfDomination ((powerMeas q).mul hf.1) measurable_const
    (graphOne E w) (show 0 ≤ ((1+A)*r)^q * K by positivity) (ae_of_all _ fun e => by
      by_cases he : f e = 0
      · simp [he]
        positivity
      · obtain ⟨he₀, he₁⟩ := hBand e he
        have hBase : 1+e ≤ (1+A)*r := by rw [add_mul, one_mul]; linarith
        change ‖powerSymbol q e * f e‖ ≤ ((1+A)*r)^q * K * ‖(1 : ℂ)‖
        simp only [norm_mul, norm_one, mul_one, powerSymbol, Real.rpow_natCast,
          Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1+e) _)]
        exact mul_le_mul (pow_le_pow_left₀ (by linarith) hBase _) (hfK e)
          (norm_nonneg _) (by positivity))
  have hOut := (graphProduct hf.1 (powerMeas q) (graphBounded E hf w)).mpr hu
  refine ⟨r • u, ?_, ?_⟩
  · simpa only [Complex.coe_smul] using
      (graphMem.mpr ((E.power q).graph.smul_mem (r : ℂ) (graphMem.mp hOut)))
  · rw [norm_smul, Real.norm_of_nonneg hr'.le]
    calc
      _ ≤ r * (((1+A)*r)^q * K * (‖D‖ * (P * ‖z‖))) := by
        refine mul_le_mul_of_nonneg_left (huN.trans ?_) hr'.le
        exact mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hIn (norm_nonneg _))) (by positivity)
      _ = _ := by
        dsimp [P]
        rw [mul_pow (1+A), mul_pow κ R, mul_pow κ r,
          show n+q+2 = n+(q+2) by omega, pow_add κ⁻¹, pow_add r q 2]
        simp only [mul_inv, inv_pow]
        field_simp

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {cut : Guard.Cut x s J}

/-- All fitted-minus-scalar rows whose free-energy windows miss the enlarged
center interval have one summable graph bound. The center and the radius
have the same physical energy units. -/
theorem fittedFreeFarRows_graph (h : Windows cut) {u v : ℝ}
    (hu : 0 < u) (q n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {R b : ℝ} (_hR : 0 < R) (_hb : b ∈ Icc (u*R) (v*R))
      {y z : x.H.E},
      Graph (x.F.energy.mult fun e => ((e-b : ℝ) : ℂ)^(n+q+2)) y z →
      let Far := fun j : ℕ => (r j ≤ R ∧ (4*c.mass)*r j ≤ u*R/2) ∨
        (R ≤ r j ∧ v*R ≤ (c.mass/4)*r j/2)
      x.F.energy.graphBound q (∑' j, if Far j then correctedOperatorRow h j y else 0)
        (K * (R^n)⁻¹ * ‖z‖) := by
  classical
  let a := c.mass/4
  let A := 4*c.mass
  let κ := min a u / 2
  let W := wideWindowSupNorm h
  let C := correctionRatioSup h
  let K₁ := (1+A)^q * 512 * κ⁻¹^(n+q+2)
  let K₂ := (1+A)^q * W^2 * C * κ⁻¹^(n+q+2)
  have ha : 0 < a := by dsimp [a]; positivity [mass_pos c]
  have hA : 0 ≤ A := by dsimp [A]; positivity [mass_pos c]
  have hκ : 0 < κ := div_pos (lt_min ha hu) (by norm_num)
  have hW : 0 ≤ W := (abs_nonneg _).trans (wideWindow_le_supNorm h 0)
  have hC : 0 ≤ C := (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans
    (correctionRatio_le_sup h (j := s.floor) le_rfl)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨2*(K₁+K₂), by positivity, ?_⟩
  intro R b hR hb y z hz
  dsimp only
  let Far := fun j : ℕ => (r j ≤ R ∧ A*r j ≤ u*R/2) ∨
    (R ≤ r j ∧ v*R ≤ a*r j/2)
  let row := fun j => if Far j then correctedOperatorRow h j y else 0
  have hrows (j : ℕ) : x.F.energy.graphBound q (row j)
      ((K₁+K₂) * (R^n)⁻¹ * (r j)⁻¹ * ‖z‖) := by
    by_cases hf : Far j
    · by_cases hj : s.floor ≤ j
      · let f (e : ℝ) : ℂ := s.χ j (e/c.mass)
        let g (e : ℝ) : ℂ := h.ξ ((e/c.mass)/r j)
        let D := (h.fit j).bounded (fun t => (h.clip j t : ℂ))
        let E := ((r j)^2)⁻¹ • h.correction j
        have hr := scale_pos j
        have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
        have hFit : ‖D‖ ≤ 512 := fit_norm_le h j hj
        have hCorr : ‖E‖ ≤ C := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
            ← div_eq_inv_mul]
          exact correctionRatio_le_sup h hj
        have hF (e : ℝ) : ‖f e‖ ≤ 1 := by
          have hp := schedule_sq_partial s {j} (e/c.mass)
          rw [Finset.sum_singleton] at hp
          simpa only [f, Complex.norm_real, Real.norm_eq_abs, Finset.sum_singleton] using
            (sq_le_sq₀ (abs_nonneg (s.χ j (e/c.mass))) zero_le_one).mp
              (by rw [sq_abs, one_pow]; linarith [sq_nonneg (s.lowχ (e/c.mass))])
        have hG (e : ℝ) : ‖g e‖ ≤ W := by
          simpa only [g, Complex.norm_real, Real.norm_eq_abs] using wideWindow_le_supNorm h _
        have hFband (e : ℝ) (he : f e ≠ 0) : a*r j ≤ e ∧ e ≤ A*r j := by
          have hlo := chi_high (s := s) he
          have hhi := ((s.support j).2.1 (subset_closure (Complex.ofReal_ne_zero.mp he))).2
          exact ⟨by dsimp [a]; linarith, by dsimp [A]; linarith [(div_le_iff₀ (mass_pos c)).mp hhi]⟩
        have hGband (e : ℝ) (he : g e ≠ 0) : a*r j ≤ e ∧ e ≤ A*r j := by
          have hlo := wide_high h he
          have hhi := (h.wide.2.1 (subset_closure (Complex.ofReal_ne_zero.mp he))).2
          have hh := (div_lt_iff₀ (mass_pos c)).mp ((div_lt_iff₀ hr).mp hhi)
          exact ⟨by dsimp [a]; linarith, by dsimp [A]; linarith⟩
        have hBand (t : ℝ) (ht : a*r j ≤ t ∧ t ≤ A*r j) : 0 ≤ t ∧ t ≤ A*r j :=
          ⟨(mul_nonneg ha.le hr.le).trans ht.1, ht.2⟩
        have hGap (t : ℝ) (ht : a*r j ≤ t ∧ t ≤ A*r j) :=
          fittedFarRow_gap ha hu hR hr ht.1 ht.2 hb hf
        obtain ⟨p,hp,hpN⟩ := fittedFarSandwich_graph x.F.energy (chiBB c s j)
          hA zero_le_one hκ hR hr₁ hF (fun t ht => hBand t (hFband t ht))
          (fun t ht => hGap t (hFband t ht)) D q n hz
        obtain ⟨k,hk,hkN⟩ := fittedFarSandwich_graph x.F.energy (wideWindow_borel h j)
          hA hW hκ hR hr₁ hG (fun t ht => hBand t (hGband t ht))
          (fun t ht => hGap t (hGband t ht)) E q n hz
        have hAdjF : (x.F.energy.bounded f).adjoint = x.F.energy.bounded f :=
          bounded_real_adj x.F.energy f (chiBB c s j) (by intro e; simp [f])
        have hAdjG : (x.F.energy.bounded g).adjoint = x.F.energy.bounded g :=
          bounded_real_adj x.F.energy g (wideWindow_borel h j) (by intro e; simp [g])
        have hCoeff : r j * ((r j)^2)⁻¹ = (r j)⁻¹ := by field_simp [hr.ne']
        refine ⟨p-k, ?_, ?_⟩
        · simp only [row, ite_eq_left hf, correctedOperatorRow, correctedFittedOperator,
            correctedScalarOperator, ite_eq_left hj, smul_apply, sub_apply, mul_apply_eq_comp]
          change Graph (x.F.energy.power q)
            (r j • (x.F.energy.bounded f).adjoint (D (x.F.energy.bounded f y)) -
              (r j)⁻¹ • (x.F.energy.bounded g).adjoint (h.correction j (x.F.energy.bounded g y))) _
          rw [hAdjF, hAdjG]
          simpa only [E, smul_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul, hCoeff]
            using graphSub hp hk
        · have hPN : ‖p‖ ≤ K₁ * (R^n)⁻¹ * (r j)⁻¹ * ‖z‖ := by
            apply hpN.trans
            dsimp [K₁]
            rw [one_pow, mul_one]
            gcongr
          have hKN : ‖k‖ ≤ K₂ * (R^n)⁻¹ * (r j)⁻¹ * ‖z‖ := by
            apply hkN.trans
            dsimp [K₂]
            gcongr
          exact (norm_sub_le _ _).trans ((add_le_add hPN hKN).trans_eq (by ring))
      · refine ⟨0, ?_, by rw [norm_zero]; positivity [scale_pos j]⟩
        simp only [row, ite_eq_left hf, correctedOperatorRow, correctedFittedOperator,
          correctedScalarOperator, ite_eq_right hj, sub_self, zero_apply]
        exact graphMem.mpr ((x.F.energy.power q).graph.zero_mem)
    · refine ⟨0, ?_, by rw [norm_zero]; positivity [scale_pos j]⟩
      rw [show row j = 0 by simp [row, hf]]
      exact graphMem.mpr ((x.F.energy.power q).graph.zero_mem)
  choose k hk hkN using hrows
  have hInv (j : ℕ) : (r j)⁻¹ = (1/2 : ℝ)^j := by
    rw [show r j = (2 : ℝ)^j by rfl, ← inv_pow]
    norm_num
  have hGeom := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  let M := (K₁+K₂) * (R^n)⁻¹ * ‖z‖
  have hPrice (j : ℕ) : ‖k j‖ ≤ M * (1/2 : ℝ)^j :=
    (hkN j).trans_eq (by rw [hInv]; dsimp [M]; ring)
  have hkS : Summable (fun j => ‖k j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPrice (hGeom.mul_left _)
  have hrowS : Summable row :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
      powerExpansive (freeOrbit x.F c.quantum).positive (by positivity : (0:ℝ) ≤ q) (hk j)) hkS).of_norm
  refine ⟨∑' j, k j, rareReturn_graph_tsum (powerClosed _ _) hrowS hkS.of_norm hk, ?_⟩
  refine (norm_tsum_le_tsum_norm hkS).trans ((hkS.tsum_le_tsum hPrice (hGeom.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp [M]
  ring

end QG.Scalar.Geometry
