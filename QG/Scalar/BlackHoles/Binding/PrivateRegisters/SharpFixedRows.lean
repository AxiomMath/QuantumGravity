import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.HighRowLeakage

/-! The sharp stationary ceiling on the actual fixed compression, given the summable graph
defects of its physical row analyses (Volume V). -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition ContinuousLinearMap
open scoped Topology Classical InnerProductSpace ENNReal
open QG.Canonical.BindingRanges

namespace QG.Scalar.Binding

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {f : Factors x} {M : Body.Assignment f p}

private theorem compressed_fixed_sum_norm_le (C : Compression M) (K : Op x.H)
    (contract : ∀ v, ‖K v‖ ≤ ‖v‖) {s : Set ℕ} (v : x.H.E)
    (zeroOff : ∀ i ∉ s, K (C.fixed i v) = 0)
    (w : lp (fun _ : s => x.H.E) 2) (coord : ∀ i : s, w i = C.fixed i v) :
    ‖K (M.fixed v)‖ ≤ ‖w‖ := by
  let V (i : s) := (C.fixed i).range
  have hV : Pairwise (fun i j : s => V i ⟂ V j) := by
    intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨a, rfl⟩ _ ⟨d, rfl⟩
    change ⟪C.fixed i a, C.fixed j d⟫_ℂ = 0
    rw [← (C.fixed i).adjoint_inner_right, show (C.fixed i).adjoint = C.fixed i from
      (C.fixedProjection i).1]
    change ⟪a, (C.fixed i * C.fixed j) d⟫_ℂ = 0
    rw [C.fixedApart (fun h => hij (Subtype.ext h)), zero_apply, inner_zero_right]
  let W : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise hV
  let z : lp (fun i => V i) 2 :=
    ⟨fun i => ⟨w i, ⟨v, (coord i).symm⟩⟩,
      memℓp_gen ((lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w).summable)⟩
  have hz : ‖z‖ = ‖w‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    rfl
  have hsupp : Function.support (fun i => K (C.fixed i v)) ⊆ s :=
    fun i hi => by by_contra hn; exact hi (zeroOff i hn)
  have hsum : HasSum (fun i : s => K (C.fixed i v)) (K (M.fixed v)) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr ((C.fixedSum v).mapL K)
  have hs : HasSum (fun i : s => K (C.fixed i v)) (K (W.linearIsometry z)) := by
    exact ((W.hasSum_linearIsometry z).mapL K).congr_fun (fun i => congrArg K (coord i).symm)
  rw [hsum.unique hs]
  exact (contract _).trans_eq ((W.linearIsometry.norm_map z).trans hz)

theorem fixed_energy_over_mass (c : Constants) {n : ℕ} (w : Shell n) :
    (freeTotal c.hbar w).1 / c.mass = Body.energy c w := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hL : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have he : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [← vacancyChargeCoordinates_totals c w]
  change (c.hbar / c.length) * Body.energy c w / c.mass = Body.energy c w
  rw [← he, mul_div_cancel_right₀ _ hL.ne', mul_comm c.mass, mul_div_cancel_right₀ _ hm.ne']

private theorem section_energy_sharp_scale {r E η : ℝ} (hr : 0 ≤ r)
    (hE : 0 ≤ E) (hη : 0 ≤ η) (hard : Bool)
    (h : E ≤ (1 + η) * (Body.kappa p hard)^(-8/3:ℝ) * r^(5/3:ℝ)) :
    p.κ ^ (8/5:ℝ) * E^(3/5:ℝ) ≤ (1 + η) * r := by
  have hκ : 0 < p.κ := p.price.1
  have hκh : p.κ ≤ Body.kappa p hard := by
    cases hard
    · simp [Body.kappa]
    · rw [Body.kappa, ite_eq_left rfl]
      exact le_mul_of_one_le_right hκ.le (Real.one_le_rpow p.volume.1.1 (by norm_num))
  have hκpow := Real.rpow_le_rpow_of_nonpos hκ hκh (by norm_num : (-8/3:ℝ) ≤ 0)
  have hb : E ≤ (1 + η) * p.κ^(-8/3:ℝ) * r^(5/3:ℝ) :=
    h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκpow (by positivity)) (Real.rpow_nonneg hr _))
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE hb (by norm_num))
    (Real.rpow_nonneg hκ.le _)).trans ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr _),
    Real.mul_rpow (by positivity : 0 ≤ 1 + η) (Real.rpow_nonneg hκ.le _),
    ← Real.rpow_mul hκ.le, ← Real.rpow_mul hr,
    show (-8/3:ℝ) * (3/5:ℝ) = -(8/5:ℝ) by norm_num,
    show (5/3:ℝ) * (3/5:ℝ) = 1 by norm_num, Real.rpow_one]
  calc
    _ = (p.κ ^ (8/5:ℝ) * p.κ ^ (-(8/5):ℝ)) * ((1 + η)^(3/5:ℝ) * r) := by ring
    _ = (1 + η)^(3/5:ℝ) * r := by
      rw [← Real.rpow_add hκ, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + η by linarith) (by norm_num : (3/5:ℝ) ≤ 1)) hr

private theorem fixedRow_kineticProjection_zero (C : Compression M) {m : ℕ} {S : Set ℝ}
    (hS : MeasurableSet S)
    (hs : ∀ {n : ℕ} {copy hard : Bool} {g : Space3 → Sector n} {w : Shell (n + 3)}
      {σ : Spins (n + 3)}, Body.sectionWave p x (scale m) copy hard univ g w σ ≠ 0 →
        (freeTotal c.hbar w).1 ∉ S) (v : x.H.E) :
    x.F.energy.P S (C.fixed m v) = 0 := by
  have hrow (copy : Bool) (w : x.H.E) : x.F.energy.P S (C.row m copy w) = 0 := by
    by_cases hm : M.first ≤ m
    · apply rowSpan_kineticProjection_zero p x hS (fun h => hs h)
      rw [← C.rowRange m hm copy]
      exact ⟨w, rfl⟩
    · rw [C.rowBeforeStart m (lt_of_not_ge hm) copy, zero_apply, map_zero]
  rw [C.fixed_eq]
  simp only [add_apply, sub_apply, mul_apply_eq_comp, map_add, map_sub, hrow, sub_self, add_zero]

theorem section_energy_finite_cap {m n : ℕ} (hm : 1 ≤ m) {copy hard : Bool}
    {U : Set ℝ} {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (hw : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) :
    Body.energy c w ≤ (scale m + 2) * (scale m)^5 := by
  obtain ⟨_, _, hrow, _⟩ := MarkerRows.sectionWave_witness p hw
  have hcount : (n : ℝ) + 3 ≤ (scale m)^5 := hrow.2.1
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
  have hscale : 1 ≤ scale m := one_le_pow₀ hm₁
  have hs : (1 : ℝ) ≤ (m : ℝ)^2 := one_le_pow₀ hm₁
  have hc : (1 : ℝ) ≤ (m : ℝ)^3 := one_le_pow₀ hm₁
  have hhead := (div_le_one (pow_pos hm₀ 2)).mpr hs
  have htail : 11 / (20 * (m : ℝ)^3) ≤ 11 / 20 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hc]
  have hleg (i : Fin (n + 3)) : frequency c (w i) ≤ scale m + 2 := by
    rcases (MarkerRows.sectionWave_support p hw).2 i with hmarker | hlo | hfill | hhard | hsecondary
    · have hhi := (marker_outer_window hm₀ copy hmarker).2
      linarith only [hhi, hhead, htail, hscale]
    · have hi : frequency c (w i) ≤ 1 :=
        hlo.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num))
      linarith only [hi, hscale]
    · have hi : frequency c (w i) ≤ 1 :=
        hfill.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num))
      linarith only [hi, hscale]
    · have hi : frequency c (w i) < scale m / 3 := hhard.2
      linarith only [hi, hscale]
    · have hh : Body.secondMarker (scale m) (frequency c (w i)) := hsecondary
      have hi := (abs_le.mp hh).2
      have hp := Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num : (-3/5 : ℝ) ≤ 0)
      linarith only [hi, hp, hscale]
  calc
    Body.energy c w ≤ ∑ _ : Fin (n + 3), (scale m + 2) := Finset.sum_le_sum fun i _ => hleg i
    _ = (scale m + 2) * ((n : ℝ) + 3) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_ofNat, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by linarith only [hscale])

/-- Only finitely many indices need the supplied pointwise upper support.
A global `SectionEnergyEnclosure p x C j` with `j ≤ M.first` would give
this upper support by taking `E m = 2 * C * (scale m)^(5/3)` and its
upper endpoint on each admitted row. -/
private theorem sharp_fixedAllRows_of_rowBound {ε : ℝ} (hε : 0 < ε)
    (C : Compression M) (B : Spectrum x.H) (D : ℕ → Op x.H)
    (defect : ∀ m v w, Graph B.operator v w →
      Graph M.compressed.operator (C.fixed m v) (C.fixed m w + D m v))
    (hD : Summable (fun m => ‖D m‖ ^ 2))
    (E : ℕ → ℝ)
    (upper : ∀ m ≥ M.first, ∀ {n : ℕ} {copy hard : Bool} {g : Space3 → Sector n}
      {w : Shell (n + 3)} {σ : Spins (n + 3)},
      Body.sectionWave p x (scale m) copy hard univ g w σ ≠ 0 → Body.energy c w ≤ E m) :
    Tendsto (fun u : ℝ =>
      ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
        M.fixed * B.P (Iic u)‖) atTop (𝓝 0) := by
  let η := min (1 : ℝ) (ε / 3)
  have hη₀ : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : 3 * η ≤ ε := by
    have := min_le_right (1 : ℝ) (ε / 3)
    linarith
  have hslack : (1 + η) * (1 + η) ≤ 1 + ε := by
    nlinarith only [hηε, mul_le_of_le_one_right hη₀.le hη₁]
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp (eventually_section_energy_le p x hη₀)
  let S (u : ℝ) := {d : ℝ | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u}
  let K (u : ℝ) := x.F.energy.P (S u)
  have hS (u : ℝ) : MeasurableSet (S u) := measurableSet_lt measurable_const (by fun_prop)
  let priceCap (m : ℕ) := p.κ^(8/5:ℝ) * (max 0 (E m))^(3/5:ℝ)
  let earlyCap := ∑ m ∈ Finset.range first, priceCap m
  have hpriceCap (m : ℕ) : 0 ≤ priceCap m :=
    mul_nonneg (Real.rpow_nonneg p.price.1.le _) (Real.rpow_nonneg (le_max_left _ _) _)
  have hlo (u : ℝ) (hu : 0 ≤ u) (hue : earlyCap ≤ u) (m : ℕ)
      (hm : scale m ≤ (1 + η) * u) (v : x.H.E) :
      K u (C.fixed m v) = 0 := by
    by_cases hstart : M.first ≤ m
    · apply fixedRow_kineticProjection_zero C (hS u) _ v
      intro n copy hard g w σ hw
      have hE : 0 ≤ Body.energy c w := Finset.sum_nonneg
        (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      intro hd
      change (1 + ε) * u < p.κ^(8/5:ℝ) * ((freeTotal c.hbar w).1/c.mass)^(3/5:ℝ) at hd
      rw [fixed_energy_over_mass] at hd
      apply (not_lt_of_ge ?_) hd
      by_cases hlate : first ≤ m
      · have hr : 0 ≤ scale m := by unfold scale; positivity
        have hcut := section_energy_sharp_scale hr hE hη₀.le hard (hfirst m hlate hw)
        have hh := hcut.trans (mul_le_mul_of_nonneg_left hm (by positivity))
        rw [← mul_assoc] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right hslack hu)
      · have hcap : priceCap m ≤ earlyCap :=
          Finset.single_le_sum (fun j _ => hpriceCap j)
            (Finset.mem_range.mpr (lt_of_not_ge hlate))
        have hprice : p.κ^(8/5:ℝ) * (Body.energy c w)^(3/5:ℝ) ≤ priceCap m :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hE ((upper m hstart hw).trans (le_max_right _ _)) (by norm_num))
            (Real.rpow_nonneg p.price.1.le _)
        exact (hprice.trans (hcap.trans hue)).trans
          (le_mul_of_one_le_left hu (by linarith))
    · rw [C.fixed_eq, C.rowBeforeStart _ (lt_of_not_ge hstart) false,
        C.rowBeforeStart _ (lt_of_not_ge hstart) true]
      simp
  obtain ⟨hrate, hhigh⟩ := high_row_leakage_sharp (K := fun _ => x.H) B
    (fun _ => M.compressed) C.fixed D defect
    (fun m v => congrArg (fun T : Op x.H => T v) (compression_fixed_lower_cut C m)) hD hη₀
  have hlim := hrate.sqrt
  simp only [Real.sqrt_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop earlyCap, hhigh]
    with u hu hue hhigh
  obtain ⟨L, hL, hbound⟩ := hhigh
  have hrate₀ := (sq_nonneg ‖L‖).trans hbound
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => ?_)
  have hLnorm : ‖L‖ ≤ Real.sqrt ((∑' m, ‖D m‖ ^ 2) / ((η / 2) * u) ^ 2) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt hrate₀]
  have hsum := compressed_fixed_sum_norm_le C (K u)
    (fun w => (fromSpectral x.F.energy).toEvents.contract (hS u) w) (B.P (Iic u) v)
    (fun m hm => hlo u hu hue m (le_of_not_gt hm) _) (L v) (hL v)
  exact hsum.trans ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLnorm (norm_nonneg v)))

/-- The fixed compression obeys the sharp kinetic ceiling for every
positive slack on one physical assignment. The normalized generator
`B` is compared with the actual ordinary kinetic cutoff. -/
theorem sharp_fixedAllRows {ε : ℝ} (hε : 0 < ε)
    (C : Compression M) (B : Spectrum x.H) (D : ℕ → Op x.H)
    (defect : ∀ m v w, Graph B.operator v w →
      Graph M.compressed.operator (C.fixed m v) (C.fixed m w + D m v))
    (hD : Summable (fun m => ‖D m‖ ^ 2)) :
    Tendsto (fun u : ℝ =>
      ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
        M.fixed * B.P (Iic u)‖) atTop (𝓝 0) :=
  sharp_fixedAllRows_of_rowBound hε C B D defect hD
    (fun m => (scale m + 2) * (scale m)^5)
    (fun m hm _ _ _ _ _ _ hw => section_energy_finite_cap (m := m) (M.large.le.trans hm) hw)

/-- Physical version of the fixed-row limit when the normalized generator
has the indicated transported spectral cut. -/
theorem sharp_fixedAllRows_physical {ε : ℝ} (hε : 0 < ε)
    (C : Compression M) (B : Spectrum x.H) (D : ℕ → Op x.H)
    (hcut : ∀ u : ℝ, B.P (Iic u) = pullOp x.J (x.D.energy.P (Iic (c.mass*u))))
    (defect : ∀ m v w, Graph B.operator v w →
      Graph M.compressed.operator (C.fixed m v) (C.fixed m w + D m v))
    (hD : Summable (fun m => ‖D m‖ ^ 2)) :
    Tendsto (fun u : ℝ =>
      ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
        M.fixed * pullOp x.J (x.D.energy.P (Iic (c.mass*u)))‖) atTop (𝓝 0) := by
  simpa only [hcut] using sharp_fixedAllRows hε C B D defect hD

/-- Compatibility with the fixed-row interface taking an assignment floor. -/
theorem sharp_fixedRows {ε : ℝ} (hε : 0 < ε) :
    ∃ first : ℕ, ∀ {M : Body.Assignment f p}, first ≤ M.first →
      ∀ (C : Compression M) (B : Spectrum x.H) (D : ℕ → Op x.H),
        (∀ m v w, Graph B.operator v w →
          Graph M.compressed.operator (C.fixed m v) (C.fixed m w + D m v)) →
        Summable (fun m => ‖D m‖ ^ 2) →
        Tendsto (fun u : ℝ =>
          ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
            M.fixed * B.P (Iic u)‖) atTop (𝓝 0) := by
  exact ⟨0, fun _ C B D defect hD => sharp_fixedAllRows hε C B D defect hD⟩

/-- Physical version of the fixed-row limit when the normalized generator
has the indicated transported spectral cut. -/
theorem sharp_fixedRows_physical {ε : ℝ} (hε : 0 < ε) :
    ∃ first : ℕ, ∀ {M : Body.Assignment f p}, first ≤ M.first →
      ∀ (C : Compression M) (B : Spectrum x.H) (D : ℕ → Op x.H),
        (∀ u : ℝ, B.P (Iic u) = pullOp x.J (x.D.energy.P (Iic (c.mass*u)))) →
        (∀ m v w, Graph B.operator v w →
          Graph M.compressed.operator (C.fixed m v) (C.fixed m w + D m v)) →
        Summable (fun m => ‖D m‖ ^ 2) →
        Tendsto (fun u : ℝ =>
          ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
            M.fixed * pullOp x.J (x.D.energy.P (Iic (c.mass*u)))‖) atTop (𝓝 0) := by
  exact ⟨0, fun _ C B D hcut defect hD => sharp_fixedAllRows_physical hε C B D hcut defect hD⟩

end QG.Scalar.Binding
