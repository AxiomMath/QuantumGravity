import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Boson.Free
import QG.Spectral.Compact

/-! Exact inverse-energy prices on the appended sector enclosure, and their
transfer under the homogeneous comparison in the physical exit coordinates. -/
noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- An a.e. lower bound on the native free shell energy gives exact support
for the free spectral law of the vector. -/
theorem freeEnergy_lower_support {v : x.H.E} {d : ℝ}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n v k σ ≠ 0 → d ≤ (freeTotal c.hbar k).1) :
    ∀ᵐ e ∂x.F.energy.law v, d ≤ e := by
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
  have he : x.F.energy.P (Ici d) v = v := by
    apply S.ext
    intro n
    rw [x.F.totalEnergy _ measurableSet_Ici]
    filter_upwards [x.F.particles (Prod.fst ⁻¹' Ici d) (measurable_fst measurableSet_Ici) n v, hv n] with k hk hkv
    change x.F.wave n (x.F.charge.P (Prod.fst ⁻¹' Ici d) v) k = x.F.wave n v k
    rw [hk]
    by_cases hd : d ≤ (freeTotal c.hbar k).1
    · exact ite_eq_left hd
    · rw [ite_eq_right (show freeTotal c.hbar k ∉ Prod.fst ⁻¹' Ici d from hd)]
      funext σ
      exact (not_not.mp (fun hn => hd (hkv σ hn))).symm
  rw [← he, projLaw x.F.energy measurableSet_Ici]
  exact ae_restrict_mem measurableSet_Ici

/-- The inverse power applied to a state supported above `d` costs at most
`(1+d)^(-p)` in the actual cut Hilbert space. -/
theorem inversePower_price_of_lower_support {H : Hilbert} (A : Spectrum H)
    {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) {v : H.E}
    (hv : ∀ᵐ e ∂A.law v, d ≤ e) : A.graphBound (-p) v ((1+d)^(-p) * ‖v‖) := by
  refine graphOfDomination (powerMeas (-p)) bbOne.1 (graphOne A v) (by positivity) ?_
  filter_upwards [hv] with e he
  have hd' : 0 < 1 + d := by linarith
  have he' : 0 < 1 + e := hd'.trans_le (add_le_add_right he 1)
  simpa only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he'.le _),
    Pi.one_apply, norm_one, mul_one] using
    Real.rpow_le_rpow_of_nonpos hd' (add_le_add_right he 1) (neg_nonpos.mpr hp)

/-- Transfer a negative-particle-energy power to the physical output.
The premise is the homogeneous positive-power comparison in the reverse
orientation. The general finite-loss graph control does not imply it. -/
theorem transfer_inversePower_price {H : Hilbert} (A B : Spectrum H)
    (hA : A.nonnegative) (hB : B.nonnegative) (U : Unitary H H) {p C D : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hCompare : ∀ v w, Graph (B.power p) v w → A.graphBound p (U.symm v) (C * ‖w‖))
    {v u : H.E} (hv : Graph (A.power (-p)) v u) (hD : ‖u‖ ≤ D) :
    B.graphBound (-p) (U v) (C * D) := by
  let g := inversePower B p (U v)
  have hgpos : Graph (B.power p) g (U v) := by
    have h := (inversePowerAt hB hp).1.graph (U v)
    simpa only [g, zero_smul, add_zero] using h
  have hg := (powerInverseGraph hB p _ _).mp hgpos
  refine ⟨g,hg,?_⟩
  have hfpos : Graph (B.power p) (inversePower B p g) g := by
    have h := (inversePowerAt hB hp).1.graph g
    simpa only [g, zero_smul, add_zero] using h
  have hf := (powerInverseGraph hB p _ _).mp hfpos
  obtain ⟨w,hw,hwN⟩ := hCompare _ _ hfpos
  have hpairA : ⟪u,w⟫_ℂ = ⟪v,U.symm (inversePower B p g)⟫_ℂ := by
    exact symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint A (-p))) hv
      ((powerInverseGraph hA p _ _).mp hw)
  have hB' : ⟪g,g⟫_ℂ = ⟪U v,inversePower B p g⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint B (-p))) hg hf
  have hpair : ⟪g,g⟫_ℂ = ⟪u,w⟫_ℂ := by
    rw [hB', hpairA]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (U.inner_map_map v (U.symm (inversePower B p g)))
  have hN : ‖g‖ ^ 2 ≤ (C * D) * ‖g‖ := calc
    _ = ‖⟪g,g⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      change ‖g‖^2 = ‖((‖g‖ : ℝ) : ℂ)‖^2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ = ‖⟪u,w⟫_ℂ‖ := by rw [hpair]
    _ ≤ ‖u‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ D * (C * ‖g‖) := mul_le_mul hD hwN (norm_nonneg _) ((norm_nonneg _).trans hD)
    _ = _ := by ring
  by_cases hzero : ‖g‖ = 0
  · rw [hzero]
    exact mul_nonneg hC ((norm_nonneg _).trans hD)
  · by_contra! hbad
    have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    exact hN.not_gt (by simpa only [_root_.sq] using mul_lt_mul_of_pos_right hbad hpos)

/-- Testing a vector against a low-energy projector costs only the positive
power of the upper endpoint times its inverse-power norm. -/
theorem lowEnergyProjection_of_inversePower {H : Hilbert} (A : Spectrum H)
    (hA : A.nonnegative) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) {v w : H.E}
    (hw : Graph (A.power (-p)) v w) :
    ‖A.P (Iic d) v‖ ≤ (1+d)^p * ‖w‖ := by
  let y := A.P (Iic d) v
  have hspec : ∀ᵐ e ∂A.law y, e ≤ d := by
    change ∀ᵐ e ∂A.law (A.P (Iic d) v), e ≤ d
    rw [projLaw A measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hsymb : ∀ᵐ e ∂A.law y, ‖powerSymbol p e‖ ≤ (1+d)^p * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hspec,positiveAE hA y] with e he he₀
    have hE : 0 ≤ 1 + e := by linarith
    simpa only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hE _),
      Pi.one_apply, norm_one, mul_one] using Real.rpow_le_rpow hE (add_le_add_right he 1) hp
  obtain ⟨z,hz,hzN⟩ := graphOfDomination (powerMeas p) bbOne.1 (graphOne A y) (by positivity) hsymb
  have hyz := (powerInverseGraph hA p y z).mp hz
  have hpair : ⟪w,z⟫_ℂ = ⟪v,y⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint A (-p))) hw hyz
  have hproj : ⟪y,y⟫_ℂ = ⟪v,y⟫_ℂ := by
    change ⟪A.P (Iic d) v, A.P (Iic d) v⟫_ℂ = ⟪v,A.P (Iic d) v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, (A.symm _ measurableSet_Iic).adjoint_eq,
      ← mul_apply_eq_comp, ← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hnorm : ‖y‖^2 ≤ ((1+d)^p * ‖w‖) * ‖y‖ := calc
    _ = (⟪y,y⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    _ = (⟪w,z⟫_ℂ).re := by rw [hproj, hpair]
    _ ≤ ‖⟪w,z⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * ((1+d)^p * ‖y‖) := mul_le_mul_of_nonneg_left hzN (norm_nonneg _)
    _ = _ := by ring
  change ‖y‖ ≤ _
  by_cases hzero : ‖y‖ = 0
  · rw [hzero]
    positivity
  · by_contra! hbad
    have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    exact hnorm.not_gt (by simpa only [_root_.sq] using mul_lt_mul_of_pos_right hbad hypos)

/-- A shell energy lower bound proportional to `a^(5/3)` gives the sharp
negative-power price on the physical vector under the same-order comparison.
The bound holds uniformly for all vectors with the stated shell support. -/
theorem sharp_physical_inversePower_price (B : Spectrum x.H) (hB : B.nonnegative)
    (U : Unitary x.H x.H) {p C a D : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (ha : 0 < a) (hD : 0 < D)
    (hCompare : ∀ v w, Graph (B.power p) v w →
      x.F.energy.graphBound p (U.symm v) (C * ‖w‖))
    {v : x.H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n v k σ ≠ 0 → D*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) :
    B.graphBound (-p) (U v) (C * D^(-p) * a^(-(5*p/3)) * ‖v‖) := by
  have hD' : 0 < D*a^(5/3 : ℝ) := by positivity
  obtain ⟨u,hu,huN⟩ := inversePower_price_of_lower_support x.F.energy hp hD'.le
    (freeEnergy_lower_support hv)
  have hcomp : (1+D*a^(5/3 : ℝ))^(-p) ≤ D^(-p) * a^(-(5*p/3)) := by
    refine (Real.rpow_le_rpow_of_nonpos hD' (by linarith) (neg_nonpos.mpr hp)).trans_eq ?_
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]
    congr 2
    ring
  have huN' : ‖u‖ ≤ D^(-p) * a^(-(5*p/3)) * ‖v‖ :=
    huN.trans (mul_le_mul_of_nonneg_right hcomp (norm_nonneg _))
  obtain ⟨z,hz,hzN⟩ := transfer_inversePower_price x.F.energy B
    (QG.Boson.freeOrbit x.F c.quantum).positive hB U hp hC hCompare hu huN'
  exact ⟨z,hz,hzN.trans_eq (by ring)⟩

end QG.Scalar.Fields
