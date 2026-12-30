import QG.Scalar.Fields.Newton.Evolution.HighSpatial
import QG.Scalar.Fields.Newton.Cubic.NewtonRadialEnergy

/-! The radial generator on the fitted laboratory column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

private theorem high_radial_clipped {H : Hilbert} (A : Spectral H Four)
    {P : Space3} {b d : ℝ} (hb : 0 < b) (hd : ‖P‖ + b ≤ d) (m : ℕ)
    {r g s : H.E}
    (hg : Graph (A.mult fun p => (p.1 : ℂ)) r g)
    (hs : Graph (A.mult fun p => (‖p.2-P‖ : ℂ)^(m+1)) r s) :
    ∃ e, Graph (A.mult fun p => (newtonTrialEnergy p : ℂ)) r (g+e) ∧
      ‖e‖ ≤ ‖A.P {p | p.1 < d} (d • r - g)‖ + (b^m)⁻¹ * ‖s‖ := by
  let J : Set Four := {p | p.1 < d}
  let T (p : Four) : ℂ := p.1
  let f (p : Four) : ℂ := (d-p.1 : ℝ)
  let Q (p : Four) : ℂ := (‖p.2-P‖ : ℂ)^(m+1)
  let c : ℝ := (b^m)⁻¹
  let j : Four → ℂ := ind J * f
  let u (p : Four) : ℂ := (newtonTrialEnergy p-p.1 : ℝ)
  have hJ : MeasurableSet J := measurableSet_lt measurable_fst measurable_const
  have hT : Measurable T := measurable_fst.complex_ofReal
  have hf : Measurable f := (measurable_const.sub measurable_fst).complex_ofReal
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hj : Measurable j := (indBB hJ).1.mul hf
  have hu : Measurable u := (measurable_newtonTrialEnergy.sub measurable_fst).complex_ofReal
  have hfg : Graph (A.mult f) r (d • r - g) := by
    have h := graphAdd measurable_const (hT.const_smul (-1 : ℂ)) (graphConst A r (d : ℂ))
      (graphSmul hT hg (-1))
    have he : (fun _ : Four => (d : ℂ)) + (-1 : ℂ) • T = f := by
      funext p
      simp [T, f, sub_eq_add_neg]
    rw [he] at h
    simpa only [Complex.coe_smul, neg_one_smul, ← sub_eq_add_neg] using h
  have hjg : Graph (A.mult j) r (A.P J (d • r - g)) := by
    simpa only [boundedInd _ hJ] using boundedAfterGraph hf (indBB hJ) hfg
  have hSum := graphAdd hj (hQ.const_smul (c : ℂ)) hjg (graphSmul hQ hs (c : ℂ))
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg hb.le _)
  have hDom (p : Four) : ‖u p‖ ≤ ‖(j + ((c : ℂ) • Q)) p‖ := by
    let t : ℝ := if p.1 < d then d-p.1 else 0
    let a : ℝ := ‖p.2-P‖
    have ha : 0 ≤ a := norm_nonneg _
    have htp : 0 ≤ t ∧ d-p.1 ≤ t := by
      by_cases ht : p.1 < d
      · exact ⟨by simp [t, ht, sub_nonneg.mpr ht.le], by simp [t, ht]⟩
      · exact ⟨by simp [t, ht], by simpa [t, ht] using sub_nonpos.mpr (le_of_not_gt ht)⟩
    have hjp : j p = (t : ℂ) := by
      by_cases hp : p.1 < d
      · have hmem : p ∈ J := hp
        simp [j, ind, f, t, hmem, hp]
      · have hmem : p ∉ J := hp
        simp [j, ind, f, t, hmem, hp]
    have hTriangle : ‖p.2‖ ≤ a + ‖P‖ := by
      dsimp only [a]
      simpa only [sub_add_cancel] using norm_add_le (p.2-P) P
    have hSpace : ‖p.2‖-d ≤ c * a^(m+1) := by
      by_cases hp : a ≤ b
      · exact (show ‖p.2‖-d ≤ 0 by linarith).trans (mul_nonneg hc (pow_nonneg ha _))
      · have hbPow := pow_pos hb m
        have ha' : a ≤ c * a^(m+1) := calc
          a = (b^m)⁻¹ * (b^m*a) := by rw [← mul_assoc, inv_mul_cancel₀ hbPow.ne', one_mul]
          _ ≤ c * a^(m+1) := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (le_of_not_ge hp) m) ha) hc
        exact (show ‖p.2‖-d ≤ a by linarith).trans ha'
    have hMax : newtonTrialEnergy p - p.1 ≤ t + c * a^(m+1) := by
      have hn := mul_nonneg hc (pow_nonneg ha (m+1))
      apply sub_le_iff_le_add.mpr
      unfold newtonTrialEnergy
      exact max_le (by linarith [htp.1]) (by linarith [htp.2])
    have hNonneg : 0 ≤ newtonTrialEnergy p - p.1 := sub_nonneg.mpr (le_max_left _ _)
    change ‖((newtonTrialEnergy p-p.1 : ℝ) : ℂ)‖ ≤
      ‖j p + (c : ℂ) * (a : ℂ)^(m+1)‖
    rw [hjp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hNonneg,
      Real.norm_of_nonneg (add_nonneg htp.1 (mul_nonneg hc (pow_nonneg ha _)))]
    exact hMax
  obtain ⟨e, he, heN⟩ := graphOfDomination hu (hj.add (hQ.const_smul (c : ℂ))) hSum
    zero_le_one (Eventually.of_forall fun p => by simpa only [one_mul] using hDom p)
  have hClip : T + u = fun p => (newtonTrialEnergy p : ℂ) := by
    funext p
    simp [T, u]
  refine ⟨e, hClip ▸ graphAdd hT hu hg he, ?_⟩
  exact (by simpa only [one_mul] using heN :
    ‖e‖ ≤ ‖A.P J (d • r - g) + (c : ℂ) • s‖).trans (by
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] using
        norm_add_le (A.P J (d • r - g)) ((c : ℂ) • s))

private theorem high_radial_inverse {H : Hilbert} (A : Spectral H Four)
    {d : ℝ} (hd : 0 < d) (j : ℕ) (r : H.E) :
    ∃ w, Graph (A.mult fun p => ((((1+newtonTrialEnergy p)^j)⁻¹ : ℝ) : ℂ)) r w ∧
      ‖w‖ ≤ ‖A.P {p | p.1 < d} r‖ + (d^j)⁻¹ * ‖r‖ := by
  let J : Set Four := {p | p.1 < d}
  let b : ℝ := (d^j)⁻¹
  let f (p : Four) : ℂ := ((((1+newtonTrialEnergy p)^j)⁻¹ : ℝ) : ℂ)
  let G : Four → ℂ := ind J + fun _ => (b : ℂ)
  have hJ : MeasurableSet J := measurableSet_lt measurable_fst measurable_const
  have hf : Measurable f :=
    ((measurable_const.add measurable_newtonTrialEnergy).pow_const j).inv.complex_ofReal
  have hb : 0 ≤ b := inv_nonneg.mpr (pow_nonneg hd.le _)
  have hGraph : Graph (A.mult G) r (A.P J r + (b : ℂ) • r) :=
    graphAdd (indBB hJ).1 measurable_const (by rw [← boundedInd A hJ]; exact graphBounded A (indBB hJ) r)
      (graphConst A r (b : ℂ))
  have hDom (p : Four) : ‖f p‖ ≤ ‖G p‖ := by
    have ht : 0 ≤ newtonTrialEnergy p := (norm_nonneg p.2).trans (le_max_right _ _)
    have hpos : 0 < 1+newtonTrialEnergy p := by linarith
    change ‖((((1+newtonTrialEnergy p)^j)⁻¹ : ℝ) : ℂ)‖ ≤ ‖ind J p + (b : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le _))]
    by_cases hp : p ∈ J
    · rw [show ind J p = 1 by simp [ind, hp], ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (add_nonneg zero_le_one hb)]
      have hLe : 1 ≤ (1+newtonTrialEnergy p)^j := one_le_pow₀ (by linarith)
      simpa only [inv_one] using (inv_anti₀ zero_lt_one hLe).trans (le_add_of_nonneg_right hb)
    · rw [show ind J p = 0 by simp [ind, hp], zero_add, Complex.norm_real, Real.norm_of_nonneg hb]
      have hp' : d ≤ p.1 := le_of_not_gt hp
      have hLe : d ≤ 1+newtonTrialEnergy p :=
        (hp'.trans (le_max_left _ _)).trans (le_add_of_nonneg_left zero_le_one)
      exact inv_anti₀ (pow_pos hd j) (pow_le_pow_left₀ hd.le hLe j)
  obtain ⟨w, hw, hwN⟩ := graphOfDomination hf ((indBB hJ).1.add measurable_const) hGraph
    zero_le_one (Eventually.of_forall fun p => by simpa only [one_mul] using hDom p)
  refine ⟨w, hw, ?_⟩
  exact (by simpa only [one_mul] using hwN : ‖w‖ ≤ ‖A.P J r + (b : ℂ) • r‖).trans (by
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb] using
      norm_add_le (A.P J r) ((b : ℂ) • r))

variable {c : Constants} {σ : Comparison completedHilbert} {pack : Packets (before c σ)}
  {collision : CollisionData} {F : Factors (before c σ)}

/-- The fitted first-coordinate graph on the pulsed broad column gives
the radial energy graph when both fitted low-time errors are small. -/
theorem high_radial_graph (R₀ : Canonical.RadialProduct.Data pack collision F)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let r := R₀.pulse.apply u
      let A := R₀.upper.fit.flat
      ∀ d : ℝ, ‖L n • flux (y n)‖ + (L n)^(9/10:ℝ) ≤ d →
        ∀ g, Graph (A.mult fun p => (p.1 : ℂ)) r g →
          ‖A.P {p | p.1 < d} r‖ ≤ (L n^(k+1))⁻¹*D n →
          ‖A.P {p | p.1 < d} (d • r-g)‖ ≤ (L n^(k+1))⁻¹*D n →
          ∃ z, Graph (before c σ).F.energy.operator (F.radial u) z ∧
            ‖z - (R₀.pulse.apply.symm.trans F.radial) g‖ ≤ (L n^k)⁻¹*D n := by
  let m := 4*(k+2)+3
  let j := 2*(k+2)
  obtain ⟨C, _, hMoment⟩ := high_spatial_moment_of_labels R₀ hL hy h (m+1)
  obtain ⟨K, hK, hRadial⟩ := newton_radial_energy R₀ j
  filter_upwards [hMoment, h.1, hL.eventually_ge_atTop 1, hL.eventually_ge_atTop C,
    hL.eventually_ge_atTop (2+2*K)] with n hMoment hRange hOne hC hLarge
  intro u r A d hd g hg hLow hDefect
  let l := L n
  let b := l^(9/10:ℝ)
  let β := (l^(k+1))⁻¹*D n
  let U := R₀.pulse.apply.symm.trans F.radial
  have hl : 0 < l := zero_lt_one.trans_le hOne
  have hb : 0 < b := Real.rpow_pos_of_pos hl _
  have hbd : b ≤ d := (le_add_of_nonneg_left (norm_nonneg _)).trans hd
  have hD : 0 ≤ D n := (norm_nonneg _).trans hRange.2.2
  have hβ : 0 ≤ β := mul_nonneg (inv_nonneg.mpr (pow_nonneg hl.le _)) hD
  obtain ⟨s, hs, hsN⟩ := hMoment
  obtain ⟨e, he, heN⟩ := high_radial_clipped A hb hd m hg hs
  obtain ⟨w, hw, hwN⟩ := high_radial_inverse A (hb.trans_le hbd) j r
  have hr : ‖r‖ ≤ D n := calc
    ‖r‖ = ‖u‖ := R₀.pulse.apply.norm_map u
    _ = ‖v n‖ := (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))).norm_map _
    _ ≤ _ := hRange.2.2
  have hSpace : (b^m)⁻¹ * ‖s‖ ≤ β := by
    have hExponent : 1 - (9/10:ℝ)*(m:ℝ) + (41/100:ℝ)*((m+1:ℕ):ℝ) ≤ -((k+1:ℕ):ℝ) := by
      dsimp only [m]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (b^m)⁻¹ * (C * D n * (R n)^(m+1)) := mul_le_mul_of_nonneg_left hsN (by positivity)
      _ ≤ (b^m)⁻¹ * (l * D n * (l^(41/100:ℝ))^(m+1)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hC hD)
          (pow_le_pow_left₀ (zero_le_one.trans hRange.1) hRange.2.1 _)
          (pow_nonneg (zero_le_one.trans hRange.1) _) (mul_nonneg hl.le hD)) (by positivity)
      _ = l^(1-(9/10:ℝ)*(m:ℝ)+(41/100:ℝ)*((m+1:ℕ):ℝ)) * D n := by
        dsimp only [b]
        rw [← Real.rpow_natCast (l^(9/10:ℝ)) m, ← Real.rpow_natCast (l^(41/100:ℝ)) (m+1),
          ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le, ← Real.rpow_neg hl.le]
        calc
          _ = (l^(1:ℝ) * l^(-(9/10:ℝ)*(m:ℝ)) * l^((41/100:ℝ)*((m+1:ℕ):ℝ))) * D n := by
            rw [Real.rpow_one, neg_mul]
            ring
          _ = _ := by rw [← Real.rpow_add hl, ← Real.rpow_add hl]; congr 2; ring
      _ ≤ l^(-((k+1:ℕ):ℝ)) * D n :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOne hExponent) hD
      _ = β := by rw [Real.rpow_neg hl.le, Real.rpow_natCast]
  have hInverse : (d^j)⁻¹ * ‖r‖ ≤ β := by
    have hExponent : -(9/10:ℝ)*(j:ℝ) ≤ -((k+1:ℕ):ℝ) := by
      dsimp only [j]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (b^j)⁻¹ * D n := mul_le_mul
        (inv_anti₀ (pow_pos hb j) (pow_le_pow_left₀ hb.le hbd j)) hr (norm_nonneg _)
        (inv_nonneg.mpr (pow_nonneg hb.le _))
      _ = l^(-(9/10:ℝ)*(j:ℝ)) * D n := by
        dsimp only [b]
        rw [← Real.rpow_natCast (l^(9/10:ℝ)) j, ← Real.rpow_mul hl.le, ← Real.rpow_neg hl.le, neg_mul]
      _ ≤ l^(-((k+1:ℕ):ℝ)) * D n :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOne hExponent) hD
      _ = β := by rw [Real.rpow_neg hl.le, Real.rpow_natCast]
  obtain ⟨z, hz, hzN⟩ := hRadial r (g+e) w he hw
  have hUndo : U r = F.radial u :=
    congrArg (fun q : (before c σ).H.E => F.radial q)
      (R₀.pulse.apply.symm_apply_apply u)
  have hChange : U (g+e) - U g = U e := by rw [map_add, add_sub_cancel_left]
  refine ⟨z, hUndo ▸ hz, ?_⟩
  calc
    ‖z - U g‖ ≤ ‖z-U (g+e)‖ + ‖U (g+e) - U g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * ‖w‖ + ‖e‖ := by rw [hChange, U.norm_map]; exact add_le_add hzN le_rfl
    _ ≤ K * (β+β) + (β+β) := add_le_add
      (mul_le_mul_of_nonneg_left (hwN.trans (add_le_add hLow hInverse)) hK)
      (heN.trans (add_le_add hDefect hSpace))
    _ = (2+2*K)*β := by ring
    _ ≤ l*β := mul_le_mul_of_nonneg_right hLarge hβ
    _ = (L n^k)⁻¹*D n := by dsimp only [β, l]; rw [pow_succ]; field_simp

end QG.Scalar.Fields
