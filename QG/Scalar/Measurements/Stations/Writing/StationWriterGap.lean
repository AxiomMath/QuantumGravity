import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm

/-! The positive writer gap with one letter level fixed before the
number of modes. The lower estimate uses only diagonal Hessian tests. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Stations QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {N : ℕ} {k : Scale N} {b R κ C : ℝ}

theorem stationWriterGroup_card (k : Scale N) (j : Fin k.s) :
    Fintype.card ↥(groupAt k j none) = 5*k.rows*k.cols := by
  let e : ↥(groupAt k j none) ≃ k.Places × Fin 5 := {
    toFun i := (i.val.1,i.val.2.2)
    invFun p := ⟨(p.1,j,p.2),by simp [groupAt]⟩
    left_inv := by
      rintro ⟨⟨p,l,r⟩,h⟩
      simp only [groupAt,Finset.mem_filter,Finset.mem_univ,true_and,and_true] at h
      subst l
      rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp only [Scale.Places,Fintype.card_prod,Fintype.card_fin]
  ring

theorem stationWriterGroup_scale (k : Scale N) (j : Fin k.s) (hb : 0 < b) :
    Fintype.card (AxisIndex ↥(groupAt k j none)) * ((N:ℝ)/b) =
      2 * ((N:ℝ)*k.m/(b*k.s)) := by
  have hs : (0:ℝ) < k.s := by exact_mod_cast k.usable.1
  simp only [AxisIndex,Fintype.card_prod,stationWriterGroup_card,Fintype.card_bool,
    Scale.m,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

def stationVacuumFactor (R : ℝ) := 2*R^2*(1+R^2)

def stationGapCap (R : ℝ) (a : ℕ) := stationVacuumFactor R + (2*(a:ℝ)+1)*R^2

/-- The uniform frame and Hessian constants determine the bare
letter, with no dependence on the scale or the writer group. -/
theorem stationGapLevel_exists (R : ℝ) (hκ : 0 < κ) :
    ∃ a : ℕ, 14 ≤ a ∧ 1 + stationVacuumFactor R ≤ (2*(a:ℝ)+1)*κ/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+stationVacuumFactor R)/κ)
  refine ⟨max 14 m, le_max_left _ _, ?_⟩
  have hl : ((m:ℕ):ℝ) ≤ (max 14 m : ℕ) := by exact_mod_cast le_max_right 14 m
  linarith [(div_lt_iff₀ hκ).mp hm, mul_le_mul_of_nonneg_right hl hκ.le]

variable {c : Constants} {x : Realized c} {w : Field x} {ref : Apparatus x}
  {j : Fin k.s} {G : ℝ → AxisIndex ↥(groupAt k j none) → Amp}

theorem stationBeforeMean_bound (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hb : 0 < b) (hR : 0 ≤ R) (hs : stationSynthesisBound (G 0) R)
    (hv : ∀ i, normAmp (stationVelocity Q i) ≤ R*((N:ℝ)/b)) :
    |stationBeforeMean Q| ≤ stationVacuumFactor R * ((N:ℝ)*k.m/(b*k.s)) := by
  have hCov (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) :
      |2 * (pairAmp f g).re| ≤ 2 * normAmp f * normAmp g := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hf hg))
      (by norm_num)
  refine (stationMeanForm_le Q hG stationVacuum_covariance (by norm_num : (0:ℝ) ≤ 2)
    hR hCov hs hv).trans_eq ?_
  unfold stationVacuumFactor
  linear_combination (R^2*(1+R^2)) * stationWriterGroup_scale k j hb

theorem stationAfterMean_bounds (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hb : 0 < b) (hR : 0 ≤ R) (hs : stationSynthesisBound (G 0) R)
    (hv : ∀ i, normAmp (stationVelocity Q i) ≤ R*((N:ℝ)/b))
    (hess : ∀ i, κ*((N:ℝ)/b) ≤ 2 * (pairAmp (G 0 i) (stationVelocity Q i)).im) :
    let scale := (N:ℝ)*k.m/(b*k.s)
    let d := 2*(k.level:ℝ)+1
    d*κ/2*scale ≤ -stationAfterMean Q ∧ -stationAfterMean Q ≤ d*R^2*scale := by
  intro scale d
  have hd : 0 ≤ d/4 := by unfold d; positivity
  let u (i) := 2 * (pairAmp (G 0 i) (stationVelocity Q i)).im
  have hu i : u i ≤ 2 * R^2 * ((N:ℝ)/b) := by
    have h := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
      (pair_bound (stationAxis_valid hG i) (stationVelocity_valid Q i)))
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul (hs.axis i) (hv i)
      (Real.sqrt_nonneg _) hR)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hess i)
  have hhigh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at hlow hhigh
  rw [stationAfterMean_eq Q hG, neg_mul, neg_neg]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hd)
    apply le_of_eq
    unfold scale
    linear_combination -(d*κ/4) * stationWriterGroup_scale k j hb
  · refine (mul_le_mul_of_nonneg_left hhigh hd).trans_eq ?_
    unfold scale
    linear_combination (d*R^2/2) * stationWriterGroup_scale k j hb

/-- The same bound as the canonical levels, for every cap exceeding
the chosen threshold. The derivative is in scaled return time. -/
theorem stationWriter_gap (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hb : 0 < b) (hR : 0 ≤ R) (hs : stationSynthesisBound (G 0) R)
    (hv : ∀ i, normAmp (stationVelocity Q i) ≤ R*((N:ℝ)/b))
    (hess : ∀ i, κ*((N:ℝ)/b) ≤ 2 * (pairAmp (G 0 i) (stationVelocity Q i)).im)
    (hlevel : 1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2)
    (hC : 1 ≤ C) (hCap : stationGapCap R k.level ≤ C) :
    let scale := (N:ℝ)*k.m/(b*k.s)
    let gap := stationBeforeMean Q - stationAfterMean Q
    scale/C ≤ gap ∧ gap ≤ C*scale := by
  intro scale gap
  have hscale : 0 ≤ scale := by unfold scale; positivity
  obtain ⟨h₀,h₁⟩ := abs_le.mp (stationBeforeMean_bound Q hG hb hR hs hv)
  obtain ⟨h₂,h₃⟩ := stationAfterMean_bounds Q hG hb hR hs hv hess
  have hl := mul_le_mul_of_nonneg_right hlevel hscale
  have hu := mul_le_mul_of_nonneg_right hCap hscale
  unfold stationGapCap at hu
  unfold gap
  constructor
  · apply le_trans (div_le_self hscale hC)
    linarith only [hl,h₀,h₂]
  · linarith only [hu,h₁,h₃]

end QG.Scalar.Measurements.Stations
