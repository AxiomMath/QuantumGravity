import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalClockFinite
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalInsertionRate

/-! Clock prices from raw particle insertions. The lower range only
requires divergence of the count. On the upper range the graph cost of
the tangent vacuum can grow subpolynomially. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

/-- The one raw time expansion on the columns reached before restoring
the two identifications. The displayed powers have slack relative to
the free and upper clock estimates in Volume II. -/
def RawMomentPrices (w : Field x) (f : Factors x) (S : Sectors x.H) (d : History)
    (L b : ℕ → ℝ) (y grad : ℕ → Amp) (F : ℝ → Amp → ℝ) : Prop :=
  let E := (S.fock c.hbar).energy
  let J (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let small := {n | |b n| ≤ (L n)^(-(1/8:ℝ))}
  ∃ (v : ℕ → x.H.E) (α : ℕ → ℂ) (V : ℕ → Unitary x.H x.H),
    (∀ n, ‖α n‖ = 1) ∧ (∀ᶠ n in atTop, ‖v n‖ = 1) ∧
    rapid atTop L (fun n => ‖v n - α n • exitRun w d (L n) (b n) x.o‖) ∧
    FittedTangentAt S V (atTop ⊓ 𝓟 smallᶜ) ∧
    (∀ k : ℕ, ∀ᶠ n in atTop ⊓ 𝓟 small,
      grad n = y n ∧
      E.graphBound k ((J n).symm (v n) - S.vac) ((L n)^(-(1/16:ℝ))) ∧
      ClockReachedTime f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) (v n) k
        ((L n)^(-(2:ℝ)))) ∧
    ∀ k : ℕ, ∀ᶠ n in atTop ⊓ 𝓟 smallᶜ,
      E.graphBound k (V n S.vac) ((L n)^(1/(32*((k:ℝ)+1)))) ∧
      E.graphBound k ((J n).symm (v n) - V n S.vac) ((L n)^(-(1/16:ℝ))) ∧
      ClockReachedTime f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) (v n) k
        ((L n)^(-(7/8:ℝ)))

private theorem lower_raw_normalized {u t : ℝ} (hu : 1 ≤ u) (hs : 1 ≤ u*t^2) :
    (t^2)⁻¹ * u^(-(2:ℝ)) ≤ u^(-(1/16:ℝ)) := by
  have ht : 0 < t^2 := pos_of_mul_pos_right (zero_lt_one.trans_le hs) (zero_le_one.trans hu)
  have hInv : (t^2)⁻¹ ≤ u := (inv_le_iff_one_le_mul₀ ht).mpr hs
  calc
    _ ≤ u * u^(-(2:ℝ)) := mul_le_mul_of_nonneg_right hInv (by positivity)
    _ = u^((1:ℝ) + -2) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu (by norm_num)

private theorem upper_raw_normalized {u t : ℝ} (hu : 1 ≤ u)
    (ht : u^(-(1/8:ℝ)) < |t|) :
    (u*t^2)⁻¹ + (t^2)⁻¹ * u^(-(7/8:ℝ)) ≤ 2 * u^(-(1/16:ℝ)) := by
  have hu₀ := zero_lt_one.trans_le hu
  have h₁ := tangentClock_inverse_count_bound hu₀ ht
  have h₂ := (fittedTimeInsertion_upper_clock_price (raw := u^(-(7/8:ℝ))) hu₀ ht
    (Real.rpow_nonneg hu₀.le (1/8)) (show (0:ℝ) ≤ 0 from le_rfl) (by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu₀]
      norm_num)).1
  rw [← Real.rpow_add hu₀] at h₂
  rw [two_mul]
  exact add_le_add (h₁.trans (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)))
    (h₂.trans (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)))

private theorem tangent_product_price (hL : Tendsto L atTop atTop) (k : ℕ) :
    let K (n : ℕ) := (L n)^(1/(32*((k:ℝ)+1))) - 3
    Tendsto (fun n => 2 * (L n)^(-(1/16:ℝ)) * (K n + 3)^(k+1)) atTop (𝓝 0) := by
  intro K
  have hLim : Tendsto (fun n => 2 * (L n)^(-(1/32:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/32)).comp hL).const_mul 2
  apply hLim.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  dsimp only [K]
  rw [sub_add_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, mul_assoc,
    ← Real.rpow_add hn, Nat.cast_succ]
  congr 2
  field_simp
  ring

/-- Close all field-graph comparisons from the physical time expansion
and the two initial moving-column estimates. -/
theorem fittedMomentPrices_of_raw (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hr : Canonical.ReturnWave e d r) (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop atTop)
    (hEnd : FittedEndpoint e d L b y grad F)
    (hRaw : RawMomentPrices w f S d L b y grad F) :
    FittedMomentPrices w f S d L b y grad F := by
  obtain ⟨v,α,V,hα,hv,hClose,hV,hLo,hHi⟩ := hRaw
  let E := (S.fock c.hbar).energy
  let small := {n | |b n| ≤ (L n)^(-(1/8:ℝ))}
  let δ (n : ℕ) := (L n)^(-(1/16:ℝ))
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp hsmall.1
  have hL := hsmall.1.eventually_ge_atTop 1
  refine ⟨v,α,V,hα,hv,hClose,?_,hV,?_⟩
  · intro k
    obtain ⟨K,hK,hStep⟩ := fittedClock_insertions f S hF (l := atTop ⊓ 𝓟 small)
      inf_le_left hsmall hEnd hr k
    let ε (n : ℕ) := (countScale L b n)⁻¹ + δ n
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε,zero_add,Function.comp_def] using (tendsto_inv_atTop_zero.comp hs).add hδ
    have hVac : Graph (E.power (k:ℝ)) S.vac S.vac := by
      have h := vacuum_power x k
      rw [show x.o = x.F.o from x.Q.vacuum,hF] at h
      exact h
    have hN : ‖S.vac‖ = 1 := by
      have h := vacuum_norm x
      rw [show x.o = x.F.o from x.Q.vacuum,hF] at h
      exact h
    refine ⟨E,(S.energyScale c.quantum).nonnegative,fun _ => K,ε,?_,?_⟩
    · simpa only [zero_mul] using
        (hε.mul_const ((K+3)^(k+1))).mono_left (inf_le_left (b := 𝓟 small))
    filter_upwards [hLo k,hStep,hL.filter_mono inf_le_left,
      (hs.eventually_ge_atTop 1).filter_mono inf_le_left,
      (hε.eventually_le_const zero_lt_one).filter_mono inf_le_left]
      with n ⟨hg,⟨z,hz,hZ⟩,hTime⟩ hStep h₁ h₂ h₃
    have hδε : δ n ≤ ε n := le_add_of_nonneg_left (inv_nonneg.mpr (zero_le_one.trans h₂))
    refine ⟨hK,⟨(Real.rpow_nonneg (zero_le_one.trans h₁) _).trans hδε,h₃⟩,
      ⟨S.vac,hVac,hN.trans_le (by linarith)⟩,⟨z,hz,hZ.trans hδε⟩,?_⟩
    have h := hStep (v n) _ K (ε n) (by positivity) le_rfl
      (add_le_add le_rfl (lower_raw_normalized h₁ h₂)) hTime
    rw [hg,tangentChargeLabel_free] at h
    exact h
  · intro k
    obtain ⟨K,_,hStep⟩ := fittedClock_insertions f S hF (l := atTop ⊓ 𝓟 smallᶜ)
      inf_le_left hsmall hEnd hr k
    let B (n : ℕ) := (L n)^(1/(32*((k:ℝ)+1)))
    have hB : Tendsto B atTop atTop := (tendsto_rpow_atTop (by positivity)).comp hsmall.1
    have hε : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ.const_mul 2
    refine ⟨E,(S.energyScale c.quantum).nonnegative,fun n => B n - 3,fun n => 2*δ n,
      (tangent_product_price hsmall.1 k).mono_left inf_le_left,?_⟩
    have hUpper : ∀ᶠ n in atTop ⊓ 𝓟 smallᶜ, (L n)^(-(1/8:ℝ)) < |b n| := by
      rw [eventually_inf_principal]
      exact Eventually.of_forall fun _ h => lt_of_not_ge h
    filter_upwards [hHi k,hStep,hUpper,hL.filter_mono inf_le_left,
      (hB.eventually_ge_atTop (max K 0+3)).filter_mono inf_le_left,
      (hε.eventually_le_const zero_lt_one).filter_mono inf_le_left]
      with n ⟨hV,⟨z,hz,hZ⟩,hTime⟩ hStep hU h₁ h₂ h₃
    have hδ₀ : 0 ≤ δ n := Real.rpow_nonneg (zero_le_one.trans h₁) _
    have hB' : max K 0 ≤ B n - 3 := le_sub_iff_add_le.mpr h₂
    refine ⟨(le_max_right _ _).trans hB',⟨by positivity,h₃⟩,
      by rw [sub_add_cancel]; exact hV,⟨z,hz,hZ.trans (by change δ n ≤ 2 * δ n; linarith)⟩,?_⟩
    exact hStep (v n) _ _ _ (by positivity) ((le_max_left _ _).trans hB')
      (upper_raw_normalized h₁ hU) hTime

end QG.Scalar.Dynamics.Radiation
