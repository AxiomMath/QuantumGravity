import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
import QG.Scalar.Fields.Probes.Moments.ResponseMomentEnclosure
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! Fixed-scale half-energy and clipped-moment bounds on the concrete moving attachment, on
the original Cartesian sector measures. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Boson QG.Recognition QG.Spectral QG.Canonical.MovingProduct

namespace QG.Scalar.Fields

open QG.Scalar.Binding
open MovingFillingFamilies MovingPhysicalAttachment
open private whole_support travelTuple from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private activeAttachment from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
open private midpoint_ratio mid_pos primary_eq secondary_bounds positioned_reads index fillingEnergy
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private kappa_pos from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

private def fillingPrice {b : Radius} (p : Body.Calibration b) : ℝ :=
  (6 / Body.kappa p true) ^ (8 / 3 : ℝ) + 7

private theorem fillingPrice_pos {b : Radius} (p : Body.Calibration b) : 0 < fillingPrice p := by
  unfold fillingPrice
  have := kappa_pos p true
  positivity

private theorem moving_scale_one {a : Cell} (ha : 0 < a.scaleIndex) : 1 ≤ a.scale := by
  change 1 ≤ (a.scaleIndex : ℝ) ^ 4
  exact one_le_pow₀ (by exact_mod_cast ha)

private theorem moving_mid_bound {a : Cell} (ha : 0 < a.scaleIndex) : a.mid ≤ 6 * a.scale := by
  have hs := zero_lt_one.trans_le (moving_scale_one ha)
  have hm := (div_le_iff₀ hs).mp (midpoint_ratio _ ha).2
  exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hs.le)

private theorem moving_filling_budget {c : Constants} {b : Radius} {p : Body.Calibration b}
    {a : Cell} (ha : 0 < a.scaleIndex) (hb : MovingFilling.Bands p a)
    {C τ : ℝ} (hτ : τ ≤ 1 / 2) {V : Set ℝ} (hV : V ⊆ MovingFilling.energyWindow p a C τ)
    {k : Shell (MovingFilling.size a)} (hk : k ∈ MovingFilling.event c a C τ V) :
    (∀ i, frequency c (k i) ≤ a.scale ^ (-1 / 4 : ℝ)) ∧
      Body.energy c k ≤ fillingPrice p * a.scale ^ (5 / 3 : ℝ) := by
  let A := a.scale
  have hA := moving_scale_one ha
  have hm := moving_mid_bound ha
  obtain ⟨π, hπ⟩ := hk
  have hs := positioned_reads p c hb hπ.1
  have hω (i : Fin (MovingFilling.size a)) : frequency c ((k ∘ π) i) ≤ A ^ (-1 / 4 : ℝ) := by
    have hl : A ^ (-2 / 5 : ℝ) ≤ A ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    rcases (hs.2.2.2.2 i).1 with (hf | hp) | hs
    · exact hf.2
    · rw [primary_eq hb.scale] at hp
      exact hp.2.le.trans (hb.primaryFilling.le.trans hl)
    · have hP := Real.rpow_nonneg hb.scale.le (-3 / 4 : ℝ)
      have hsecondary := (secondary_bounds.mp hs).2
      linarith only [hsecondary, hb.secondPrimary, hb.primaryFilling, hl, hP]
  refine ⟨fun i => by simpa using hω (π.symm i), ?_⟩
  let D := fillingEnergy c a (k ∘ π)
  have hD : D ≤ MovingFilling.target p a + 1 := by
    have h := (abs_lt.mp (hV hπ.2.1).2.1).2.le
    have ht := Real.rpow_le_one_of_one_le_of_nonpos hA (show -1 + 2 * τ ≤ 0 by linarith)
    change D - MovingFilling.target p a ≤ _ at h
    linarith only [h, ht]
  have htarget : MovingFilling.target p a ≤
      (6 / Body.kappa p true) ^ (8 / 3 : ℝ) * A ^ (5 / 3 : ℝ) := by
    have hκ := kappa_pos p true
    have hn : 0 ≤ a.mid := (mid_pos a).le
    have h := Real.rpow_le_rpow (div_nonneg hn hκ.le)
      (div_le_div_of_nonneg_right hm hκ.le) (by norm_num : (0 : ℝ) ≤ 8 / 3)
    have hpow : A ^ (8 / 3 : ℝ) / A = A ^ (5 / 3 : ℝ) := by
      calc
        _ = A ^ (8 / 3 : ℝ) / A ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hb.scale]; norm_num [A]
    unfold MovingFilling.target
    calc
      _ ≤ ((6 : ℝ) * A / Body.kappa p true) ^ (8 / 3 : ℝ) / A :=
        div_le_div_of_nonneg_right h hb.scale.le
      _ = _ := by
        rw [show (6 : ℝ) * A / Body.kappa p true = (6 / Body.kappa p true) * A by ring,
          Real.mul_rpow (by positivity) hb.scale.le, mul_div_assoc, hpow]
  have hsmall : A ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
  have hsum : Body.energy c k ≤ D + 6 := by
    have hsum₁ := (index a).sum_comp (fun i => frequency c ((k ∘ π) i))
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum₁
    unfold Body.energy
    rw [← Equiv.sum_comp π (fun i => frequency c (k i))]
    change (∑ i, frequency c ((k ∘ π) i)) ≤ _
    rw [← hsum₁]
    have h₁ : (∑ i : Fin 3, frequency c ((k ∘ π) (index a (.inr (.inl i))))) ≤ 3 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin 3 => (1 : ℝ))
        (fun i _ => (hω _).trans hsmall)
    have h₂ : (∑ i : Fin 3, frequency c ((k ∘ π) (index a (.inr (.inr i))))) ≤ 3 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin 3 => (1 : ℝ))
        (fun i _ => (hω _).trans hsmall)
    change _ + (_ + _) ≤ D + 6
    have hEq : (∑ i : Fin (a.scaleIndex ^ 8) × Fin 2,
      frequency c ((k ∘ π) (index a (.inl i)))) = D := rfl
    linarith only [hEq, h₁, h₂]
  have hpow : 1 ≤ A ^ (5 / 3 : ℝ) := Real.one_le_rpow hA (by norm_num)
  dsimp [fillingPrice]
  rw [add_mul]
  linarith only [hsum, hD, htarget, hpow]

private theorem clipped_leg_le (c : Constants) (q : Space3) {U : ℝ} (hU : 0 ≤ U)
    (hq : min 2 ‖q‖ ≤ U) :
    responseRemovalLeg q ≤ (U ^ (8 / 15 : ℝ) / c.length) * frequency c q := by
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  rw [responseRemovalLeg, frequency]
  have he : U ^ (8 / 15 : ℝ) / c.length * (c.length * ‖q‖) = U ^ (8 / 15 : ℝ) * ‖q‖ := by
    field_simp
  rw [he]
  split
  · rename_i h
    rw [min_eq_right h] at hq
    rw [show (23 / 15 : ℝ) = 8 / 15 + 1 by norm_num,
      Real.rpow_add' (norm_nonneg _) (by norm_num), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hq (by norm_num)) (norm_nonneg _)
  · positivity

/-- Each concrete attachment has the raised energy cap and the clipped
moment bound at the incident cell price. The constants are common across
the signed cells and all input vectors, with fixed calibration and units. -/
theorem response_moving_attached_wave_budget
    {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (h10 : 10 ≤ first ∨ 10 ≤ a.val.scaleIndex) (hτ : τ ≤ 1 / 2)
    (hordered : OrderedData (first := first) x F a hN hmargin)
    (v : (source (first := first) x a hN).E) (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ,
      x.F.wave L (attach x F a hN hmargin hordered v) k σ ≠ 0 →
      (freeTotal c.hbar k).1 ≤ (c.mass * (8 + fillingPrice p)) * a.val.scale ^ (5 / 3 : ℝ) ∧
      responseMomentObservable.value L k ≤
        ((8 * (2 : ℝ) ^ (8 / 15 : ℝ)) / c.length + fillingPrice p / c.length ^ (23 / 15 : ℝ)) *
          a.val.scale ^ (23 / 15 : ℝ) := by
  filter_upwards [whole_support x F a hN hmargin h10 hordered L v] with k hk σ hn
  obtain ⟨n, l, _, parts, hs, _⟩ := hk σ hn
  let A := a.val.scale
  have hi := h10.elim (fun h => h.trans hs.domain.1) id
  have ha : 0 < a.val.scaleIndex := by omega
  have hA : 1 ≤ A := moving_scale_one ha
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let t := travelTuple parts k
  let h := MovingCellApart.hardTuple parts k
  let f := MovingCellApart.fillingTuple parts k
  have ht : Body.energy c t ≤ 6 * A :=
    hs.enlarged.2.2.2.2.1.trans ((midpoint_bounds a.val).1.trans (moving_mid_bound ha))
  have hh : Body.energy c h ≤ 2 * A :=
    (MovingCellGeometry.hardTotal_relative hi hs.domain).2.le
  obtain ⟨i, _, ⟨hl, he⟩, _, _⟩ := hs.digit
  change l = MovingFilling.size a.val at hl
  subst l
  change f ∈ MovingFilling.event c a.val C τ (F.bin a i) at he
  have hBands : MovingFilling.Bands p a.val := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := F.bands (rowCell a)
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨hfFreq, hf⟩ := moving_filling_budget ha hBands hτ (F.bin_spec a i).2.2 he
  have hSplit (g : Space3 → ℝ) : (∑ j, g (k j)) =
      (∑ j, g (t j)) + ((∑ j, g (h j)) + (∑ j, g (f j))) := by
    rw [← parts.sum_comp (fun j => g (k j)), Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hpow (q : ℝ) (hq : 1 ≤ q) : A ≤ A ^ q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA hq
  constructor
  · have heq : (freeTotal c.hbar k).1 = c.mass * Body.energy c k := by
      rw [mul_comm c.mass, ← div_eq_iff (mass_pos c).ne']
      exact freeTotal_div_mass c k
    rw [heq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mass_pos c).le
    unfold Body.energy
    rw [hSplit (frequency c), add_mul]
    change Body.energy c t + (Body.energy c h + Body.energy c f) ≤ _
    linarith only [ht, hh, hf, hpow (5 / 3) (by norm_num)]
  · have hlength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
    let U := (2 : ℝ) ^ (8 / 15 : ℝ) / c.length
    have hU : 0 ≤ U := by unfold U; positivity
    have hBound {s : ℕ} (w : Shell s) {B : ℝ} (hB : 0 ≤ B)
        (hw : ∀ j, min 2 ‖w j‖ ≤ B) :
        (∑ j, responseRemovalLeg (w j)) ≤ (B ^ (8 / 15 : ℝ) / c.length) * Body.energy c w := by
      rw [Body.energy, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => clipped_leg_le c _ hB (hw j)
    have hT := (hBound t (by norm_num) (fun j => min_le_left 2 ‖t j‖)).trans
      (mul_le_mul_of_nonneg_left ht hU)
    have hH := (hBound h (by norm_num) (fun j => min_le_left 2 ‖h j‖)).trans
      (mul_le_mul_of_nonneg_left hh hU)
    have hFreq (j : Fin (MovingFilling.size a.val)) : min 2 ‖f j‖ ≤ A ^ (-1 / 4 : ℝ) / c.length :=
      (min_le_right _ _).trans ((le_div_iff₀ hlength).mpr (by simpa only [frequency, mul_comm] using hfFreq j))
    let W := (A ^ (-1 / 4 : ℝ) / c.length) ^ (8 / 15 : ℝ) / c.length
    have hW : 0 ≤ W := by unfold W; positivity
    have hF := (hBound f (by positivity) hFreq).trans (mul_le_mul_of_nonneg_left hf hW)
    change (∑ j, responseRemovalLeg (k j)) ≤ _
    rw [hSplit responseRemovalLeg]
    have hPrice : W * (fillingPrice p * A ^ (5 / 3 : ℝ)) =
        (fillingPrice p / c.length ^ (23 / 15 : ℝ)) * A ^ (23 / 15 : ℝ) := by
      unfold W
      rw [Real.div_rpow (Real.rpow_nonneg hA₀.le _) hlength.le, ← Real.rpow_mul hA₀.le]
      have hAeq : A ^ (-1 / 4 * (8 / 15) : ℝ) * A ^ (5 / 3 : ℝ) = A ^ (23 / 15 : ℝ) := by
        rw [← Real.rpow_add hA₀]; norm_num
      have hLeq : c.length ^ (8 / 15 : ℝ) * c.length = c.length ^ (23 / 15 : ℝ) := by
        calc
          _ = c.length ^ (8 / 15 : ℝ) * c.length ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hlength]; norm_num
      rw [← hAeq, ← hLeq]
      ring
    calc
      _ ≤ U * (6 * A) + (U * (2 * A) + W * (fillingPrice p * A ^ (5 / 3 : ℝ))) :=
        add_le_add hT (add_le_add hH hF)
      _ = (8 * U) * A + (fillingPrice p / c.length ^ (23 / 15 : ℝ)) * A ^ (23 / 15 : ℝ) := by
        rw [hPrice]; ring
      _ ≤ ((8 * (2 : ℝ) ^ (8 / 15 : ℝ)) / c.length + fillingPrice p / c.length ^ (23 / 15 : ℝ)) *
          A ^ (23 / 15 : ℝ) := by
        rw [add_mul, mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (hpow (23 / 15) (by norm_num))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hU)) le_rfl

/-- The concrete moving attachment gives both maximal graph values with
one uniform order-`23/15` price on the norm of the attached column. -/
theorem response_moving_attached_mixed_price {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {b : Radius} (p : Body.Calibration b) :
    ∃ K > (0 : ℝ), ∀ {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N)
      (a : ActiveCell m) {first : ℕ} (hN : 0 < N (rowCell a))
      (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000),
      (10 ≤ first ∨ 10 ≤ a.val.scaleIndex) → τ ≤ 1 / 2 →
      ∀ (hordered : OrderedData (first := first) x F a hN hmargin)
        (v : (source (first := first) x a hN).E),
        let u := attach x F a hN hmargin hordered v
        ∃ z y, Graph ((S.fock c.hbar).energy.power (1 / 2)) u z ∧ ResponseMomentGraph S 2 u y ∧
          ‖z‖ + ‖y‖ ≤ (K * a.val.scale ^ (23 / 15 : ℝ)) * ‖u‖ := by
  let Bₑ := c.mass * (8 + fillingPrice p)
  let Bₘ := (8 * (2 : ℝ) ^ (8 / 15 : ℝ)) / c.length + fillingPrice p / c.length ^ (23 / 15 : ℝ)
  have hlength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hₑ : 0 ≤ Bₑ := by unfold Bₑ; have := mass_pos c; have := fillingPrice_pos p; positivity
  have hₘ : 0 ≤ Bₘ := by unfold Bₘ; have := fillingPrice_pos p; positivity
  let Kₑ := (1 + Bₑ) ^ (1 / 2 : ℝ)
  refine ⟨Kₑ + (1 + Bₘ), by unfold Kₑ; positivity, ?_⟩
  intro C τ m N F a first hN hmargin h10 hτ hordered v u
  let A := a.val.scale
  have ha : 0 < a.val.scaleIndex := by
    by_contra! h
    have hA₀ : 0 < a.val.scale := (F.bands (rowCell a)).scale
    simp [Cell.scale, QG.Canonical.BindingRanges.scale, Nat.eq_zero_of_le_zero h] at hA₀
  have hA : 1 ≤ A := moving_scale_one ha
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let E := (S.fock c.hbar).energy
  let R := Bₑ * A ^ (5 / 3 : ℝ)
  let M := Bₘ * A ^ (23 / 15 : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  have hSupp (n : ℕ) : ∀ᵐ k : Shell n ∂volume, S.wave n u k = 0 ∨
      ((freeTotal c.hbar k).1 ≤ R ∧ responseMomentObservable.value n k ≤ M) := by
    have h := response_moving_attached_wave_budget x F a hN hmargin h10 hτ hordered v n
    rw [hF] at h
    filter_upwards [h] with k hk
    by_cases hz : S.wave n u k = 0
    · exact Or.inl hz
    · obtain ⟨σ, hσ⟩ := not_forall.mp (show ¬ ∀ σ, S.wave n u k σ = 0 from fun h => hz (funext h))
      exact Or.inr (hk σ hσ)
  have hE : E.P (Iic R) u = u := by
    rw [← boundedInd E measurableSet_Iic]
    apply S.ext
    intro n
    have hw := (S.energy_graph (indBB (measurableSet_Iic (a := R))).1 _ _).mp
      (graphBounded E (indBB (measurableSet_Iic (a := R))) u) n
    filter_upwards [hSupp n, hw] with k hk hp
    rw [hp]
    rcases hk with hk | hk
    · rw [hk, smul_zero]
    · simp [ind, hk.1]
  have hCap : ∀ᵐ e ∂E.law u, e ≤ R := by
    rw [← hE]
    exact response_projection_supported E measurableSet_Iic u
  have hUnit : 1 ≤ A ^ (5 / 3 : ℝ) := Real.one_le_rpow hA (by norm_num)
  have hPrice : 1 ≤ A ^ (23 / 15 : ℝ) := Real.one_le_rpow hA (by norm_num)
  have hHalf : ∀ᵐ e ∂E.law u, ‖powerSymbol (1 / 2) e‖ ≤ (Kₑ * A ^ (23 / 15 : ℝ)) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hCap, positiveAE (S.energyScale c.quantum).nonnegative u] with e he he₀
    have hBase : 1 + e ≤ (1 + Bₑ) * A ^ (5 / 3 : ℝ) := by
      rw [add_mul, one_mul]
      linarith only [he, hUnit, show R = Bₑ * A ^ (5 / 3 : ℝ) from rfl]
    simp only [Pi.one_apply, norm_one, mul_one, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    calc
      _ ≤ ((1 + Bₑ) * A ^ (5 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hBase (by norm_num)
      _ = Kₑ * A ^ (5 / 6 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA₀ _), ← Real.rpow_mul hA₀]
        norm_num [Kₑ]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by unfold Kₑ; positivity)
  obtain ⟨z, hz, hzn⟩ := graphOfDomination (powerMeas (1 / 2)) bbOne.1 (graphOne E u)
    (show 0 ≤ Kₑ * A ^ (23 / 15 : ℝ) by unfold Kₑ; positivity) hHalf
  have hMoment : ∀ n, ∀ᵐ k ∂volume, responseMomentObservable.value n k ≤ M ∨ S.wave n u k = 0 := by
    intro n
    filter_upwards [hSupp n] with k hk
    exact hk.elim Or.inr (fun h => Or.inl h.2)
  obtain ⟨y, hy, hyn⟩ := response_momentGraph_of_support S 2 u hMoment
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1 + M)] at hyn
  refine ⟨z, y, hz, hy, (add_le_add hzn hyn).trans ?_⟩
  have hMle : 1 + M ≤ (1 + Bₘ) * A ^ (23 / 15 : ℝ) := by
    rw [add_mul, one_mul]
    linarith only [hPrice, show M = Bₘ * A ^ (23 / 15 : ℝ) from rfl]
  calc
    _ ≤ (Kₑ * A ^ (23 / 15 : ℝ)) * ‖u‖ + ((1 + Bₘ) * A ^ (23 / 15 : ℝ)) * ‖u‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hMle (norm_nonneg _))
    _ = _ := by ring

/-- The canonical moving product uses the same attachment, including
the zero output of its inactive cells. -/
theorem response_moving_row_mixed_price {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {b : Radius} (p : Body.Calibration b) :
    ∃ K > (0 : ℝ), ∀ {g : Factors x} {M : Body.Assignment g p} {C τ : ℝ}
      (T : MovingRowSet.Supply p M.first C τ) (F : MovingRowSet.Charts x T),
      τ ≤ 1 / 2 → ∀ (a : Cell) (v : (MovingRowSet.row T F a).product.H.E),
        let u := (MovingRowSet.row T F a).attach v
        ∃ z y, Graph ((S.fock c.hbar).energy.power (1 / 2)) u z ∧ ResponseMomentGraph S 2 u y ∧
          ‖z‖ + ‖y‖ ≤ (K * a.scale ^ (23 / 15 : ℝ)) * ‖u‖ := by
  obtain ⟨K, hK, hPrice⟩ := response_moving_attached_mixed_price x S hF p
  refine ⟨K, hK, ?_⟩
  intro g M C τ T F hτ a v u
  dsimp only [u]
  rw [MovingRowSet.attach_state T F a v]
  unfold MovingRowSet.attachment
  split
  · rename_i h
    unfold activeAttachment
    exact hPrice (T.family a.scaleIndex h.1) ⟨a, rfl, h.2⟩ (MovingDigitSupply.digits_pos a.scaleIndex)
      (T.margin a h.1) (Or.inl T.start) hτ _ _
  · change ∃ z y, Graph ((S.fock c.hbar).energy.power (1 / 2)) 0 z ∧ ResponseMomentGraph S 2 0 y ∧
      ‖z‖ + ‖y‖ ≤ (K * a.scale ^ (23 / 15 : ℝ)) * ‖(0 : x.H.E)‖
    refine ⟨0, 0, graphMem.mpr (Submodule.zero_mem _), ?_, by simp⟩
    intro n
    have h0 : S.wave n (0 : x.H.E) =ᵐ[volume] 0 := by simpa using S.wave_smul n (0 : ℂ) (0 : x.H.E)
    filter_upwards [h0] with k hk
    simp only [hk, Pi.zero_apply, smul_zero]

end QG.Scalar.Fields
