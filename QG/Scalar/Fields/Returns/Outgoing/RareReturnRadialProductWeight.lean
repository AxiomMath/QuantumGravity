import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

/-! The installed product at fixed occupation, with the full homogeneous outgoing gain. -/
noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Recognition Canonical LogMass RadialGroup

open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {full : Bool}

private theorem rareReturn_lower_log_compare {h : ℝ} (hh : 0 < h) :
    1 + |Real.log (h/c.mass)| ≤ (1 + |Real.log c.mass|) * (1 + |Real.log h|)^6 := by
  let L := 1 + |Real.log h|
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hlog : 1 + |Real.log (h/c.mass)| ≤ (1 + |Real.log c.mass|) * L := by
    rw [Real.log_div hh.ne' (planck_pos c).ne']
    dsimp only [L]
    nlinarith [abs_sub (Real.log h) (Real.log c.mass),
      mul_nonneg (abs_nonneg (Real.log c.mass)) (abs_nonneg (Real.log h))]
  exact hlog.trans (mul_le_mul_of_nonneg_left
    (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 6)) (by positivity))

private theorem rareReturn_graph_pair_add {H : Hilbert} {E : PartialOp H} {a b u v : H.E}
    (ha : Graph E a u) (hb : Graph E b v) : Graph E (a+b) (u+v) := by
  obtain ⟨h₁, hz₁⟩ := ha
  obtain ⟨h₂, hz₂⟩ := hb
  exact ⟨Submodule.add_mem _ h₁ h₂,
    (E.map_add ⟨a, h₁⟩ ⟨b, h₂⟩).trans (congrArg₂ (· + ·) hz₁ hz₂)⟩

private theorem rareReturn_shift_weight_registered (R : LowerClock.Data p A ϑ d B)
    (hB : 0 < B) (hhalf : B ≤ c.mass/2) (hR : R.shifts = hardShiftData c hB hhalf)
    {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : |t| ≤ 1) {u w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w) :
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.shift.run t u) z ∧
      ‖z‖ ≤ Real.exp ((2 : ℝ)^q * ‖hardShiftGatedSkew (x := x) hB hhalf‖) * ‖w‖ := by
  rw [rareReturn_hardShift_flow_eq_of_data R hB hhalf hR]
  obtain ⟨z, hz, hn⟩ := rareReturn_hardShift_flow_preserves_homogeneous hB hhalf hq t hw
  refine ⟨z, hz, hn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))⟩
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht) (by positivity)

/-- The two signs of the installed lower product have the same fixed-count
Hilbert and homogeneous rates, including the outgoing power of the input
energy ceiling. -/
theorem rareReturn_lowerClock_product_fixedCount
    (R : LowerClock.Data p A ϑ d B) (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full)
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hB : 0 < B) (hhalf : B ≤ c.mass/2) (hR : R.shifts = hardShiftData c hB hhalf)
    {δ C q D M : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph x δ C) (N : ℕ)
    (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x B u → finiteCount x n u →
      Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ η > (0 : ℝ), ∃ J ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ {u : x.H.E}, boundedEnergy x h u → finiteCount x N u →
      ∀ U ∈ [R.apply, R.apply.symm],
        let v := U u - u
        let P := J * h * (1 + |Real.log h|)^6 * ‖u‖
        ‖v‖ ≤ P ∧ ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧
          ‖z‖ ≤ h^q * P := by
  obtain ⟨η₀, hη₀, J₀, hJ₀, hbase⟩ := rareReturn_lowerClock_product_fixedCount_hilbert
    R G hA hS hrows g hscreen hB hhalf hR hδ hC hsmall N
  have hhil {h : ℝ} (hh : h ∈ Ioc 0 η₀) {u : x.H.E} (hu : boundedEnergy x h u)
      (hN : finiteCount x N u) (U : Unitary x.H x.H) (hU : U ∈ [R.apply, R.apply.symm]) :
      ‖U u - u‖ ≤ J₀ * h * (1 + |Real.log h|)^6 * ‖u‖ := by
    rcases List.mem_cons.mp hU with rfl | h
    · simpa only [Bool.false_eq_true, ite_false, neg_zero, lowerClock_free_zero, one_apply_eq_self] using
        hbase hh hu hN 0 false
    · have he : U = R.apply.symm := List.mem_singleton.mp h
      subst U
      simpa only [ite_true, neg_zero, lowerClock_free_zero, one_apply_eq_self] using hbase hh hu hN 0 true
  rcases eq_or_lt_of_le hq with hq₀ | hq₀
  · subst q
    refine ⟨η₀, hη₀, J₀, hJ₀, ?_⟩
    intro h hh u hu hN U hU
    have hsym : radialFockEnergySymbol 0 0 = (1 : ℝ → ℂ) := by ext; simp [radialFockEnergySymbol]
    simp only [hsym, Real.rpow_zero, one_mul]
    exact ⟨hhil hh hu hN U hU, _, graphOne _ _, hhil hh hu hN U hU⟩
  obtain ⟨C₁, hC₁, hprop⟩ := rareReturn_lowerClock_splice_weight_propagation G hA hS hrows g
    R.total hscreen R.insert R.lifted hD hcut hq₀ hM hprice
  let K := Real.exp C₁
  have hK : 0 ≤ K := Real.exp_nonneg _
  have hK₃ : 0 ≤ K + 3 := by positivity
  have hW (t : ℝ) (ht : |t| ≤ 1) (u : x.H.E) :
      ‖rareReturn_lowerWeight x B q (R.insert.run t u)‖ ≤ K * ‖rareReturn_lowerWeight x B q u‖ :=
    (hprop t u).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC₁ ht)) (norm_nonneg _))
  obtain ⟨η₁, hη₁, J₁, hJ₁, hins⟩ := rareReturn_lowerClock_insert_weighted G hA hS hrows g
    R.total hscreen R.insert R.lifted hδ hC hq hK hsmall N hW
  obtain ⟨J₂, hJ₂, hshift⟩ := rareReturn_hardShift_installed_translate R hB hhalf hR hq N
  let L := 1 + |Real.log c.mass|
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let E := Real.exp ((2 : ℝ)^q * ‖hardShiftGatedSkew (x := x) hB hhalf‖)
  have hE : 0 ≤ E := Real.exp_nonneg _
  let J := (J₀ + (E+1)*J₁) + (K+3)*(J₂*L)
  have hJ₂L : 0 ≤ J₂ * L := mul_nonneg hJ₂ hL
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨min η₀ (min η₁ (c.mass/2)), lt_min hη₀ (lt_min hη₁ (by positivity [planck_pos c])), J, hJ, ?_⟩
  intro h hh u hu hN U hU v P
  let R₀ := h * (1 + |Real.log h|)^6 * ‖u‖
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity [hh.1]
  have hp0 : 0 ≤ h^q := Real.rpow_nonneg hh.1.le _
  have hh₀ : h ∈ Ioc 0 η₀ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hh₁ : h ∈ Ioc 0 η₁ := ⟨hh.1, (hh.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  have hhhalf : 2*h ≤ c.mass := by linarith [(hh.2.trans (min_le_right _ _)).trans (min_le_right η₁ (c.mass/2))]
  have hi {t : ℝ} (ht : |t| ≤ 1) :
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.insert.run t u - u) z ∧
        ‖z‖ ≤ h^q * (J₁*R₀) := by
    obtain ⟨z, hz, hn⟩ := hins hh₁ hu hN ht
    exact ⟨z, hz, hn.trans_eq (by dsimp only [R₀]; ring)⟩
  have hs {t : ℝ} (ht : |t| ≤ 1) :
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.shift.run t u - u) z ∧
        ‖z‖ ≤ h^q * (J₂*L*R₀) := by
    obtain ⟨_, z, hz, hn⟩ := hshift hh.1 hhhalf ht 0 hu hN
    simp only [neg_zero, lowerClock_free_zero, one_apply_eq_self] at hz
    refine ⟨z, hz, hn.trans ?_⟩
    have hb := rareReturn_lower_log_compare (c := c) hh.1
    calc
      _ ≤ h^q * (J₂ * h * (L * (1 + |Real.log h|)^6) * ‖u‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity [hh.1])) (norm_nonneg _)) hp0
      _ = _ := by dsimp only [R₀]; ring
  have hsize : P = J * R₀ := by dsimp only [P, R₀]; ring
  refine ⟨?_, ?_⟩
  · rw [hsize]
    refine (hhil hh₀ hu hN U hU).trans ?_
    rw [show J₀*h*(1 + |Real.log h|)^6*‖u‖ = J₀*R₀ by dsimp only [R₀]; ring]
    have hJ₀J : J₀ ≤ J := by
      dsimp only [J]
      nlinarith [mul_nonneg hE hJ₁, mul_nonneg hK₃ hJ₂L]
    exact mul_le_mul_of_nonneg_right hJ₀J hR₀
  rcases List.mem_cons.mp hU with rfl | hU
  · obtain ⟨z₁, hz₁, hn₁⟩ := hi (by norm_num : |(1 : ℝ)| ≤ 1)
    obtain ⟨z₂, hz₂, hn₂⟩ := hs (by norm_num : |(1 : ℝ)| ≤ 1)
    obtain ⟨z, hz, hn⟩ := rareReturn_lowerClock_splice_preserves_homogeneous G hA hS hrows g
      R.total R.insert R.lifted hq hK hW (by norm_num : |(1 : ℝ)| ≤ 1) hz₂
    have he : v = R.insert.run 1 (R.shift.run 1 u-u) + (R.insert.run 1 u-u) := by
      change R.insert.run 1 (R.shift.run 1 u) - u = _
      rw [map_sub]
      abel
    refine ⟨z+z₁, he.symm ▸ rareReturn_graph_pair_add hz hz₁, ?_⟩
    rw [hsize]
    refine (norm_add_le _ _).trans ((add_le_add
      (hn.trans (mul_le_mul_of_nonneg_left hn₂ (by positivity))) hn₁).trans ?_)
    have hj : (K+2)*(J₂*L)+J₁ ≤ J := by
      dsimp only [J]
      nlinarith [mul_nonneg hE hJ₁, hJ₂L]
    calc
      _ = h^q * (((K+2)*(J₂*L)+J₁) * R₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hR₀) hp0
  · have heU : U = R.apply.symm := List.mem_singleton.mp hU
    obtain ⟨z₁, hz₁, hn₁⟩ := hi (by norm_num : |(-1 : ℝ)| ≤ 1)
    obtain ⟨z₂, hz₂, hn₂⟩ := hs (by norm_num : |(-1 : ℝ)| ≤ 1)
    obtain ⟨z, hz, hn⟩ := rareReturn_shift_weight_registered R hB hhalf hR hq₀
      (by norm_num : |(-1 : ℝ)| ≤ 1) hz₁
    have he : v = R.shift.run (-1) (R.insert.run (-1) u-u) + (R.shift.run (-1) u-u) := by
      change U u - u = _
      rw [heU]
      change (R.shift.run 1).symm ((R.insert.run 1).symm u) - u = _
      rw [rareReturn_group_symm, rareReturn_group_symm, map_sub]
      abel
    refine ⟨z+z₂, he.symm ▸ rareReturn_graph_pair_add hz hz₂, ?_⟩
    rw [hsize]
    refine (norm_add_le _ _).trans ((add_le_add (hn.trans (mul_le_mul_of_nonneg_left hn₁ hE)) hn₂).trans ?_)
    have hj : E*J₁+J₂*L ≤ J := by
      dsimp only [J]
      nlinarith [hJ₂L, mul_nonneg hK hJ₂L]
    calc
      _ = h^q * ((E*J₁+J₂*L)*R₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hR₀) hp0

end QG.Scalar.Fields
