import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitPriceLoss
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Spectral.Continuous

/-! The installed true-energy price on the literal moving digit code and
a lower energy bound for the original Fock attachment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Binding.MovingDigitTruePrice

open MovingDigitSupply (digits digits_pos)
open MovingRowSet (Supply Charts attachment)
open MovingDigitCode (code)
open MovingDigitPriceLoss (energyBand energyWidth momentumBand)
open MovingFillingFamilies (ActiveCell Family RowCell rowCell)
open MovingCellApart (Partition fillingTuple)
open private whole_support partitionRead shellBase from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private freeTotal_eq_mass_mul energyProjection_of_shell projection_add_compl from
  QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private boundedSub from QG.Spectral.Continuous
open private midpoint_ratio from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private kappa_pos from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds

variable {c : Constants}

/-- The seven remaining factors in the assigned field-to-energy map,
in order of application. -/
def spectralChart {x : Realized c} (f : Factors x) : Unitary x.H x.H :=
  ((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans
    f.binding).trans f.placement).trans f.regular).trans f.radial)

theorem assigned_spectralChart (x : Realized c) {f : Factors x} (hf : Assigned x f) :
    x.J.trans x.energyMap = spectralChart f := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [hf.2.1, hf.1]
  simp only [spectralChart, Factors.finalMap, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- This equality holds at the exact trial window, with the same Hilbert
norm in physical and ordinary coordinates. -/
theorem energy_loss_eq (x : Realized c) (t : Body.Trial) (R : ℝ) (v : x.H.E) :
    ‖x.J v - x.D.energy.P (energyBand c t R) (x.J v)‖ =
      ‖(1 - x.F.energy.P (energyBand c t R)) ((x.J.trans x.energyMap) v)‖ := by
  have hE : MeasurableSet (energyBand c t R) := measurableSet_Icc
  rw [← x.energyMap.norm_map (x.J v - x.D.energy.P (energyBand c t R) (x.J v)), map_sub,
    BindingTrueGraph.energyTransport x _ hE]
  rfl

/-- A centred generator residual bounds the exact energy rejection
with the reciprocal of the dimensionful half-width. -/
theorem loss_le_centered_graph {H : Hilbert} (A : Spectrum H) {center width : ℝ}
    (hwidth : 0 < width) {v y : H.E} (hy : Graph A.operator v y) :
    ‖v - A.P (Icc (center - width) (center + width)) v‖ ≤
      width⁻¹ * ‖y - center • v‖ := by
  let E := Icc (center - width) (center + width)
  have hE : MeasurableSet E := measurableSet_Icc
  let q : ℝ → ℂ := Eᶜ.indicator fun e => (((e - center)⁻¹ : ℝ) : ℂ)
  have hpoint (e : ℝ) : e ∈ Eᶜ → width ≤ |e - center| := by
    intro he
    by_contra! hw
    exact he ⟨by linarith [(abs_lt.mp hw).1], by linarith [(abs_lt.mp hw).2]⟩
  have hnorm (e : ℝ) : ‖q e‖ ≤ width⁻¹ := by
    by_cases he : e ∈ Eᶜ
    · rw [show q e = (((e - center)⁻¹ : ℝ) : ℂ) from indicator_of_mem he _,
        Complex.norm_real, Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hwidth (hpoint e he)
    · rw [show q e = 0 from indicator_of_notMem he _, norm_zero]
      exact inv_nonneg.mpr hwidth.le
  have hq : IsBoundedBorel q := ⟨(Complex.measurable_ofReal.comp
    (measurable_id.sub measurable_const).inv).indicator hE.compl, width⁻¹, hnorm⟩
  have hp : q * (fun e : ℝ => ((e + -center : ℝ) : ℂ)) = ind Eᶜ := by
    ext e
    by_cases he : e ∈ Eᶜ
    · have hne : e - center ≠ 0 := by
        intro hz
        have := hpoint e he
        rw [hz, abs_zero] at this
        linarith
      have hc : (e : ℂ) - (center : ℂ) ≠ 0 := by exact_mod_cast hne
      simpa [q, ind, he, ← sub_eq_add_neg] using inv_mul_cancel₀ hc
    · simp [q, ind, he]
  have hg := (shiftGraph A (-center) v y).mpr hy
  have hmeas : Measurable (fun e : ℝ => ((e + -center : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_id.add measurable_const)
  have hact := (graphProduct hmeas hq.1 hg).mp (graphBounded A hq _)
  rw [hp] at hact
  have heq := graphUnique hact (graphBounded A (indBB hE.compl) v)
  rw [boundedInd A hE.compl, neg_smul, ← sub_eq_add_neg] at heq
  have hind : (1 : ℝ → ℂ) - ind E = ind Eᶜ := by
    ext e
    by_cases he : e ∈ E <;> simp [ind, he]
  have hcomp : v - A.P E v = A.P Eᶜ v := by
    calc
      _ = A.bounded 1 v - A.bounded (ind E) v := by rw [boundedOne A v, boundedInd A hE]
      _ = A.bounded (1 - ind E) v := (boundedSub A bbOne (indBB hE) v).symm
      _ = _ := by rw [hind, boundedInd A hE.compl]
  change ‖v - A.P E v‖ ≤ _
  rw [hcomp, ← heq]
  exact ((A.bounded q).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (boundedNorm A hq (inv_nonneg.mpr hwidth.le) hnorm) (norm_nonneg _))

/-- A lower bound on the ordinary energy of the filling alone, valid
in every bin of the moving attachment. -/
def fillingLower {b : Radius} (p : Body.Calibration b) (a : Cell) (τ : ℝ) : ℝ :=
  MovingFilling.target p a - a.scale ^ (-1 + 2 * τ : ℝ)

/-- The filling lower bound is at least a fixed positive multiple of
the reserve scale to the power `5/3`, minus one. -/
theorem fillingLower_scale {b : Radius} (p : Body.Calibration b) (a : Cell) {τ : ℝ}
    (hm : 0 < a.scaleIndex) (hτ : τ ≤ 1 / 2) :
    (((1 / 2 : ℝ) ^ 4 / Body.kappa p true) ^ (8 / 3 : ℝ)) * a.scale ^ (5 / 3 : ℝ) - 1 ≤
      fillingLower p a τ := by
  let L : ℝ := (1 / 2 : ℝ) ^ 4 / Body.kappa p true
  have hκ := kappa_pos p true
  have hL : 0 ≤ L := div_nonneg (by norm_num) hκ.le
  have hscale : 1 ≤ a.scale := one_le_pow₀ (by exact_mod_cast hm)
  have hscalePos : 0 < a.scale := zero_lt_one.trans_le hscale
  have hmid : (1 / 2 : ℝ) ^ 4 * a.scale ≤ a.mid :=
    (le_div_iff₀ hscalePos).mp (midpoint_ratio a hm).1
  have hcomp : L * a.scale ≤ a.mid / Body.kappa p true := by
    rw [show L * a.scale = ((1 / 2 : ℝ) ^ 4 * a.scale) / Body.kappa p true by dsimp [L]; ring]
    exact div_le_div_of_nonneg_right hmid hκ.le
  have ht : L ^ (8 / 3 : ℝ) * a.scale ^ (5 / 3 : ℝ) ≤ MovingFilling.target p a := by
    have hi := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hL hscalePos.le) hcomp (show (0 : ℝ) ≤ 8 / 3 by norm_num))
      hscalePos.le
    have hs : a.scale ^ (8 / 3 : ℝ) / a.scale = a.scale ^ (5 / 3 : ℝ) := calc
      _ = a.scale ^ (8 / 3 : ℝ) / a.scale ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hscalePos]; norm_num
    rw [Real.mul_rpow hL hscalePos.le, mul_div_assoc, hs] at hi
    exact hi
  exact sub_le_sub ht (Real.rpow_le_one_of_one_le_of_nonpos hscale (by linarith))

private theorem frequency_nonneg (c : Constants) (k : Space3) : 0 ≤ frequency c k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem bandSum_le_energy {n : ℕ} (k : Shell n) (I : Set ℝ) :
    Body.bandSum c k I ≤ Body.energy c k := by
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact frequency_nonneg c (k j)

private theorem filling_energy_le {n h l L : ℕ} (parts : Partition n h l L) (k : Shell L) :
    Body.energy c (fillingTuple parts k) ≤ Body.energy c k := by
  let g (i : Fin L) := frequency c (k i)
  change (∑ j : Fin l, g (parts (.inr (.inr j)))) ≤ ∑ i : Fin L, g i
  rw [← Equiv.sum_comp parts g, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ht : 0 ≤ ∑ j : Fin n, g (parts (.inl j)) :=
    Finset.sum_nonneg fun j _ => frequency_nonneg c (k (parts (.inl j)))
  have hh : 0 ≤ ∑ j : Fin h, g (parts (.inr (.inl j))) :=
    Finset.sum_nonneg fun j _ => frequency_nonneg c (k (parts (.inr (.inl j))))
  linarith

/-- In each ordinary shell with Lebesgue measure, every nonzero amplitude
from the actual attachment range has energy strictly above the filling
lower bound. This takes the filling bin from the same physical partition. -/
theorem range_wave_energy_lower (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {first : ℕ} (S : Supply p first C τ) (a : Cell)
    (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    {v : x.H.E} (hv : v ∈ range (attachment x S a)) (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L v k σ ≠ 0 →
      fillingLower p a τ < Body.energy c k := by
  unfold attachment at hv
  rw [dite_eq_left ⟨hfirst, hband⟩] at hv
  obtain ⟨u, rfl⟩ := hv
  let a' : ActiveCell a.scaleIndex := ⟨a, rfl, hband⟩
  let G := S.family a.scaleIndex hfirst
  let margin := S.margin a hfirst
  let ordered := MovingPhysicalBlocks.raw_blocks (first := first) x G a' (digits_pos _) margin
    (S.start.trans hfirst)
  filter_upwards [whole_support x G a' (digits_pos _) margin (Or.inl S.start) ordered L u]
    with k hk σ hne
  obtain ⟨n, l, _, parts, hs, _⟩ := hk σ hne
  obtain ⟨i, _, _, hb, _⟩ := hs.digit
  change Body.bandSum c (fillingTuple parts k) (Body.filling a.scale) ∈ G.bin a' i at hb
  have ht := ((G.bin_spec a' i).2.2 hb).2.1
  change |Body.bandSum c (fillingTuple parts k) (Body.filling a.scale) -
    MovingFilling.target p a| < a.scale ^ (-1 + 2 * τ : ℝ) at ht
  have hlow : fillingLower p a τ < Body.bandSum c (fillingTuple parts k) (Body.filling a.scale) := by
    unfold fillingLower
    linarith [(abs_lt.mp ht).1]
  exact hlow.trans_le ((bandSum_le_energy _ _).trans (filling_energy_le parts k))

/-- If the ordinary upper price edge is below the filling lower bound,
the ordinary price cut annihilates the original attachment. -/
theorem range_ordinary_energy_cut_zero (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {first : ℕ} (S : Supply p first C τ) (a : Cell)
    (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    {v : x.H.E} (hv : v ∈ range (attachment x S a))
    (t : Body.Trial) (R : ℝ) (hsep : R + energyWidth t R ≤ fillingLower p a τ) :
    x.F.energy.P (energyBand c t R) v = 0 := by
  let E := energyBand c t R
  have hE : MeasurableSet E := measurableSet_Icc
  have hmass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hfix : x.F.energy.P Eᶜ v = v := by
    apply energyProjection_of_shell x hE.compl v
    intro n
    filter_upwards [range_wave_energy_lower x S a hfirst hband hv n] with k hk σ hn
    rw [freeTotal_eq_mass_mul]
    intro he
    have he' : c.mass * Body.energy c k ≤ c.mass * (R + energyWidth t R) := he.2
    exact ((hsep.trans_lt (hk σ hn)).not_ge) (le_of_mul_le_mul_left he' hmass)
  have h := projection_add_compl x.F.energy hE v
  rw [hfix, add_eq_right] at h
  exact h

section Code

variable {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)

/-- The rejected part of the actual registered code in the ordinary
energy chart, as a bounded operator on the entire digit register. -/
def rejected (t : Body.Trial) (R : ℝ) : (Dits (digits a.scaleIndex)).E →L[ℂ] x.H.E :=
  (1 - x.F.energy.P (energyBand c t R)).comp
    ((spectralChart f).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (code S F a ha hfirst hband).toContinuousLinearMap)

theorem code_energy_loss_eq (hf : Assigned x f) (t : Body.Trial) (R : ℝ)
    (u : (Dits (digits a.scaleIndex)).E) :
    let v := x.J (code S F a ha hfirst hband u)
    ‖v - x.D.energy.P (energyBand c t R) v‖ = ‖rejected S F a ha hfirst hband t R u‖ := by
  dsimp only
  rw [energy_loss_eq, assigned_spectralChart x hf]
  rfl

/-- The uniform quantitative true-energy estimate is exactly an
operator norm estimate, with no factor depending on the number of digits. -/
theorem code_energy_loss_iff (hf : Assigned x f) (t : Body.Trial) (R : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ u : (Dits (digits a.scaleIndex)).E,
      let v := x.J (code S F a ha hfirst hband u)
      ‖v - x.D.energy.P (energyBand c t R) v‖ ≤ ε * ‖u‖) ↔
        ‖rejected S F a ha hfirst hband t R‖ ≤ ε := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro u
    exact (code_energy_loss_eq S F a ha hfirst hband hf t R u).symm.trans_le (h u)
  · intro h u
    dsimp only
    rw [code_energy_loss_eq S F a ha hfirst hband hf t R u]
    exact ((rejected S F a ha hfirst hband t R).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- A uniform centred graph residual on the actual digit image supplies
the operator norm estimate with its explicit dimensionful width. -/
theorem rejected_le_of_centered_graph (t : Body.Trial) (R : ℝ)
    (hwidth : 0 < energyWidth t R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgraph : ∀ u : (Dits (digits a.scaleIndex)).E,
      let v := spectralChart f (code S F a ha hfirst hband u)
      ∃ y, Graph x.F.energy.operator v y ∧ ‖y - (c.mass * R) • v‖ ≤ δ * ‖u‖) :
    ‖rejected S F a ha hfirst hband t R‖ ≤ δ / (c.mass * energyWidth t R) := by
  have hmass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hgap := mul_pos hmass hwidth
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hδ hgap.le)
  intro u
  let v := spectralChart f (code S F a ha hfirst hband u)
  obtain ⟨y, hy, hb⟩ := hgraph u
  have hE : energyBand c t R =
      Icc (c.mass * R - c.mass * energyWidth t R) (c.mass * R + c.mass * energyWidth t R) := by
    simp only [energyBand, mul_sub, mul_add]
  change ‖v - x.F.energy.P (energyBand c t R) v‖ ≤ _
  rw [hE]
  refine (loss_le_centered_graph x.F.energy hgap hy).trans ?_
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hgap.le)).trans_eq (by ring)

/-- When the momentum window contains the base patch, the same
ordinary-chart rejection is the exact joint price loss. -/
theorem code_price_loss_eq (hf : Assigned x f) (t : Body.Trial) (R : ℝ)
    (hpatch : ∀ z ∈ MovingDigitCode.patch a, ‖z.2‖ ≤ MovingDigitPriceLoss.momentumWidth t R)
    (u : (Dits (digits a.scaleIndex)).E) :
    let v := x.J (code S F a ha hfirst hband u)
    ‖v - x.C.charge.P (Body.priceCell (c := c) t R) v‖ =
      ‖rejected S F a ha hfirst hband t R u‖ := by
  dsimp only
  rw [MovingDigitPriceLoss.priceCell_projection, mul_apply_eq_comp,
    MovingDigitPriceLoss.installed_momentum_fixes S F a ha hfirst hband hf t R hpatch]
  exact code_energy_loss_eq S F a ha hfirst hband hf t R u

/-- Under this explicit separation, the ordinary rejected norm of the
original digit code is exactly the full register norm. -/
theorem code_raw_energy_loss_eq_norm (t : Body.Trial) (R : ℝ)
    (hsep : R + energyWidth t R ≤ fillingLower p a τ) (u : (Dits (digits a.scaleIndex)).E) :
    let v := code S F a ha hfirst hband u
    ‖v - x.F.energy.P (energyBand c t R) v‖ = ‖u‖ := by
  dsimp only
  rw [range_ordinary_energy_cut_zero x S a hfirst hband
    (MovingDigitCode.code_range_attachment S F a ha hfirst hband (mem_range_self u)) t R hsep,
    sub_zero, (code S F a ha hfirst hband).norm_map]

end Code


end QG.Scalar.Binding.MovingDigitTruePrice
