import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! A low-energy incident column has bounded occupation in each selected band
after dilation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The free-energy cap pays for the number of legs above the selected band
floor on the physical, dilated Fock carrier. -/
theorem broad_selected_band (c : Constants) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ l : ℝ in atTop, ∀ {B : ℝ}, 0 < B → B ≤ K*l →
      ∀ {V : Set Space3} (hV : MeasurableSet V), (∀ k ∈ V, B^(-(5/4):ℝ) ≤ frequency c k) →
      ∀ {v : completedHilbert.E}, (base c).F.energy.P (Iic (l^(1/2:ℝ))) v = v →
        ((relativeEntry_countBandNumber V hV).spectral completedSectors).P
          (Iic (⌊l⌋₊:ℝ)) (completedSectors.scaling l v) = completedSectors.scaling l v := by
  classical
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let C : ℝ := c.mass⁻¹ * K^(5/4:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop C]
    with l hl hLarge
  intro B hB hBK V hV hBand v hv
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let e := c.mass * B^(-(5/4):ℝ)
  have he : 0 < e := mul_pos hm (Real.rpow_pos_of_pos hB _)
  have hMin (k : Space3) (hk : k ∈ V) : e ≤ c.hbar * ‖k‖ := by
    rw [← mass_mul_frequency]
    exact mul_le_mul_of_nonneg_left (hBand k hk) hm.le
  have hPrice : l^(-(1/2):ℝ) / e ≤ l := calc
    _ = c.mass⁻¹ * (l^(-(1/2):ℝ) * B^(5/4:ℝ)) := by
      dsimp only [e]
      rw [Real.rpow_neg hB.le, div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ ≤ c.mass⁻¹ * (l^(-(1/2):ℝ) * (K*l)^(5/4:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le hBK (by norm_num))
          (Real.rpow_nonneg hl₀.le _)) (inv_nonneg.mpr hm.le)
    _ = C * l^(3/4:ℝ) := by
      dsimp only [C]
      rw [Real.mul_rpow hK.le hl₀.le]
      rw [show l^(-(1/2):ℝ) * (K^(5/4:ℝ) * l^(5/4:ℝ)) =
          K^(5/4:ℝ) * (l^(-(1/2):ℝ) * l^(5/4:ℝ)) by ring,
        ← Real.rpow_add hl₀, mul_assoc]
      norm_num
    _ ≤ l^(1/4:ℝ) * l^(3/4:ℝ) := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hl₀.le _)
    _ = l := by rw [← Real.rpow_add hl₀]; norm_num
  let E := (completedSectors.fock c.hbar).energy
  let w := completedSectors.scaling l v
  have hRatio : l^(-(1/2):ℝ) * l = l^(1/2:ℝ) := by
    rw [← Real.rpow_add_one hl₀.ne']
    norm_num
  have hSymbol : (fun t : ℝ => ind (Iic (l^(-(1/2):ℝ))) (t/l)) =
      ind (Iic (l^(1/2:ℝ))) := by
    funext t
    simp only [ind, indicator, mem_Iic, div_le_iff₀ hl₀, Pi.one_apply, hRatio]
  have hFixed : E.P (Iic (l^(-(1/2):ℝ))) w = w := by
    have hGate := moving_free_energy_gate_dilation c completedSectors hl₀
      (indBB (measurableSet_Iic (a := l^(-(1/2):ℝ)))) v
    change E.P (Iic (l^(1/2:ℝ))) v = v at hv
    change E.bounded (ind (Iic (l^(-(1/2):ℝ)))) w =
      completedSectors.scaling l (E.bounded (fun t => ind (Iic (l^(-(1/2):ℝ))) (t/l)) v) at hGate
    rw [hSymbol, boundedInd E measurableSet_Iic, boundedInd E measurableSet_Iic, hv] at hGate
    exact hGate
  let A := relativeEntry_countBandNumber V hV
  change (A.spectral completedSectors).P (Iic (⌊l⌋₊:ℝ)) w = w
  apply completedSectors.ext
  intro n
  have hWave := (ShellObservable.charge c.hbar).spectral_event completedSectors
    (Prod.fst ⁻¹' Iic (l^(-(1/2):ℝ))) (measurable_fst measurableSet_Iic) n w
  change completedSectors.wave n (E.P (Iic (l^(-(1/2):ℝ))) w) =ᵐ[volume]
    fun k => if (freeTotal c.hbar k).1 ≤ l^(-(1/2):ℝ) then completedSectors.wave n w k else 0 at hWave
  rw [hFixed] at hWave
  filter_upwards [A.spectral_event completedSectors _ measurableSet_Iic n w, hWave]
    with k hk hEnergy
  rw [hk]
  by_cases hz : completedSectors.wave n w k = 0
  · simp only [hz, ite_self]
  · have hCap : (freeTotal c.hbar k).1 ≤ l^(-(1/2):ℝ) := by
      by_contra h
      exact hz (hEnergy.trans (ite_eq_right h))
    have hCount : A.value n k ≤ l := by
      apply le_trans _ hPrice
      apply (le_div_iff₀ he).2
      rw [mul_comm]
      exact (relativeEntry_countBand_energy c.quantum.le hV hMin k).trans hCap
    let m := (Finset.univ.filter fun i : Fin n => k i ∈ V).card
    have hValue : A.value n k = (m:ℝ) := by
      simp only [A, m, relativeEntry_countBandNumber, Finset.sum_boole]
    refine ite_eq_left ?_
    rw [mem_Iic, hValue]
    rw [hValue] at hCount
    exact Nat.cast_le.mpr (Nat.le_floor hCount)

end QG.Scalar.Dynamics.Radiation
