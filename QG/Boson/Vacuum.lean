import QG.Boson.Cone
import QG.Recognition.ScalarLaws

/-! The joint vacuum, the simple zero of the maximal energy graph and
the spatial point spectrum. No linearity of chosen representatives is
needed. Use the inner product on the full sum to identify vectors. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {hbar : ℝ} {n : ℕ}

theorem zero_amplitude : Amplitude 0 := by
  refine ⟨fun _ => MemLp.zero, ae_of_all _ fun _ => ?_⟩
  simp [Screen]

theorem empty_inner (f g : Sector 0) :
    sectorInner f g = conj (f 0 default) * g 0 default := by
  rw [sectorInner, Measure.volume_pi_eq_dirac (0 : Shell 0), integral_dirac,
    Finset.sum_eq_single_of_mem (default : Spins 0) (Finset.mem_univ _)]
  exact fun i _ h => False.elim (h (Subsingleton.elim _ _))

variable (F : Fock H hbar)

theorem vacuum_empty : F.wave 0 F.o 0 default = 1 := by
  have h := F.exponential 0 zero_amplitude 0
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at h
  have he : F.wave 0 (F.expVec 0) 0 = exponentialSector 0 0 0 := h
  rw [Fock.o, he]
  simp [exponentialSector]

theorem vacuum_positive (hn : n ≠ 0) : F.wave n F.o =ᵐ[volume] 0 := by
  apply (F.exponential 0 zero_amplitude n).trans
  refine ae_of_all _ fun k => funext fun i => ?_
  simp [exponentialSector, hn]

theorem inner_empty (v w : H.E) (hw : ∀ m, m ≠ 0 → F.wave m w =ᵐ[volume] 0) :
    ⟪v,w⟫_ℂ = conj (F.wave 0 v 0 default) * F.wave 0 w 0 default := by
  rw [← (F.inner v w).tsum_eq, tsum_eq_single 0, empty_inner]
  intro m hm
  apply integral_eq_zero_of_ae
  filter_upwards [hw m hm] with k hk
  simp [hk]

theorem vacuum_unit : ⟪F.o,F.o⟫_ℂ = 1 := by
  rw [inner_empty F _ _ (fun _ => vacuum_positive F), vacuum_empty, map_one, mul_one]

theorem vacuum_line (v : H.E) (hv : ∀ m, m ≠ 0 → F.wave m v =ᵐ[volume] 0) :
    v = ⟪F.o,v⟫_ℂ • F.o := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_smul_right, inner_empty F w v hv, inner_empty F F.o v hv,
    inner_empty F w F.o (fun _ => vacuum_positive F), vacuum_empty, map_one, one_mul, mul_one,
    mul_comm]

theorem vacuum_charge_ae : ∀ᵐ p ∂F.charge.law F.o, p = 0 := by
  rw [ae_iff]
  apply (lawZero F.charge (measurableSet_singleton (0 : Four)).compl F.o).mpr
  apply wave_eq_zero F
  intro m
  by_cases hm : m = 0
  · subst m
    filter_upwards [F.particles _ (measurableSet_singleton (0 : Four)).compl 0 F.o] with k hk
    simpa [freeTotal] using hk
  filter_upwards [F.particles _ (measurableSet_singleton (0 : Four)).compl m F.o,
    vacuum_positive F hm] with k hk hv
  simpa [hv] using hk

theorem vacuum_character (a : Four) : F.charge.bounded (character hbar a) F.o = F.o := by
  apply (boundedCongr F.charge (charBB _ _) bbOne _).trans (boundedOne _ _)
  filter_upwards [vacuum_charge_ae F] with p hp
  simp [hp, character]

theorem vacuum_energy : Graph F.energy.operator F.o 0 := by
  apply (graphZero _ Complex.measurable_ofReal).mpr
  have ha : ∀ᵐ t ∂F.energy.law F.o, t = 0 := by
    rw [ae_iff]
    apply (lawZero _ (measurableSet_singleton (0 : ℝ)).compl F.o).mpr
    rw [F.totalEnergy _ (measurableSet_singleton _).compl]
    apply (lawZero _ (measurable_fst (measurableSet_singleton _).compl) _).mp
    change F.charge.law F.o {p | ¬ p.1 = 0} = 0
    rw [← ae_iff]
    filter_upwards [vacuum_charge_ae F] with p hp
    simp [hp]
  filter_upwards [ha] with t ht
  simp [ht]

theorem positive_energy_ae (hh : 0 < hbar) (hn : n ≠ 0) :
    ∀ᵐ k : Shell n ∂volume, 0 < (freeTotal hbar k).1 := by
  let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure Space3)) j 0] with k hk
  rw [freeTotal_time]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg hh.le (norm_nonneg _))
    ⟨j, Finset.mem_univ j, mul_pos hh (norm_pos_iff.mpr hk)⟩

theorem vacuum_of_event {s : Set Four} (hs : MeasurableSet s)
    (hz : ∀ m, m ≠ 0 → ∀ᵐ k : Shell m ∂volume, freeTotal hbar k ∉ s)
    {v : H.E} (hv : F.charge.P s v = v) : v = ⟪F.o,v⟫_ℂ • F.o := by
  apply vacuum_line
  intro m hm
  filter_upwards [F.particles s hs m v, hz m hm] with k hk he
  simpa [hv, he] using hk

theorem energy_unique (hh : 0 < hbar) (v : H.E) (hv : Graph F.energy.operator v 0) :
    ∃ s : ℂ, v = s • F.o := by
  have ha := (graphZero F.energy Complex.measurable_ofReal).mp hv
  have hfix : F.energy.P {0} v = v := by
    apply projectionFixed _ (measurableSet_singleton _)
    filter_upwards [ha] with x hx
    exact Complex.ofReal_eq_zero.mp hx
  rw [F.totalEnergy _ (measurableSet_singleton _)] at hfix
  refine ⟨_, vacuum_of_event F (measurable_fst (measurableSet_singleton _)) ?_ hfix⟩
  intro m hm
  filter_upwards [positive_energy_ae hh hm] with k hk
  exact ne_of_gt hk

end QG.Boson
