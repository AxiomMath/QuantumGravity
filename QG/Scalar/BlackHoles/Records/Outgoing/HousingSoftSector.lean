import QG.ScalarModel.BlackHoles.Admission
import QG.Boson.Diagonal
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph
import QG.Recognition.NecessaryContinuity
import QG.Boson.Vacuum
import QG.Canonical.BlackHoles.AffineLaunch
import QG.Spectral.Calculus

/-! The entire low-frequency, number-cut soft sector of the actual field. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Boson Recognition QG.Scalar.Scattering QG.Spectral

variable {c : Constants} (x : Realized c) (R ζ : ℝ)

private def softSectors : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def softAllowed (n : ℕ) (k : Shell n) : Prop :=
  n ≤ 2 * ⌈loan ζ R⌉₊ ∧ ∀ i, frequency c (k i) ≤ 3 * bandwidth R

private theorem softAllowed_measurable (n : ℕ) :
    MeasurableSet {k : Shell n | softAllowed (c := c) R ζ n k} := by
  have h (i : Fin n) : Measurable (fun k : Shell n => frequency c (k i)) := by
    unfold frequency
    fun_prop
  rw [show {k : Shell n | softAllowed (c := c) R ζ n k} =
    {k : Shell n | n ≤ 2 * ⌈loan ζ R⌉₊} ∩
      ⋂ i : Fin n, {k : Shell n | frequency c (k i) ≤ 3 * bandwidth R} by
        ext k
        simp only [softAllowed, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]]
  have hn : MeasurableSet {k : Shell n | n ≤ 2 * ⌈loan ζ R⌉₊} := by
    by_cases hcap : n ≤ 2 * ⌈loan ζ R⌉₊ <;> simp [hcap]
  exact hn.inter (MeasurableSet.iInter fun i => measurableSet_le (h i) measurable_const)

private theorem softAllowed_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    softAllowed (c := c) R ζ n (k ∘ σ) ↔ softAllowed (c := c) R ζ n k := by
  refine and_congr_right fun _ => ?_
  exact ⟨fun h i => by simpa only [Function.comp_apply, σ.apply_symm_apply] using h (σ.symm i),
    fun h i => h (σ i)⟩

private def softShellObservable : ShellObservable Bool where
  value n k := decide (softAllowed (c := c) R ζ n k)
  measurable n := by
    have he : (fun k : Shell n => decide (softAllowed (c := c) R ζ n k)) =
        fun k => if softAllowed (c := c) R ζ n k then true else false := by
      funext k
      by_cases hk : softAllowed (c := c) R ζ n k <;> simp [hk]
    rw [he]
    exact measurable_const.ite (softAllowed_measurable R ζ n) measurable_const
  perm n σ k := by rw [decide_eq_decide.mpr (softAllowed_perm R ζ n σ k)]

/-- Projection onto the full soft list, for all Cartesian spin components
and every soft particle count through the prescribed cut. -/
def housingSoftProjector : Op x.H :=
  ((softShellObservable (c := c) R ζ).spectral (softSectors x)).P {true}

theorem housingSoftProjector_wave (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (housingSoftProjector x R ζ v) k =
      if softAllowed (c := c) R ζ n k then x.F.wave n v k else 0 := by
  filter_upwards [(softShellObservable (c := c) R ζ).spectral_event
    (softSectors x) {true} (measurableSet_singleton true) n v] with k hk
  simpa only [housingSoftProjector, softSectors, softShellObservable, Set.mem_singleton_iff,
    decide_eq_true_eq] using hk

private theorem softAllowed_iff (n : ℕ) (k : Shell n) :
    ¬ softAllowed (c := c) R ζ n k ↔
      2 * ⌈loan ζ R⌉₊ < n ∨ ∃ i, 3 * bandwidth R < frequency c (k i) := by
  unfold softAllowed
  rw [not_and_or]
  simp only [not_le, not_forall]

theorem housingSoftProjector_fixed (v : x.H.E) :
    housingSoftProjector x R ζ v = v ↔ soft x R ζ v := by
  constructor
  · intro hv n
    filter_upwards [housingSoftProjector_wave x R ζ v n] with k hk h
    rw [hv, ite_eq_right ((softAllowed_iff R ζ n k).mpr h)] at hk
    exact hk
  · intro hv
    apply wave_extensionality x.F
    intro n
    filter_upwards [housingSoftProjector_wave x R ζ v n, hv n] with k hk h
    by_cases hl : softAllowed (c := c) R ζ n k
    · rwa [ite_eq_left hl] at hk
    · rw [ite_eq_right hl] at hk
      exact hk.trans (h ((softAllowed_iff R ζ n k).mp hl)).symm

theorem housingSoftProjector_star : IsStarProjection (housingSoftProjector x R ζ) := by
  let S := (softShellObservable (c := c) R ζ).spectral (softSectors x)
  have h : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
  refine ⟨?_, S.symm _ h⟩
  change S.P {true} * S.P {true} = S.P {true}
  rw [← S.inter _ _ h h, inter_self]

private def housingSoftSubspace : Submodule ℂ x.H.E :=
  (housingSoftProjector x R ζ - 1).ker

private instance housingSoftSubspace_complete : CompleteSpace (housingSoftSubspace x R ζ) :=
  (ContinuousLinearMap.isClosed_ker _).isComplete.completeSpace_coe

/-- The Hilbert factor consisting of the actual soft field states. -/
abbrev housingSoftSpace : Hilbert where
  E := housingSoftSubspace x R ζ

def housingSoftIso : Iso (housingSoftSpace x R ζ) x.H where
  toLinearMap := (housingSoftSubspace x R ζ).subtype
  norm_map' _ := rfl

theorem housingSoftIso_range :
    Set.range (housingSoftIso x R ζ) = {v | soft x R ζ v} := by
  ext v
  change _ ↔ soft x R ζ v
  rw [← housingSoftProjector_fixed]
  constructor
  · rintro ⟨w, rfl⟩
    exact sub_eq_zero.mp w.property
  · intro hv
    exact ⟨⟨v, sub_eq_zero.mpr hv⟩, rfl⟩

theorem housingSoft_vacuum_mem : soft x R ζ x.o := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact ae_of_all _ (fun k h => ((softAllowed_iff R ζ 0 k).mpr h
      ⟨Nat.zero_le _, fun i => Fin.elim0 i⟩).elim)
  · rw [show x.o = x.F.o from x.Q.vacuum]
    exact (vacuum_positive x.F hn).mono fun _ hk _ => hk

def housingSoftVacuum : (housingSoftSpace x R ζ).E :=
  ⟨x.o, sub_eq_zero.mpr ((housingSoftProjector_fixed x R ζ x.o).mpr
    (housingSoft_vacuum_mem x R ζ))⟩

theorem housingSoftIso_vacuum : housingSoftIso x R ζ (housingSoftVacuum x R ζ) = x.o :=
  rfl

private def softEnergySymbol (n : ℕ) (k : Shell n) : ℝ :=
  if softAllowed (c := c) R ζ n k then ∑ i, frequency c (k i) else 0

private def softEnergyObservable : ShellObservable ℝ where
  value := softEnergySymbol (c := c) R ζ
  measurable n := by
    unfold softEnergySymbol
    apply Measurable.ite (softAllowed_measurable R ζ n) _ measurable_const
    unfold frequency
    fun_prop
  perm n σ k := by
    unfold softEnergySymbol
    rw [if_congr (softAllowed_perm R ζ n σ k)]
    · exact Equiv.sum_comp σ (fun i => frequency c (k i))
    · rfl

/-- The uniform mass-unit energy at the full soft number and frequency cut. -/
def softEnergyBound : ℝ := (2 * ⌈loan ζ R⌉₊ : ℕ) * (3 * bandwidth R)

theorem softEnergyBound_nonneg (hR : 0 < R) : 0 ≤ softEnergyBound R ζ :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
    (div_nonneg (sq_nonneg _) hR.le))

private theorem softEnergySymbol_bounds (hR : 0 < R) (n : ℕ) (k : Shell n) :
    softEnergySymbol (c := c) R ζ n k ∈ Icc 0 (softEnergyBound R ζ) := by
  unfold softEnergySymbol
  split_ifs with h
  · refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg
      (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
    calc
      _ ≤ ∑ _ : Fin n, (3 * bandwidth R) := Finset.sum_le_sum fun i _ => h.2 i
      _ = (n : ℝ) * (3 * bandwidth R) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1)
        (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le))
  · exact ⟨le_rfl, softEnergyBound_nonneg R ζ hR⟩

private def softEnergyClip (e : ℝ) : ℂ := (max 0 (min (softEnergyBound R ζ) e) : ℝ)

private theorem softEnergyClip_borel (hR : 0 < R) :
    IsBoundedBorel (softEnergyClip R ζ) := by
  refine ⟨by unfold softEnergyClip; fun_prop, softEnergyBound R ζ, fun e => ?_⟩
  rw [softEnergyClip, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le (softEnergyBound_nonneg R ζ hR) (min_le_left _ _)

/-- Bounded soft energy on the original carrier, in mass units.
It sends every out-of-cut component to zero. -/
def housingSoftFieldEnergy : Op x.H :=
  ((softEnergyObservable (c := c) R ζ).spectral (softSectors x)).bounded
    (softEnergyClip R ζ)

private theorem housingSoftFieldEnergy_wave (hR : 0 < R) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (housingSoftFieldEnergy x R ζ v) k =
      (softEnergySymbol (c := c) R ζ n k : ℂ) • x.F.wave n v k := by
  filter_upwards [(softEnergyObservable (c := c) R ζ).spectral_bounded (softSectors x)
    (softEnergyClip_borel R ζ hR) n v] with k hk
  have h := softEnergySymbol_bounds (c := c) R ζ hR n k
  simpa only [softEnergyObservable, softSectors, housingSoftFieldEnergy, softEnergyClip,
    min_eq_right h.2, max_eq_right h.1] using hk

theorem housingSoftFieldEnergy_soft (hR : 0 < R) (v : x.H.E) :
    soft x R ζ (housingSoftFieldEnergy x R ζ v) := by
  intro n
  filter_upwards [housingSoftFieldEnergy_wave x R ζ hR n v] with k hk h
  have hs := (softAllowed_iff R ζ n k).mpr h
  rw [hk, softEnergySymbol, ite_eq_right hs, Complex.ofReal_zero, zero_smul]

theorem housingSoftFieldEnergy_norm (hR : 0 < R) :
    ‖housingSoftFieldEnergy x R ζ‖ ≤ softEnergyBound R ζ :=
  boundedNorm _ (softEnergyClip_borel R ζ hR) (softEnergyBound_nonneg R ζ hR) fun e => by
    rw [softEnergyClip, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (softEnergyBound_nonneg R ζ hR) (min_le_left _ _)

/-- The ordinary soft Hamiltonian required by `HousingTensor`. -/
def housingSoftEnergy (hR : 0 < R) : Op (housingSoftSpace x R ζ) :=
  ((housingSoftFieldEnergy x R ζ).comp (housingSoftIso x R ζ).toContinuousLinearMap).codRestrict
    (housingSoftSubspace x R ζ) (fun _v => sub_eq_zero.mpr
      ((housingSoftProjector_fixed x R ζ _).mpr (housingSoftFieldEnergy_soft x R ζ hR _)))

theorem housingSoftEnergy_norm (hR : 0 < R) :
    ‖housingSoftEnergy x R ζ hR‖ ≤ softEnergyBound R ζ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (softEnergyBound_nonneg R ζ hR)
  intro v
  change ‖housingSoftFieldEnergy x R ζ (housingSoftIso x R ζ v)‖ ≤ _
  exact ((housingSoftFieldEnergy x R ζ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (housingSoftFieldEnergy_norm x R ζ hR) (by simp))

theorem housingSoftIso_physicalVacuum {f : Factors x} (hf : Assigned x f) :
    x.J (housingSoftIso x R ζ (housingSoftVacuum x R ζ)) = x.o := by
  rw [housingSoftIso_vacuum]
  calc
    x.J x.o = x.J x.F.o := congrArg x.J x.Q.vacuum
    _ = x.o := (x.J.symm_apply_eq.mp (QG.Canonical.BH.assignedCutGround hf)).symm

private theorem mass_mul_length (c : Constants) : c.mass * c.length = c.hbar := by
  unfold Constants.mass Constants.length
  rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
    show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
    Real.sqrt_sq c.quantum.le]

theorem housingSoftEnergy_graph (hR : 0 < R) (v : (housingSoftSpace x R ζ).E) :
    Graph x.F.energy.operator (housingSoftIso x R ζ v)
      (c.mass • housingSoftIso x R ζ (housingSoftEnergy x R ζ hR v)) := by
  let u := housingSoftIso x R ζ v
  let w := housingSoftFieldEnergy x R ζ u
  have hu : soft x R ζ u := (housingSoftProjector_fixed x R ζ u).mp (sub_eq_zero.mp v.property)
  change Graph (x.F.energy.mult freq) u (c.mass • w)
  apply (fock_energy_graph_wave x.F freqMeas _ _).mpr
  intro n
  have hmul := (softSectors x).wave_smul n (c.mass : ℂ) w
  change x.F.wave n ((c.mass : ℂ) • w) =ᵐ[volume] fun k => (c.mass : ℂ) • x.F.wave n w k at hmul
  rw [Complex.coe_smul] at hmul
  filter_upwards [hmul, housingSoftFieldEnergy_wave x R ζ hR n u, hu n] with k hk hw hs
  rw [hk, hw, smul_smul, ← Complex.ofReal_mul]
  by_cases h : softAllowed (c := c) R ζ n k
  · have he : c.mass * softEnergySymbol (c := c) R ζ n k = (freeTotal c.hbar k).1 := by
      rw [softEnergySymbol, ite_eq_left h, freeTotal_time, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [frequency, ← mul_assoc, mass_mul_length]
    rw [he]
    rfl
  · rw [hs ((softAllowed_iff R ζ n k).mp h), smul_zero, smul_zero]

/-- The whole soft space lies in the literal number spectral interval,
with no restriction on idle degrees of freedom in the allowed sectors. -/
theorem housingSoft_count_cut (v : x.H.E) (hv : soft x R ζ v) :
    x.F.number.P (Icc 0 (↑(2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ)) v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.count _ measurableSet_Icc n v, hv n] with k hk hs
  rw [hk]
  by_cases hn : n ≤ 2 * ⌈loan ζ R⌉₊
  · exact ite_eq_left ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hn⟩
  · have hnot : (n : ℝ) ∉ Icc 0 (↑(2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) :=
      fun h => hn (Nat.cast_le.mp h.2)
    rw [ite_eq_right hnot, hs (Or.inl (lt_of_not_ge hn))]

/-- The actual number graph on the soft cut admits any measurable
weight bounded there, with the exact cutoff norm and no dimension factor. -/
theorem housingSoft_countWeight_graph (v : x.H.E) (hv : soft x R ζ v)
    {f : ℝ → ℂ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ e ∈ Icc 0 (↑(2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ), ‖f e‖ ≤ B) :
    ∃ w, Graph (x.F.number.mult f) v w ∧ ‖w‖ ≤ B * ‖v‖ := by
  let I := Icc (0 : ℝ) (↑(2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ)
  let g := I.indicator f
  have hg : IsBoundedBorel g := ⟨hf.indicator measurableSet_Icc, B, fun e => by
    by_cases he : e ∈ I
    · rw [show g e = f e from Set.indicator_of_mem he f]
      exact hb e he
    · rw [show g e = 0 from Set.indicator_of_notMem he f, norm_zero]
      exact hB⟩
  have hz : x.F.number.P Iᶜ v = 0 := by
    apply wave_eq_zero x.F
    intro n
    filter_upwards [x.F.count Iᶜ measurableSet_Icc.compl n v, hv n] with k hk hs
    rw [hk]
    by_cases hn : n ≤ 2 * ⌈loan ζ R⌉₊
    · have hI : (n : ℝ) ∈ I := ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hn⟩
      exact ite_eq_right (not_not_intro hI)
    · simp [hs (Or.inl (lt_of_not_ge hn))]
  have hfg : f =ᵐ[x.F.number.law v] g := by
    filter_upwards [show ∀ᵐ e ∂x.F.number.law v, e ∈ I from
      ae_iff.mpr ((lawZero _ measurableSet_Icc.compl v).mpr hz)] with e he
    exact (Set.indicator_of_mem he f).symm
  refine ⟨x.F.number.bounded g v, (graphCongr _ hf hg.1 hfg).mpr (graphBounded _ hg v), ?_⟩
  exact ((x.F.number.bounded g).le_opNorm v).trans <|
    mul_le_mul_of_nonneg_right (boundedNorm _ hg hB (fun e => by
      by_cases he : e ∈ I
      · rw [show g e = f e from Set.indicator_of_mem he f]
        exact hb e he
      · rw [show g e = 0 from Set.indicator_of_notMem he f, norm_zero]
        exact hB)) (norm_nonneg _)

theorem housingSoft_localizationWeight (v : x.H.E) (hv : soft x R ζ v) :
    ∃ w, Graph (x.F.number.mult fun n => ((1 + n) ^ (3 / 2 : ℝ) : ℝ)) v w ∧
      ‖w‖ ≤ (1 + (↑(2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * ‖v‖ := by
  apply housingSoft_countWeight_graph x R ζ v hv (by fun_prop) (by positivity)
  intro e he
  have hlo : 0 ≤ 1 + e := by linarith [he.1]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlo _)]
  exact Real.rpow_le_rpow hlo (by linarith [he.2]) (by norm_num)

/-- A column supported away from the all-low-frequency configurations is
orthogonal to every state of the soft factor, including mixed spins. -/
theorem housingSoft_inner_eq_zero_of_high (v w : x.H.E)
    (hv : ∀ n, ∀ᵐ k : Shell n ∂volume,
      (∀ i, frequency c (k i) ≤ 3 * bandwidth R) → x.F.wave n v k = 0)
    (hw : soft x R ζ w) :
    ⟪v, w⟫_ℂ = 0 := by
  apply (x.F.inner _ _).unique
  suffices hs : ∀ n, sectorInner (x.F.wave n v) (x.F.wave n w) = 0 by
    simpa only [hs] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  intro n
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [hv n, hw n] with k hvk hwk
  by_cases h : ∀ i, frequency c (k i) ≤ 3 * bandwidth R
  · simp [hvk h]
  · have hhigh : ∃ i, 3 * bandwidth R < frequency c (k i) := by
      simpa only [not_forall, not_le] using h
    simp [hwk (Or.inr hhigh)]

end QG.Scalar.Records
