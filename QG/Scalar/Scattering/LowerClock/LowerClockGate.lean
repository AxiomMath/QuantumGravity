import QG.Canonical.LowerClock
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The lower-clock count gate on the realized energy and occupation waves. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Canonical.LowerClock
open ScalarModel QG.Scalar.Scattering

variable {c : Constants} (x : Realized c) (B : ℝ)

def energySlice (c : Constants) (B : ℝ) (n : ℕ) : Set ℝ :=
  {e | 0 < e ∧ e < B ∧ (n : ℝ) ≤ Real.sqrt (Real.log (c.mass / e))}

theorem energySlice_measurable (n : ℕ) : MeasurableSet (energySlice c B n) := by
  exact measurableSet_lt measurable_const measurable_id |>.inter
    ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.const_div c.mass).log.sqrt))

/-- At positive count the logarithmic bound is a closed upper cap on energy. -/
theorem energySlice_eq (n : ℕ) (hn : 0 < n) :
    energySlice c B n = Set.Ioo 0 B ∩ Set.Iic (c.mass * Real.exp (-((n : ℝ) ^ 2))) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  ext e
  change (0 < e ∧ e < B ∧ (n : ℝ) ≤ Real.sqrt (Real.log (c.mass / e))) ↔
    (0 < e ∧ e < B) ∧ e ≤ c.mass * Real.exp (-((n : ℝ) ^ 2))
  by_cases he : 0 < e
  · have hlog : (n : ℝ) ≤ Real.sqrt (Real.log (c.mass / e)) ↔
        (n : ℝ) ^ 2 ≤ Real.log (c.mass / e) := by
      constructor
      · intro h
        have hl := Real.sqrt_pos.mp (hn'.trans_le h)
        calc
          (n : ℝ) ^ 2 ≤ Real.sqrt (Real.log (c.mass / e)) ^ 2 :=
            pow_le_pow_left₀ hn'.le h 2
          _ = Real.log (c.mass / e) := Real.sq_sqrt hl.le
      · intro h
        exact (Real.le_sqrt hn'.le (le_trans (sq_nonneg _) h)).mpr h
    have hcap : (n : ℝ) ^ 2 ≤ Real.log (c.mass / e) ↔
        e ≤ c.mass * Real.exp (-((n : ℝ) ^ 2)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (Real.exp_pos _), ← Real.exp_le_exp, Real.exp_log (div_pos hm he),
        le_div_iff₀ he, mul_comm (Real.exp _) e]
    simp only [he, true_and, hlog, hcap]
  · simp [he]

/-- On the actual gate any fixed exponential count weight is bounded after
multiplication by an arbitrarily small positive power of the scaled energy. -/
theorem gate_count_energy_bound {n : ℕ} {e b δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (he : e ∈ energySlice c B n) :
    Real.exp (b * n) * (e / c.mass) ^ δ ≤ Real.exp (b ^ 2 / (4 * δ)) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  rw [energySlice_eq B n hn] at he
  have hscale : e / c.mass ≤ Real.exp (-((n : ℝ) ^ 2)) :=
    (div_le_iff₀ hm).mpr (he.2.trans_eq (mul_comm _ _))
  calc
    _ ≤ Real.exp (b * n) * Real.exp (-((n : ℝ) ^ 2)) ^ δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg he.1.1.le hm.le) hscale hδ.le)
        (Real.exp_pos _).le
    _ = Real.exp (b * n + -((n : ℝ) ^ 2) * δ) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr
      nlinarith only [sq_nonneg (2 * δ * (n : ℝ) - b)]

private def gateSet (c : Constants) (B : ℝ) : Set (ℝ × ℕ) :=
  {p | 2 ≤ p.2 ∧ p.1 ∈ energySlice c B p.2}

private theorem gateSet_measurable : MeasurableSet (gateSet c B) := by
  have h : gateSet c B = ⋃ n : ℕ, if 2 ≤ n then energySlice c B n ×ˢ {n} else ∅ := by
    ext ⟨e, n⟩
    simp only [gateSet, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hn, he⟩
      exact ⟨n, by simp [hn, he]⟩
    · rintro ⟨m, hm⟩
      split_ifs at hm with h
      · have hnm : n = m := hm.2
        subst m
        exact ⟨h, hm.1⟩
      · exact hm.elim
  rw [h]
  exact MeasurableSet.iUnion fun n => by
    split_ifs
    · exact (energySlice_measurable (c := c) B n).prod (measurableSet_singleton n)
    · exact MeasurableSet.empty

private def energyOccupation (c : Constants) : Boson.ShellObservable (ℝ × ℕ) where
  value n k := ((freeTotal c.hbar k).1, n)
  measurable n := (measurable_fst.comp ((Boson.ShellObservable.charge c.hbar).measurable n)).prodMk
    measurable_const
  perm n σ k := congrArg (fun q : Four => (q.1, n))
    ((Boson.ShellObservable.charge c.hbar).perm n σ k)

private def sectors : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The joint projection includes every occupation admitted by the physical gate. -/
def gate : Op x.H :=
  ((energyOccupation c).spectral (sectors x)).P (gateSet c B)

theorem gate_wave (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (gate x B v) k =
      if 2 ≤ n ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n then x.F.wave n v k else 0 := by
  filter_upwards [(energyOccupation c).spectral_event (sectors x) _ (gateSet_measurable (c := c) B)
    n v] with k hk
  by_cases h : 2 ≤ n ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n <;>
    simpa [gate, sectors, gateSet, energyOccupation, h] using hk

theorem gate_isSelfAdjoint : IsSelfAdjoint (gate x B) :=
  ((energyOccupation c).spectral (sectors x)).symm _ (gateSet_measurable (c := c) B)

theorem gate_mul_self : gate x B * gate x B = gate x B := by
  unfold gate
  rw [← ((energyOccupation c).spectral (sectors x)).inter _ _
    (gateSet_measurable (c := c) B) (gateSet_measurable (c := c) B), Set.inter_self]

private theorem energy_wave {E : Set ℝ} (hE : MeasurableSet E) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P E v) k =
      if (freeTotal c.hbar k).1 ∈ E then x.F.wave n v k else 0 := by
  rw [x.F.totalEnergy E hE]
  exact x.F.particles _ (measurable_fst hE) n v

private theorem wave_sum {ι : Type*} (s : Finset ι) (f : ι → x.H.E) (n : ℕ) :
    x.F.wave n (∑ i ∈ s, f i) =ᵐ[volume] ∑ i ∈ s, x.F.wave n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul, sectors] using (sectors x).wave_smul n 0 (0 : x.H.E)
  | insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    exact ((sectors x).wave_add n _ _).trans (EventuallyEq.rfl.add hs)

/-- The canonical finite test cut selects the same shell event and additionally
removes occupations above the test count. -/
theorem cut_wave (N n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (cut x B N v) k =
      if n ∈ Finset.Icc 2 N ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n then
        x.F.wave n v k else 0 := by
  classical
  let A := fun m : ℕ => x.F.number.P {(m : ℝ)} (x.F.energy.P (energySlice c B m) v)
  have hcut : cut x B N v = ∑ m ∈ Finset.Icc 2 N, A m := by
    simp only [cut, sum_apply, mul_apply_eq_comp, A, energySlice]
  rw [hcut]
  have hterm (m : ℕ) : ∀ᵐ k ∂volume, x.F.wave n (A m) k =
      if m = n ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n then x.F.wave n v k else 0 := by
    filter_upwards [x.F.count {(m : ℝ)} (measurableSet_singleton _) n
      (x.F.energy.P (energySlice c B m) v),
      energy_wave x (energySlice_measurable (c := c) B m) n v] with k hm he
    rw [show x.F.wave n (A m) k = _ from hm, he]
    rcases eq_or_ne m n with rfl | h
    · simp
    · simp [h, Ne.symm h]
  filter_upwards [wave_sum x (Finset.Icc 2 N) A n,
    (Filter.eventually_all_finset (Finset.Icc 2 N)).mpr (fun m _ => hterm m)] with k hs ht
  rw [hs, Finset.sum_apply]
  rw [Finset.sum_congr rfl ht]
  simp only [ite_and, Finset.sum_ite_eq']

/-- The finite test cut is the physical gate after the actual number cutoff. -/
theorem cut_apply_eq_gate (N : ℕ) (v : x.H.E) :
    cut x B N v = gate x B (x.F.number.P (Set.Iic (N : ℝ)) v) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [cut_wave x B N n v, gate_wave x B n (x.F.number.P (Set.Iic (N : ℝ)) v),
    x.F.count (Set.Iic (N : ℝ)) measurableSet_Iic n v] with k hcut hgate hn
  rw [hcut, hgate, hn]
  simp only [Finset.mem_Icc, Set.mem_Iic, Nat.cast_le]
  split_ifs <;> simp_all

theorem cut_eq_gate_of_finiteCount {N : ℕ} {v : x.H.E} (hv : finiteCount x N v) :
    cut x B N v = gate x B v := by
  rw [cut_apply_eq_gate, hv]

/-- Away from zero energy the gate has a finite occupation ceiling, even
when the input vector has arbitrarily many occupied sectors. -/
theorem gate_eq_cut_on_energy_floor (N : ℕ) {D : ℝ}
    (hD : c.mass * Real.exp (-((↑(N + 1) : ℝ) ^ 2)) < D) (v : x.H.E) :
    gate x B (x.F.energy.P (Set.Ici D) v) = cut x B N (x.F.energy.P (Set.Ici D) v) := by
  let w := x.F.energy.P (Set.Ici D) v
  apply wave_extensionality x.F
  intro n
  filter_upwards [gate_wave x B n w, cut_wave x B N n w, energy_wave x measurableSet_Ici n v]
    with k hg hc hw
  change x.F.wave n w k = _ at hw
  rw [hg, hc]
  by_cases hn : n ≤ N
  · simp [hn]
  · have hcap (hs : (freeTotal c.hbar k).1 ∈ energySlice c B n)
        (hfloor : D ≤ (freeTotal c.hbar k).1) : False := by
      have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
      have hpos : 0 < n := Nat.zero_lt_of_lt (lt_of_not_ge hn)
      rw [energySlice_eq B n hpos] at hs
      have hcount : (↑(N + 1) : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hn)
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2
      have hmono := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq)) hm
      exact (hD.trans_le hfloor).not_ge (hs.2.trans hmono)
    by_cases he : D ≤ (freeTotal c.hbar k).1
    · have hslice : (freeTotal c.hbar k).1 ∉ energySlice c B n := fun hs => hcap hs he
      simp [hslice]
    · have hz : x.F.wave n w k = 0 := by simpa only [Set.mem_Ici, ite_eq_right he] using hw
      simp [hz]

/-- Both columns after the gate have the same bounded-energy cutoff as the
original lower comparison, with no lower endpoint imposed. -/
theorem gate_boundedEnergy (v : x.H.E) : boundedEnergy x B (gate x B v) := by
  apply (boundedEnergy_iff B _).mpr
  intro n
  filter_upwards [gate_wave x B n v] with k hk h
  rw [hk, ite_eq_right (fun hm => h.not_gt hm.2.2.1)]

theorem cut_boundedEnergy (N : ℕ) (v : x.H.E) : boundedEnergy x B (cut x B N v) := by
  rw [cut_apply_eq_gate]
  exact gate_boundedEnergy x B _

theorem gate_finiteCount {N : ℕ} {v : x.H.E} (hv : finiteCount x N v) :
    finiteCount x N (gate x B v) := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [gate_wave x B n v, (finiteCount_iff N v).mp hv n hn] with k hk hz
  change x.F.wave n v k = 0 at hz
  simp [hk, hz]

private theorem gate_apply_energy (E : Set ℝ) (hE : MeasurableSet E) (v : x.H.E) :
    gate x B (x.F.energy.P E v) = x.F.energy.P E (gate x B v) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [gate_wave x B n v, gate_wave x B n (x.F.energy.P E v),
    energy_wave x hE n v, energy_wave x hE n (gate x B v)] with k hg₁ hg₂ he₁ he₂
  rw [hg₂, he₁, he₂, hg₁]
  split_ifs <;> rfl

theorem gate_free_commute (t : ℝ) (v : x.H.E) :
    gate x B (x.F.free t v) = x.F.free t (gate x B v) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [gate_wave x B n v, gate_wave x B n (x.F.free t v),
    fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) n (gate x B v)]
    with k hg₁ hg₂ he₁ he₂
  rw [hg₂, Fock.free, he₁, he₂, hg₁]
  split_ifs <;> simp

/-- The exact finite cuts also converge strongly on the entire Fock space. -/
theorem cut_tendsto_gate (v : x.H.E) :
    Tendsto (fun N => cut x B N v) atTop (𝓝 (gate x B v)) := by
  refine ((gate x B).continuous.tendsto v |>.comp (collisionCore_project_tendsto x v)).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with N hN
  let w := x.F.number.P (Set.Iic (N : ℝ)) v
  change gate x B (x.F.energy.P (Set.Iic (N : ℝ)) w) = cut x B N v
  rw [cut_apply_eq_gate, gate_apply_energy x B _ measurableSet_Iic]
  apply (boundedEnergy_iff (N : ℝ) _).mpr
  intro n
  filter_upwards [(boundedEnergy_iff B _).mp (gate_boundedEnergy x B w) n] with k hk h
  exact hk (hN.trans_lt h)

end QG.Canonical.LowerClock
