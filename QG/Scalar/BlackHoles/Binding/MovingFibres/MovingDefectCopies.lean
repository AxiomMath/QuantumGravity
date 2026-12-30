import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyBanks
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry

/-! Parity-preserving physical insertion into the exact closed defect bank. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingDefectCopies

open BindingPhysicalInsert (PlansAtRadius)
open BindingPhysicalSource (SourceAtRadius)
open private bindingReal_energy_preimage from QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert
open private window_recoil from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry

/-- The unit defect window includes both endpoints. -/
abbrev window (lower : ℕ → ℝ) (j : ℕ) : Set ℝ := Icc (lower j) (lower j + 1)

private def bin (a : ℝ) : Set ℝ := Ico a ((⌊a⌋₊ : ℝ) + 1)

private theorem bin_in_window (a : ℝ) (ha : 0 ≤ a) : bin a ⊆ Icc a (a + 1) :=
  fun _ hd => ⟨hd.1, hd.2.le.trans (add_le_add_left (Nat.floor_le ha) 1)⟩

/-- A lower bound on the defect price suffices for the chosen scale ball. -/
theorem atScaleRecoil (lower : ℕ → ℝ) (j : ℕ) (h : r j / 4 ≤ lower j) :
    window lower j ×ˢ Metric.ball (0 : Space3) (MovingVacancyGeometry.recoilRadius j) ⊆
      vacancyRegion (window lower j) :=
  window_recoil j fun _ hd => h.trans hd.1

/-- Each Cartesian basis coordinate uses its own canonical defect slot,
with the same label for the five- and six-particle parities. -/
def label (j : ℕ) : BindingSourceBasis.index ↪ ℕ :=
  (show BindingSourceBasis.index ↪ (MovingPatch × ℕ) from
    ⟨fun k => (.defect j, BindingSourceBasis.slot k),
      fun _ _ h => BindingSourceBasis.slot.injective (congrArg Prod.snd h)⟩).trans
    MovingVacancyBanks.label

variable (lower : ℕ → ℝ) (j : ℕ) {radius : ℝ}
  (hRadius : 0 < radius)
  (hRecoil : window lower j ×ˢ Metric.ball (0 : Space3) radius ⊆ vacancyRegion (window lower j))

include hRadius hRecoil in
private theorem lower_nonneg : 0 ≤ lower j := by
  have hLeft : lower j ∈ window lower j := ⟨le_rfl, by linarith⟩
  have hZero : (0 : Space3) ∈ Metric.ball 0 radius := Metric.mem_ball_self hRadius
  have hPos : ‖(0 : Space3)‖ < lower j / 10 :=
    (hRecoil (show (lower j, (0 : Space3)) ∈ _ from ⟨hLeft, hZero⟩)).2
  simp only [norm_zero] at hPos
  linarith

/-- Use the positive-volume piece of the defect window in the natural strip
containing its left endpoint. The output bank still uses the full closed window. -/
def plans : PlansAtRadius radius := by
  let a := lower j
  have ha : 0 ≤ a := lower_nonneg lower j hRadius hRecoil
  refine
    { plan := fun even =>
        { strip := ⌊a⌋₊
          label := label j
          even := even
          radius := radius
          bin := bin a
          in_strip := fun _ hd => ⟨(Nat.floor_le ha).trans hd.1, hd.2⟩
          measured := measurableSet_Ico
          bounded := (isCompact_Icc : IsCompact (Icc a ((⌊a⌋₊ : ℝ) + 1))).isBounded.subset
            Ico_subset_Icc_self
          positive := by
            rw [bin, Real.volume_Ico, ENNReal.ofReal_pos]
            exact sub_pos.mpr (Nat.lt_floor_add_one a)
          recoil := ?_ }
      parity := fun _ => rfl
      radius := fun _ => rfl
      window := rfl
      labels := rfl }
  rintro ⟨d, q⟩ ⟨hd, hq⟩
  exact ⟨⟨(Nat.floor_le ha).trans hd.1, hd.2⟩,
    (hRecoil (show (d, q) ∈ _ from ⟨bin_in_window a ha hd, hq⟩)).2⟩

private theorem plans_bin_in_window (even : Bool) :
    ((plans lower j hRadius hRecoil).plan even).bin ⊆ window lower j :=
  bin_in_window (lower j) (lower_nonneg lower j hRadius hRecoil)

variable {c : Constants} {x : Realized c} (S : SourceAtRadius (x := x) radius)

/-- Insert all source multiplicities while preserving both scalar parities. -/
def embedding : S.space →ₗᵢ[ℂ] x.H.E :=
  BindingPhysicalInsert.embedding (plans lower j hRadius hRecoil) S

theorem momentum {U : Set Space3} (hU : MeasurableSet U) (v : S.space) :
    RowMomentum.cut x U (embedding lower j hRadius hRecoil S v) =
      embedding lower j hRadius hRecoil S ⟨RowMomentum.cut x U v.val, S.momentum U hU v.property⟩ :=
  BindingPhysicalInsert.momentum (plans lower j hRadius hRecoil) S hU v

theorem recoil (v : S.space) :
    RowMomentum.cut x (Metric.ball 0 radius) (embedding lower j hRadius hRecoil S v) =
      embedding lower j hRadius hRecoil S v := by
  rw [momentum lower j hRadius hRecoil S Metric.isOpen_ball.measurableSet]
  exact congrArg (embedding lower j hRadius hRecoil S) (Subtype.ext (S.recoil v))

theorem rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : S.space) :
    x.F.boost A (embedding lower j hRadius hRecoil S v) =
      embedding lower j hRadius hRecoil S ⟨x.F.boost A v.val, S.rotation A hA v.property⟩ :=
  BindingPhysicalInsert.rotation (plans lower j hRadius hRecoil) S A hA v

theorem mate (v : S.space) :
    x.θ.boundary.symmetry.mate (embedding lower j hRadius hRecoil S v) =
      embedding lower j hRadius hRecoil S ⟨x.θ.boundary.symmetry.mate v.val, S.mate v.property⟩ :=
  BindingPhysicalInsert.mate (plans lower j hRadius hRecoil) S v

theorem sign (v : S.space) :
    x.θ.boundary.symmetry.sign (embedding lower j hRadius hRecoil S v) =
      embedding lower j hRadius hRecoil S ⟨x.θ.boundary.symmetry.sign v.val, S.sign v.property⟩ :=
  BindingPhysicalInsert.sign (plans lower j hRadius hRecoil) S v

private def physicalEnergyCut (x : Realized c) (I : Set ℝ) : Op x.H :=
  x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' I)

/-- The canonical ordinary energy cut uses the actual closed defect window. -/
theorem energy (v : S.space) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' window lower j)
      (embedding lower j hRadius hRecoil S v) = embedding lower j hRadius hRecoil S v :=
  BindingPhysicalInsert.energy (plans lower j hRadius hRecoil) S measurableSet_Icc
    (plans_bin_in_window lower j hRadius hRecoil) v

private theorem energyCut_wave (x : Realized c) {I : Set ℝ} (hI : MeasurableSet I)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (physicalEnergyCut x I v) k =
      if Body.energy c k ∈ I then x.F.wave n v k else 0 := by
  let D := (fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' I
  have hD : MeasurableSet D := (measurable_const.mul measurable_id) hI
  change ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P D v) k = _
  rw [x.F.totalEnergy D hD]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' D) (measurable_fst hD) n v] with k hk
  have he : freeTotal c.hbar k ∈ Prod.fst ⁻¹' D ↔ Body.energy c k ∈ I := by
    rw [← vacancyChargeCoordinates_totals c k]
    change vacancyTotals c k ∈ vacancyChargeCoordinates c ⁻¹' (Prod.fst ⁻¹' D) ↔ _
    rw [bindingReal_energy_preimage c I]
    rfl
  rwa [if_congr he rfl rfl] at hk

private theorem patch_energyRead (x : Realized c) {I J : Set ℝ} (hJ : MeasurableSet J)
    (k : ℕ) {v : x.H.E} (h : (vacancyFramePatch x I k).reads v) :
    (vacancyFramePatch x J k).reads (physicalEnergyCut x J v) := by
  have waveRead {n : ℕ} (P : Patch n) (hp : P.wave x I v) :
      P.wave x J (physicalEnergyCut x J v) := by
    filter_upwards [energyCut_wave x hJ n v, hp] with z hz hpz σ hn
    by_cases hE : Body.energy c z ∈ J
    · have hv : x.F.wave n v z σ ≠ 0 := by simpa only [hz, ite_eq_left hE] using hn
      exact ⟨hE, (hpz σ hv).2⟩
    · exact (hn (by simp only [hz, ite_eq_right hE, Pi.zero_apply])).elim
  refine ⟨?_, waveRead _ h.2.1, waveRead _ h.2.2⟩
  intro n h5 h6
  filter_upwards [energyCut_wave x hJ n v, h.1 n h5 h6] with k hk hz
  simp only [hk, hz, ite_self, Pi.zero_apply]

variable (old late : ℕ → ℕ)

/-- The countable decomposition uses the actual closed-window physical
patch at each slot, including zero at slots outside the Cartesian index. -/
theorem patchSum (v : S.space) :
    ∃ f : ℕ → x.H.E, HasSum f (embedding lower j hRadius hRecoil S v) ∧ ∀ k,
      (MovingVacancyBanks.copy x old late lower (.defect j) k).reads (f k) := by
  let P := plans lower j hRadius hRecoil
  obtain ⟨g, hg, hRead⟩ := BindingPhysicalInsert.patch_hasSum_indexed P S BindingSourceBasis.slot
    (fun k => vacancyFramePatch x (P.plan false).window (MovingVacancyBanks.label (.defect j, k)))
    (fun _ => rfl) v
  let cut := physicalEnergyCut x (window lower j)
  refine ⟨fun k => cut (g k), ?_, ?_⟩
  · have h := hg.mapL cut
    rwa [show cut (BindingPhysicalInsert.embedding P S v) = embedding lower j hRadius hRecoil S v
      from energy lower j hRadius hRecoil S v] at h
  · intro k
    exact patch_energyRead x measurableSet_Icc _ (hRead k)

/-- The exact defect bank reads the full inserted source, including all
parity and multiplicity components. -/
theorem reads (v : S.space) :
    (MovingVacancyBanks.bank x old late lower (.defect j)).reads
      (embedding lower j hRadius hRecoil S v) := by
  obtain ⟨f, hSum, hRead⟩ := patchSum lower j hRadius hRecoil S old late v
  exact MovingVacancyBanks.reads_hasSum x old late lower (.defect j) id hSum hRead

end QG.Scalar.Binding.MovingDefectCopies
