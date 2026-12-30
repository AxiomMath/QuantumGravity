import QG.Canonical.BlackHoles.Counts
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitCells

/-! The canonical all-species moving hard-energy test has full wave mass on the actual
attached digit code on a trial window that separates the hard legs and contains the
selected cell collar. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingDigitMovingChance

open QG.Canonical
open MovingFillingFamilies (ActiveCell Family RowCell rowCell)
open MovingDigitSupply (digits digits_pos)
open MovingRowSet (Supply Charts attachment)
open MovingCellApart (Partition hardTuple fillingTuple)
open private whole_support partitionRead shellBase from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private boundaries primary_eq secondary_bounds from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-- The literal trial threshold selects the hard legs, and the literal
trial width covers the hard-energy collar of the chosen cell. -/
structure TrialWindow (a : Cell) (mass width : ℝ) : Prop where
  low_cut : 1 ≤ mass ^ (1 / 4 : ℝ)
  high_cut : mass ^ (1 / 4 : ℝ) ≤ a.scale / 25
  energy_window : |a.mid - mass| + (r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ) ≤ width

/-- At the cell midpoint the cutoff inequalities follow from the rounded
scale. The width need only cover the two terms of the hard-energy collar. -/
theorem TrialWindow.centered (a : Cell) (ha : 10 ≤ a.scaleIndex) {width : ℝ}
    (hwidth : (r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ) ≤ width) :
    TrialWindow a a.mid width := by
  let m : ℝ := a.scaleIndex
  have hm : 10 ≤ m := by
    change (10 : ℝ) ≤ (a.scaleIndex : ℝ)
    exact_mod_cast ha
  have hm1 : 1 ≤ m := by linarith
  have hround := MovingFilling.midpoint_rounding a (by omega)
  change m - 1 / 2 < a.mid ^ (1 / 4 : ℝ) ∧ a.mid ^ (1 / 4 : ℝ) ≤ m + 1 / 2 at hround
  have hcube : m ^ 3 ≤ a.scale := pow_le_pow_right₀ hm1 (by decide)
  have hsq : (100 : ℝ) ≤ m ^ 2 := by
    simpa only [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hm 2
  have hbig : 100 * m ≤ a.scale := (mul_le_mul_of_nonneg_right hsq (by linarith)).trans
    (by simpa only [← pow_succ] using hcube)
  exact ⟨by linarith only [hm, hround.1], by linarith only [hm, hbig, hround.2],
    by simpa only [sub_self, abs_zero, zero_add] using hwidth⟩

private theorem scale_ge_one {a : Cell} (ha : 1 ≤ a.scaleIndex) : 1 ≤ a.scale := by
  change 1 ≤ (a.scaleIndex : ℝ) ^ 4
  exact one_le_pow₀ (by exact_mod_cast ha)

private theorem filling_leg_le {c : Constants} {b : Radius} {p : Body.Calibration b}
    {a : Cell} (hscale : 1 ≤ a.scale) (hb : MovingFilling.Bands p a) {C τ : ℝ} {V : Set ℝ}
    (hV : V ⊆ MovingFilling.energyWindow p a C τ) {k : Shell (MovingFilling.size a)}
    (hk : k ∈ MovingFilling.event c a C τ V) (i : Fin (MovingFilling.size a)) :
    frequency c (k i) ≤ 1 := by
  have h := (MovingFilling.event_reads p c hb hV hk).1.2.2.2.2.2.2 i
  have hcap : a.scale ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  rcases h with (hf | hp) | hs
  · exact hf.2.trans hcap
  · rw [primary_eq hb.scale] at hp
    exact hp.2.le.trans (hb.primaryFilling.le.trans (hb.fillingInterior.1.le.trans
      (hb.fillingInterior.2.le.trans hcap)))
  · exact (secondary_bounds.mp hs).2.trans ((boundaries p hb).2.1.le.trans
      (hb.fillingInterior.1.le.trans (hb.fillingInterior.2.le.trans hcap)))

private theorem moving_eq_hard {c : Constants} {n h l L : ℕ} (parts : Partition n h l L) (k : Shell L)
    (mass : ℝ)
    (ht : ∀ i : Fin n, frequency c (k (parts (.inl i))) ≤ mass ^ (1 / 4 : ℝ))
    (hh : ∀ i : Fin h, mass ^ (1 / 4 : ℝ) < frequency c (k (parts (.inr (.inl i)))))
    (hf : ∀ i : Fin l, frequency c (k (parts (.inr (.inr i)))) ≤ mass ^ (1 / 4 : ℝ)) :
    BareCut.moving c mass k = Body.energy c (hardTuple parts k) := by
  let take (i : Fin L) := if mass ^ (1 / 4 : ℝ) < frequency c (k i) then frequency c (k i) else 0
  change (∑ i, take i) = ∑ j, frequency c (k (parts (.inr (.inl j))))
  rw [← Equiv.sum_comp parts take, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ht' : (∑ i : Fin n, take (parts (.inl i))) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt_of_ge (ht i))
  have hh' : (∑ i : Fin h, take (parts (.inr (.inl i)))) = ∑ i : Fin h,
      frequency c (k (parts (.inr (.inl i)))) := Finset.sum_congr rfl fun i _ => ite_eq_left (hh i)
  have hf' : (∑ i : Fin l, take (parts (.inr (.inr i)))) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt_of_ge (hf i))
  rw [ht', hh', hf', add_zero, zero_add]

private theorem moving_le_of_support {c : Constants} {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    {first n l L : ℕ} (parts : Partition n a.val.hardCount l L) (k : Shell L) (σ : Spins L)
    {mass width : ℝ} (hscale : 1 ≤ a.val.scale) (hw : TrialWindow a.val mass width)
    (hs : let e := partitionRead a parts k σ
      MovingPhysicalSupport.Support F a c first (shellBase a c e) e) :
    |BareCut.moving c mass k - mass| ≤ width := by
  let e := partitionRead a parts k σ
  change MovingPhysicalSupport.Support F a c first (shellBase a c e) e at hs
  have hlow : a.val.scale ^ (-3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  have ht (i : Fin n) : frequency c (k (parts (.inl i))) ≤ mass ^ (1 / 4 : ℝ) :=
    (hs.enlarged.2.2.2.2.2.2 i).1.2.trans (hlow.trans hw.low_cut)
  have hh (i : Fin a.val.hardCount) :
      mass ^ (1 / 4 : ℝ) < frequency c (k (parts (.inr (.inl i)))) :=
    hw.high_cut.trans_lt (hs.hardBands i).1.1
  obtain ⟨i, _, ⟨hl, hevent⟩, _, _⟩ := hs.digit
  have hrep := F.bands (rowCell a)
  have hbands : MovingFilling.Bands p a.val :=
    ⟨hrep.scale, hrep.fillingInterior, hrep.lowSecond, hrep.secondPrimary, hrep.primaryFilling, hrep.fillingHard⟩
  have hf (j : Fin l) : frequency c (k (parts (.inr (.inr j)))) ≤ mass ^ (1 / 4 : ℝ) := by
    change l = MovingFilling.size a.val at hl
    change (hl ▸ fillingTuple parts k) ∈ _ at hevent
    subst l
    exact (filling_leg_le hscale hbands (F.bin_spec a i).2.2 hevent j).trans hw.low_cut
  rw [moving_eq_hard parts k mass ht hh hf]
  have hd : |Body.energy c (hardTuple parts k) - a.val.mid| ≤
      (r a.val.dyad) ^ (-1 / 4 : ℝ) + (r a.val.dyad) ^ (-2 : ℝ) := hs.enlarged.2.1
  have h := abs_add_le (Body.energy c (hardTuple parts k) - a.val.mid) (a.val.mid - mass)
  rw [sub_add_sub_cancel] at h
  exact h.trans (by linarith only [hd, hw.energy_window])

/-- Almost every nonzero physical shell coefficient in this attached
range satisfies the canonical moving hard-energy test. -/
theorem range_wave_supported {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {first : ℕ} (S : Supply p first C τ) (a : Cell)
    {mass width : ℝ} (hw : TrialWindow a mass width) {v : x.H.E}
    (hv : v ∈ range (attachment x S a)) (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ, x.F.wave L v k σ ≠ 0 → |BareCut.moving c mass k - mass| ≤ width := by
  by_cases ha : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · unfold attachment at hv
    rw [dite_eq_left ha] at hv
    obtain ⟨u, rfl⟩ := hv
    let a' : ActiveCell a.scaleIndex := ⟨a, rfl, ha.2⟩
    let F := S.family a.scaleIndex ha.1
    let margin := S.margin a ha.1
    let ordered := MovingPhysicalBlocks.raw_blocks (first := first) x F a' (digits_pos _) margin
      (S.start.trans ha.1)
    have hscale : 1 ≤ a.scale := scale_ge_one (by have := S.start.trans ha.1; omega)
    filter_upwards [whole_support x F a' (digits_pos _) margin (Or.inl S.start) ordered L u]
      with k hk σ hne
    obtain ⟨n, l, _, parts, hs, _⟩ := hk σ hne
    exact moving_le_of_support F a' parts k σ hscale hw hs
  · unfold attachment at hv
    rw [dite_eq_right ha] at hv
    obtain ⟨u, rfl⟩ := hv
    have hu : MovingInactiveRow.attachment x ha u = 0 := rfl
    rw [hu]
    have hz : x.F.wave L (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul, RowTableSpectrum.sectors] using (RowTableSpectrum.sectors x).wave_smul L 0 (0 : x.H.E)
    filter_upwards [hz] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

private theorem wave_mass {c : Constants} (x : Realized c) (v : x.H.E) :
    (∑' n, ∫⁻ k : Shell n, ∑ σ, ENNReal.ofReal (‖x.F.wave n v k σ‖ ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2) := by
  let E := RowTableSpectrum.sectors x
  have hsum := E.coordinate_sum v
  calc
    _ = ∑' n, ∑ σ : Spins n, ‖E.coordinate ⟨n, σ⟩ v‖ₑ ^ (2 : ℕ) := by
      apply tsum_congr
      intro n
      rw [lintegral_finsetSum']
      · apply Finset.sum_congr rfl
        intro σ _
        rw [enorm_Lp_sq]
        apply lintegral_congr_ae
        filter_upwards [E.coordinate_ae ⟨n, σ⟩ v] with k hk
        change (E.coordinate ⟨n, σ⟩ v) k = x.F.wave n v k σ at hk
        rw [hk, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · intro σ _
        exact (((x.F.valid n v).1 σ).aemeasurable.norm.pow_const 2).ennreal_ofReal
    _ = ∑' n, ∑' σ : Spins n, ‖E.coordinate ⟨n, σ⟩ v‖ₑ ^ (2 : ℕ) :=
      tsum_congr fun n => (tsum_fintype (L := SummationFilter.unconditional _) _).symm
    _ = ∑' i : QG.Boson.WaveIndex, ‖E.coordinate i v‖ₑ ^ (2 : ℕ) :=
      (ENNReal.tsum_sigma (fun (n : ℕ) (σ : Spins n) => ‖E.coordinate ⟨n, σ⟩ v‖ₑ ^ (2 : ℕ))).symm
    _ = _ := by
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
        ((ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable).symm.trans
          (congrArg ENNReal.ofReal hsum.tsum_eq))

/-- The actual ordinary-wave range fixes the canonical moving chance to
the squared norm. The input is an installed vector whose ordinary chart
lies in this particular physical attachment. -/
theorem movingChance_of_ordinary_mem_range {c : Constants} (x : Realized c)
    {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {first : ℕ} (S : Supply p first C τ) (a : Cell)
    {mass width : ℝ} (hw : TrialWindow a mass width) (v : x.H.E)
    (hv : ordinary x v ∈ range (attachment x S a)) :
    BareCut.movingChance x v mass width = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hnorm : ‖ordinary x v‖ = ‖v‖ := x.J.symm.norm_map v
  rw [BareCut.movingChance_formula, ← hnorm, ← wave_mass x (ordinary x v)]
  apply tsum_congr
  intro n
  apply lintegral_congr_ae
  filter_upwards [range_wave_supported x S a hw hv n] with k hk
  by_cases h : |BareCut.moving c mass k - mass| ≤ width
  · rw [ite_eq_left h]
  · have hz (σ : Spins n) : x.F.wave n (ordinary x v) k σ = 0 :=
      by_contra fun hn => h (hk σ hn)
    simp only [ite_eq_right h, hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, Finset.sum_const_zero]

section PhysicalCode

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)

/-- In the installed field chart, the moving chance is the full squared
register norm for every superposition of the physical digit code. -/
theorem movingChance_code {mass width : ℝ} (hw : TrialWindow a mass width)
    (u : (Dits (digits a.scaleIndex)).E) :
    BareCut.movingChance x (x.J (MovingDigitCode.code S F a ha hfirst hband u)) mass width =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  let z := MovingDigitCode.code S F a ha hfirst hband u
  have hz : ordinary x (x.J z) = z := x.J.symm_apply_apply z
  rw [movingChance_of_ordinary_mem_range x S a hw _
    (hz.symm ▸ MovingDigitCode.code_range_attachment S F a ha hfirst hband (mem_range_self u)),
    x.J.norm_map, (MovingDigitCode.code S F a ha hfirst hband).norm_map]

variable {w : Field x} {J : ℝ} {barrier : Barrier}
  (B : QG.Canonical.BH.System w f J barrier) (t : Body.Trial) (R δ : ℝ)

/-- The canonical trial uses its own total mass and its prescribed
narrow or ordinary width, on the same installed superposition. -/
theorem hardChance_code
    (hw : TrialWindow a (QG.Canonical.BH.Body.totalMass B t R)
      (if t.narrow.isSome then δ * R else R ^ (1 / 32 : ℝ)))
    (u : (Dits (digits a.scaleIndex)).E) :
    QG.Canonical.BH.Body.hardChance B t R δ (x.J (MovingDigitCode.code S F a ha hfirst hband u)) =
      ENNReal.ofReal (‖u‖ ^ 2) :=
  movingChance_code S F a ha hfirst hband hw u

/-- The hard-chance clause in canonical acceptance holds for every unit
superposition, with the same window for the entire register. -/
theorem hardChance_code_ge
    (hw : TrialWindow a (QG.Canonical.BH.Body.totalMass B t R)
      (if t.narrow.isSome then δ * R else R ^ (1 / 32 : ℝ))) (hδ : 0 ≤ δ)
    (u : (Dits (digits a.scaleIndex)).E) (hu : ‖u‖ = 1) :
    ENNReal.ofReal (1 - δ) ≤
      QG.Canonical.BH.Body.hardChance B t R δ (x.J (MovingDigitCode.code S F a ha hfirst hband u)) := by
  rw [hardChance_code S F a ha hfirst hband B t R δ hw u, hu, one_pow]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Specialization to the explicit eligible cell, with the same formula
for all four sign and parity choices. -/
theorem hardChance_cell_code (j : ℕ) (positive parity : Bool)
    (hfloor : M.first ≤ (MovingDigitCells.cell j positive parity).scaleIndex)
    (hw : TrialWindow (MovingDigitCells.cell j positive parity) (QG.Canonical.BH.Body.totalMass B t R)
      (if t.narrow.isSome then δ * R else R ^ (1 / 32 : ℝ)))
    (u : (Dits (digits (MovingDigitCells.cell j positive parity).scaleIndex)).E) :
    QG.Canonical.BH.Body.hardChance B t R δ (x.J (MovingDigitCells.code S F j positive parity hfloor u)) =
      ENNReal.ofReal (‖u‖ ^ 2) :=
  hardChance_code S F _ (MovingDigitCells.mid_mem j positive parity) hfloor
    (MovingDigitCells.band_nonempty j positive parity) B t R δ hw u

end PhysicalCode

end QG.Scalar.Binding.MovingDigitMovingChance
