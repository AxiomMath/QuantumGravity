import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceProjection

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Topology ENNReal

namespace QG.Scalar.Scattering.ReferencePair
open ScalarModel Canonical.RadialDelay Canonical.CellFrame

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {M : UpperMesh} {x : Realized c} {massFloor high : ℝ}
variable (r : Reference x M massFloor high)

def mixedRead (v : x.H.E) (P : Space3) : ℂ :=
  ∫ q : Space3, (val r (P,q) : ℂ) * x.F.wave 2 v (pairChart (P,q)) scalarSpin

private theorem field_value (P q : Space3) :
    ((field r).value (P,q) : ℂ) =
      (val r (P,q) : ℂ) / (Real.sqrt (denom r P) : ℂ) := by
  simp only [field, Complex.ofReal_div]

theorem read_apply_ae (v : x.H.E) :
    ∀ᵐ P : Space3 ∂volume, read r v P =
      mixedRead r v P / (Real.sqrt (denom r P) : ℂ) := by
  filter_upwards [(field r).read_ae (pairWave x v),
    Measure.ae_ae_of_ae_prod (pairWave_ae x v)] with P h₁ h₂
  change (field r).read (pairWave x v) P = _
  rw [h₁, ReferenceFibre.Profile.readValue, mixedRead, ← integral_div]
  apply integral_congr_ae
  filter_upwards [h₂] with q hq
  change ((field r).value (P,q) : ℂ) * pairWave x v (P,q) = _
  rw [field_value, hq, div_mul_eq_mul_div]

def column (v : x.H.E) (z : Space3 × Space3) : ℂ :=
  (val r z : ℂ) * mixedRead r v z.1 / (denom r z.1 : ℂ)

theorem wave_ae (v : x.H.E) :
    ∀ᵐ k ∂volume, ∀ s, x.F.wave 2 (Pb r v) k s =
      if s = scalarSpin then column r v (pairChart.symm k) else 0 := by
  have hread := (chart_preserving.symm pairChart).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space3))).ae (read_apply_ae r v))
  filter_upwards [hread, Pb_wave r v] with k hp hk s
  rw [congrFun hk s, waveWrite]
  congr 1
  generalize hz : pairChart.symm k = z at hp ⊢
  rcases z with ⟨P,q⟩
  change read r v P = _ at hp
  rw [ReferenceFibre.Profile.writeValue, field_value]
  change _ * read r v P = _
  rw [hp, column, ← mul_div, div_mul_div_comm, ← Complex.ofReal_mul, ← pow_two,
    Real.sq_sqrt (show 0 ≤ denom r P from integral_nonneg (fun q => sq_nonneg (val r (P,q))))]
  exact mul_div_assoc _ _ _

def HasShape (v : x.H.E) : Prop :=
  (∀ n, n ≠ 2 → x.F.wave n v =ᵐ[volume] 0) ∧
  ∃ b : Space3 → ℂ, ∀ᵐ k ∂volume, ∀ s,
    x.F.wave 2 v k s = if s = scalarSpin then (r.profile k : ℂ) * b (pairChart.symm k).1 else 0

theorem Pb_hasShape (v : x.H.E) : HasShape r (Pb r v) := by
  refine ⟨fun n hn => Pb_other r v n hn, fun P => mixedRead r v P / (denom r P : ℂ), ?_⟩
  filter_upwards [wave_ae r v] with k hk s
  rw [hk, column, val, MeasurableEquiv.apply_symm_apply, ← mul_div]

theorem Pb_fixed {v : x.H.E} (hv : HasShape r v) : Pb r v = v := by
  obtain ⟨hzero, b, hshape⟩ := hv
  have hshape' := Measure.ae_ae_of_ae_prod (chart_preserving.quasiMeasurePreserving.ae hshape)
  have hread : ∀ᵐ P : Space3 ∂volume, mixedRead r v P = (denom r P : ℂ) * b P := by
    filter_upwards [hshape'] with P hP
    rw [mixedRead, denom, ← integral_complex_ofReal, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hP] with q hq
    rw [hq scalarSpin, ite_eq_left rfl, MeasurableEquiv.symm_apply_apply, Complex.ofReal_pow, pow_two]
    simp only [val, mul_assoc]
  have hread' := (chart_preserving.symm pairChart).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space3))).ae hread)
  apply wave_extensionality x.F
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [hread', hshape, wave_ae r v] with k hP h₁ h₂
    funext s
    rw [h₁, h₂, column]
    generalize he : pairChart.symm k = z at hP ⊢
    rcases z with ⟨P,q⟩
    change mixedRead r v P = _ at hP
    have hk : k = pairChart (P,q) := by rw [← he, MeasurableEquiv.apply_symm_apply]
    rw [hk, hP]
    change (if s = scalarSpin then (val r (P,q) : ℂ) * ((denom r P : ℂ) * b P) / (denom r P : ℂ) else 0) =
      (if s = scalarSpin then (val r (P,q) : ℂ) * b P else 0)
    congr 1
    by_cases hd : denom r P = 0
    · have hz : val r (P,q) = 0 := by
        by_contra hq
        have hi : Integrable (fun q : Space3 => val r (P,q) ^ 2) := by
          simpa [Real.norm_eq_abs] using ((val_l2 r P).integrable_norm_pow (by decide))
        have hpos := integral_pos_of_integrable_nonneg_nonzero ((val_continuous r P).pow 2)
          hi (fun _ => sq_nonneg _) (pow_ne_zero _ hq)
        exact hpos.ne' hd
      simp [hz]
    · field_simp [Complex.ofReal_ne_zero.mpr hd]
  · exact (Pb_other r v n hn).trans (hzero n hn).symm

theorem Pb_projection : IsProjection (Pb r) := by
  refine ⟨?_, ?_⟩
  · change ((read r).adjoint.comp (read r)).adjoint = _
    simp [ContinuousLinearMap.adjoint_comp, Pb]
  · apply ContinuousLinearMap.ext
    intro v
    exact Pb_fixed r (Pb_hasShape r v)

theorem Pb_contains : Pb r r.vec = r.vec := by
  apply Pb_fixed
  refine ⟨?_, fun _ => 1, ?_⟩
  · intro n hn
    have hc := x.F.count {(2 : ℝ)} (measurableSet_singleton _) n r.vec
    change ∀ᵐ k ∂volume, x.F.wave n (numberAt x 2 r.vec) k = _ at hc
    have hcast : (n : ℝ) ≠ 2 := by exact_mod_cast hn
    filter_upwards [hc] with k hk
    exact (by simpa only [r.occupied, Set.mem_singleton_iff, ite_eq_right hcast] using hk :
      x.F.wave n r.vec k = 0)
  · filter_upwards [r.wave] with k hk s
    simp only [hk, scalarWave, mul_one]

private theorem cell_wave (j : ℕ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (cellProjection x M j v) k =
      if energy c k ∈ M.cell j then x.F.wave n v k else 0 := by
  unfold cellProjection
  have hm : MeasurableSet ((fun e : ℝ => e / c.mass) ⁻¹' M.cell j) :=
    measurableSet_Ico.preimage (measurable_id.div_const _)
  rw [x.F.totalEnergy _ hm]
  exact x.F.particles _ (measurable_fst hm) n v

theorem Pb_count : numberAt x 2 * Pb r = Pb r := by
  apply ContinuousLinearMap.ext
  intro v
  change numberAt x 2 (Pb r v) = Pb r v
  apply wave_extensionality x.F
  intro n
  have hc := x.F.count {(2 : ℝ)} (measurableSet_singleton _) n (Pb r v)
  change ∀ᵐ k ∂volume, x.F.wave n (numberAt x 2 (Pb r v)) k = _ at hc
  by_cases hn : n = 2
  · subst n
    filter_upwards [hc] with k hk
    simpa using hk
  · filter_upwards [hc, Pb_other r v n hn] with k h₁ h₂
    rw [h₁, h₂]
    split <;> rfl

theorem Pb_above : upperCut x M.B * Pb r = Pb r := by
  apply ContinuousLinearMap.ext
  intro v
  change upperCut x M.B (Pb r v) = Pb r v
  unfold upperCut
  have hm : MeasurableSet {e : ℝ | M.B ≤ e / c.mass} :=
    measurableSet_Ici.preimage (measurable_id.div_const _)
  rw [x.F.totalEnergy _ hm]
  apply wave_extensionality x.F
  intro n
  have hpart := x.F.particles _ (measurable_fst hm) n (Pb r v)
  by_cases hn : n = 2
  · subst n
    filter_upwards [hpart, wave_ae r v] with k h₁ h₂
    rw [h₁]
    change (if M.B ≤ energy c k then x.F.wave 2 (Pb r v) k else 0) = _
    by_cases hE : M.B ≤ energy c k
    · exact ite_eq_left hE
    · rw [ite_eq_right hE]
      funext s
      rw [h₂]
      have hz : r.profile k = 0 := by
        by_contra h
        exact hE (r.support k h).2.1.1.le
      simp only [column, val, MeasurableEquiv.apply_symm_apply, hz, Complex.ofReal_zero, zero_mul, zero_div, ite_self, Pi.zero_apply]
  · filter_upwards [hpart, Pb_other r v n hn] with k h₁ h₂
    rw [h₁, h₂]
    split <;> rfl

theorem cellProfile_first {P : Space3} {q : Shell 1}
    (hr : ∀ k, r.profile k ≠ 0 → energy c k ∈ Set.Ioo M.B (M.edge 1)) :
    cellProfile c M r.profile 0 P q = r.profile (atSpatial c P q) := by
  unfold cellProfile UpperMesh.cell
  dsimp only
  split
  · rfl
  · rename_i h
    by_contra hn
    have he := hr _ (Ne.symm hn)
    exact h ⟨by simpa only [M.first] using he.1.le, he.2⟩

theorem cellProfile_other {j : ℕ} (hj : j ≠ 0) {P : Space3} {q : Shell 1}
    (hr : ∀ k, r.profile k ≠ 0 → energy c k ∈ Set.Ioo M.B (M.edge 1)) :
    cellProfile c M r.profile j P q = 0 := by
  unfold cellProfile UpperMesh.cell
  dsimp only
  split
  · rename_i h
    by_contra hn
    exact (not_lt_of_ge ((M.ordered.monotone (by omega : 1 ≤ j)).trans h.1)) (hr _ hn).2
  · rfl

theorem Pb_cell_range (hr : ∀ k, r.profile k ≠ 0 → energy c k ∈ Set.Ioo M.B (M.edge 1))
    (j : ℕ) : cellProjection x M j * Pb r = if j = 0 then Pb r else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change cellProjection x M j (Pb r v) = _
  apply wave_extensionality x.F
  intro n
  have hcut := cell_wave (x := x) (M := M) j n (Pb r v)
  by_cases hn : n = 2
  · subst n
    filter_upwards [hcut, wave_ae r v, Fields.wave_zero (frameSectors x) 2] with k h₁ h₂ hzero
    change x.F.wave 2 0 k = 0 at hzero
    rw [h₁]
    by_cases hs : r.profile k = 0
    · have hZ : x.F.wave 2 (Pb r v) k = 0 := by
        funext s
        simp only [h₂, column, val, MeasurableEquiv.apply_symm_apply, hs, Complex.ofReal_zero, zero_mul, zero_div, ite_self, Pi.zero_apply]
      by_cases hj : j = 0 <;> simp [hj, hZ, hzero]
    · have hE := hr k hs
      by_cases hj : j = 0
      · subst j
        have hM : energy c k ∈ M.cell 0 := ⟨M.first.symm ▸ hE.1.le, hE.2⟩
        simp [hM]
      · have hM : energy c k ∉ M.cell j := fun h =>
          (not_lt_of_ge ((M.ordered.monotone (by omega : 1 ≤ j)).trans h.1)) hE.2
        simp [hj, hM, hzero]
  · filter_upwards [hcut, Pb_other r v n hn, Fields.wave_zero (frameSectors x) n]
      with k h₁ h₂ hzero
    change x.F.wave n 0 k = 0 at hzero
    rw [h₁, h₂]
    change (if energy c k ∈ M.cell j then (0 : Spins n → ℂ) else 0) = _
    rw [ite_self]
    by_cases hj : j = 0 <;> simp [hj, h₂, hzero]

theorem Pb_cells (hr : ∀ k, r.profile k ≠ 0 → energy c k ∈ Set.Ioo M.B (M.edge 1))
    (j : ℕ) : Commute (Pb r) (cellProjection x M j) := by
  have H := Pb_cell_range r hr j
  have hA := congrArg star H
  have hsymm : IsSelfAdjoint (cellProjection x M j) :=
    x.F.energy.symm _ (measurableSet_Ico.preimage (measurable_id.div_const _))
  have hp := (Pb_projection r).1
  by_cases hj : j = 0
  · have e₁ : Pb r * cellProjection x M j = Pb r := by
      simpa only [ite_eq_left hj, star_mul, hsymm.star_eq, hp.star_eq] using hA
    exact e₁.trans (by simpa only [hj, ite_true] using H.symm)
  · have e₁ : Pb r * cellProjection x M j = 0 := by
      simpa only [ite_eq_right hj, star_zero, star_mul, hsymm.star_eq, hp.star_eq] using hA
    exact e₁.trans (by simpa only [ite_eq_right hj] using H.symm)

theorem Pb_fibres (hr : ∀ k, r.profile k ≠ 0 → energy c k ∈ Set.Ioo M.B (M.edge 1))
    (j : ℕ) (v : x.H.E) : ∀ᵐ P ∂volume, ∀ᵐ q ∂volume, ∀ s,
    x.F.wave 2 (cellProjection x M j (Pb r v)) (atSpatial c P q) s =
      referenceSpan c M r.profile j P (x.F.wave 2 v) q s := by
  have hc := congrArg (fun T : Op x.H => T v) (Pb_cell_range r hr j)
  by_cases hj : j = 0
  · subst j
    change cellProjection x M 0 (Pb r v) = Pb r v at hc
    rw [hc]
    filter_upwards [ae_physical_chart (c := c) (wave_ae r v)] with P hP
    filter_upwards [hP] with q hq
    intro s
    rw [hq, referenceSpan]
    by_cases hs : s = scalarSpin
    · rw [ite_eq_left hs, ite_eq_left hs, column, physical_chart P q,
        MeasurableEquiv.symm_apply_apply, val]
      simp only [cellProfile_first r hr]
      rw [physical_fibre_integral (fun k => (r.profile k : ℂ) * x.F.wave 2 v k scalarSpin),
        physical_fibre_integral (fun k => r.profile k ^ 2)]
      rw [physical_chart P q]
      rfl
    · simp [hs]
  · have hc' : cellProjection x M j (Pb r v) = 0 := by simpa [hj] using hc
    rw [hc']
    filter_upwards [ae_physical_chart (c := c) (Fields.wave_zero (frameSectors x) 2)] with P hP
    filter_upwards [hP] with q hq s
    change x.F.wave 2 0 (atSpatial c P q) = 0 at hq
    simp [hq, referenceSpan, cellProfile_other r hj hr]

end QG.Scalar.Scattering.ReferencePair
