import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! Smooth screened amplitudes supported inside one open radial band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private annular_zero annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis

/-- The open one-body radial band, in the original momentum norm. -/
def dialRadialBand (a b : ℝ) : Set Space3 := {k | a < ‖k‖ ∧ ‖k‖ < b}

theorem dialRadialBand_isOpen (a b : ℝ) : IsOpen (dialRadialBand a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Screened one-body states carried almost everywhere by the radial band. -/
def dialRadialSpace (a b : ℝ) : Submodule ℂ RealFrameAmbient where
  carrier := {v | v ∈ Fields.screenSpace ∧
    ∀ᵐ k ∂volume, k ∉ dialRadialBand a b → frameRep v k = 0}
  zero_mem' := ⟨Fields.screenSpace.zero_mem, realFrame_rep_zero.mono fun _ hk _ => hk⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨Fields.screenSpace.add_mem hu.1 hv.1, ?_⟩
    filter_upwards [hu.2, hv.2, frameRep_add u v] with k hku hkv hadd hk
    rw [hadd, Pi.add_apply, hku hk, hkv hk, add_zero]
  smul_mem' := by
    intro z v hv
    refine ⟨?_, ?_⟩
    · change ∀ᵐ k ∂volume, Screen k (frameRep (z • v) k)
      filter_upwards [hv.1, frameRep_smul z v] with k hs he
      rw [he, Pi.smul_apply]
      exact screen_smul _ hs
    · filter_upwards [hv.2, frameRep_smul z v] with k hz he hk
      rw [he, Pi.smul_apply, hz hk, smul_zero]

theorem dialRadialSpace_closed (a b : ℝ) : IsClosed (dialRadialSpace a b : Set RealFrameAmbient) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  refine ⟨Fields.screen_closed.mem_of_tendsto hv (Eventually.of_forall fun n => (hu n).1), ?_⟩
  obtain ⟨n, -, hn⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hz : ∀ᵐ k ∂volume, ∀ m, k ∉ dialRadialBand a b → frameRep (u (n m)) k = 0 :=
    ae_all_iff.mpr fun m => (hu (n m)).2
  filter_upwards [hn, hz] with k hk hzero hband
  funext i
  have ht := ((PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp hk)
  have hconst : Tendsto (fun m => frameRep (u (n m)) k i) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
    exact (congrFun (hzero m hband) i).symm
  exact tendsto_nhds_unique ht hconst

instance (a b : ℝ) : CompleteSpace (dialRadialSpace a b) :=
  (dialRadialSpace_closed a b).completeSpace_coe

theorem dialRadialSpace_valid {a b : ℝ} (u : dialRadialSpace a b) :
    Amplitude (frameRep u) :=
  Fields.screen_valid ⟨u, u.property.1⟩

/-- The original Lebesgue amplitude of the restriction to one radial band. -/
theorem dialRadialRestriction_valid (a b : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude ((dialRadialBand a b).indicator f) := by
  classical
  have hb := (dialRadialBand_isOpen a b).measurableSet
  refine ⟨fun i => ?_, ?_⟩
  · have he : (fun k => ((dialRadialBand a b).indicator f) k i) =
        (dialRadialBand a b).indicator (fun k => f k i) := by
      funext k
      by_cases hk : k ∈ dialRadialBand a b <;> simp [hk]
    rw [he]
    exact (hf.1 i).indicator hb.nullMeasurableSet
  · filter_upwards [hf.2] with k hk
    by_cases h : k ∈ dialRadialBand a b
    · simpa only [indicator_of_mem h] using hk
    · rw [indicator_of_notMem h]
      exact screen_zero k

def dialRadialRestriction (a b : ℝ) (f : Amp) (hf : Amplitude f) : dialRadialSpace a b := by
  classical
  let g := (dialRadialBand a b).indicator f
  have hg := dialRadialRestriction_valid a b hf
  refine ⟨ampLp g, Fields.ampLp_mem_screenSpace hg, ?_⟩
  filter_upwards [frameRep_ampLp hg] with k hk hb
  exact hk.trans (indicator_of_notMem hb f)

/-- Smooth annular representatives with topological support strictly inside the band. -/
def dialRadialPackets (a b : ℝ) : Submodule ℂ (dialRadialSpace a b) where
  carrier := {u | ∃ f, Annular f ∧ tsupport f ⊆ dialRadialBand a b ∧ ampLp f = (u : RealFrameAmbient)}
  zero_mem' := ⟨0, annular_zero, by simp, ampLp_zero⟩
  add_mem' := by
    rintro u v ⟨f, hf, hsf, he⟩ ⟨g, hg, hsg, hq⟩
    refine ⟨f + g, annular_add hf hg, fun k hk => ?_, ?_⟩
    · exact (tsupport_add f g hk).elim (hsf ·) (hsg ·)
    · exact (ampLp_add hf.1 hg.1).trans (by rw [he, hq]; rfl)
  smul_mem' := by
    rintro z u ⟨f, hf, hsf, he⟩
    refine ⟨z • f, annular_const_smul z hf,
      (tsupport_smul_subset_right (fun _ : Space3 => z) f).trans hsf, ?_⟩
    exact (ampLp_smul z hf.1).trans (by rw [he]; rfl)

private theorem weightedAmp_amplitude {f : Amp} (hf : Amplitude f)
    {χ : Space3 → ℝ} (hc : Continuous χ) (hr : ∀ k, χ k ∈ Icc 0 1) :
    Amplitude (weightedAmp f χ) := by
  refine ⟨fun i => ?_, hf.2.mono fun k hk => screen_smul (χ k : ℂ) hk⟩
  change MemLp (fun k => (χ k : ℂ) * f k i) 2 volume
  apply (hf.1 i).mono ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul
    (hf.1 i).aestronglyMeasurable)
  apply ae_of_all
  intro k
  change ‖(χ k : ℂ) * f k i‖ ≤ ‖f k i‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hr k).2

private theorem pairAmp_weighted_comm (χ : Space3 → ℝ) (f g : Amp) :
    pairAmp (weightedAmp f χ) g = pairAmp f (weightedAmp g χ) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  change conj ((χ k : ℂ) * f k i) * g k i = conj (f k i) * ((χ k : ℂ) * g k i)
  rw [map_mul, Complex.conj_ofReal]
  ring

private theorem ampLp_eq_zero_of_annular_tests {f : Amp} (hf : Amplitude f)
    (h : ∀ g, Annular g → pairAmp g f = 0) : ampLp f = 0 := by
  let Z : Set RealFrameAmbient := {z | ⟪z, ampLp f⟫_ℂ = 0}
  have hZ : IsClosed Z := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  let S : Set RealFrameAmbient := {z | ∃ g, Annular g ∧ ampLp g = z}
  have hSZ : S ⊆ Z := by
    rintro z ⟨g, hg, rfl⟩
    change ⟪ampLp g, ampLp f⟫_ℂ = 0
    rw [ampLp_inner hg.1 hf]
    exact h g hg
  have hs : ampLp f ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Fields.annular_approx_amp hf hε
    refine ⟨ampLp g, ⟨g, hg, rfl⟩, ?_⟩
    rwa [dist_eq_norm, ← ampLp_sub hf hg.1, ampLp_norm (amplitude_sub hf hg.1)]
  exact inner_self_eq_zero.mp (closure_minimal hSZ hZ hs)

/-- Density uses the physical screen and Lebesgue norm. The test cutoffs
have support inside strictly smaller radial bands, including at the origin. -/
theorem dialRadialPackets_dense (a b : ℝ) : Dense (dialRadialPackets a b : Set (dialRadialSpace a b)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  let margin (n : ℕ) := 1 / ((n : ℝ) + 1)
  let U (n : ℕ) := dialRadialBand (a + margin n) (b - margin n)
  choose χ hsupp hsmooth hrange using
    fun n => (dialRadialBand_isOpen (a + margin n) (b - margin n)).exists_contDiff_support_eq (n := ⊤)
  have hχ (n : ℕ) : tsupport (χ n) ⊆ dialRadialBand a b := by
    change closure (Function.support (χ n)) ⊆ _
    rw [hsupp n]
    have hclosed : IsClosed {k : Space3 | a + margin n ≤ ‖k‖ ∧ ‖k‖ ≤ b - margin n} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hsmall : U n ⊆ {k : Space3 | a + margin n ≤ ‖k‖ ∧ ‖k‖ ≤ b - margin n} :=
      fun k hk => ⟨hk.1.le, hk.2.le⟩
    intro k hk
    have h := closure_minimal hsmall hclosed hk
    have hm : 0 < margin n := by dsimp [margin]; positivity
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let f := frameRep (u : RealFrameAmbient)
  have hf : Amplitude f := dialRadialSpace_valid u
  have hz (n : ℕ) : weightedAmp f (χ n) =ᵐ[volume] 0 := by
    have hValid := weightedAmp_amplitude hf (hsmooth n).continuous (fun k => hrange n ⟨k, rfl⟩)
    have h0 : ampLp (weightedAmp f (χ n)) = 0 := by
      apply ampLp_eq_zero_of_annular_tests hValid
      intro g hg
      let p := weightedAmp g (χ n)
      have hp : Annular p := by
        obtain ⟨hamp, hsm, lo, hi, hlo, hhi, hbound⟩ := hg
        refine ⟨weightedAmp_amplitude hamp (hsmooth n).continuous (fun k => hrange n ⟨k, rfl⟩),
          fun i m => ?_, lo, hi, hlo, hhi, fun k hk => ?_⟩
        · change ContDiff ℝ m (fun k => (χ n k : ℂ) * g k i)
          exact (Complex.ofRealCLM.contDiff.comp (contDiff_infty.mp (hsmooth n) m)).mul (hsm i m)
        · simp [p, weightedAmp, hbound k hk]
      have hsup : tsupport p ⊆ dialRadialBand a b := by
        refine (closure_mono ?_).trans (hχ n)
        intro k hk
        change χ n k ≠ 0
        intro he
        exact hk (by simp [p, weightedAmp, he])
      have hSpace : ampLp p ∈ dialRadialSpace a b := by
        refine ⟨Fields.ampLp_mem_screenSpace hp.1, ?_⟩
        filter_upwards [frameRep_ampLp hp.1] with k hk ho
        exact hk.trans (image_eq_zero_of_notMem_tsupport fun h => ho (hsup h))
      let z : dialRadialSpace a b := ⟨ampLp p, hSpace⟩
      have hmem : z ∈ dialRadialPackets a b := ⟨p, hp, hsup, rfl⟩
      have hpair := (Submodule.mem_orthogonal _ _).mp hu z hmem
      change ⟪ampLp p, (u : RealFrameAmbient)⟫_ℂ = 0 at hpair
      rw [← Fields.screen_rep (⟨u, u.property.1⟩ : Fields.screenSpace),
        ampLp_inner hp.1 hf, pairAmp_weighted_comm] at hpair
      exact hpair
    exact (frameRep_ampLp hValid).symm.trans (h0 ▸ realFrame_rep_zero)
  have hz' : ∀ᵐ k ∂volume, ∀ n, weightedAmp f (χ n) k = 0 := ae_all_iff.mpr hz
  have hu0 : f =ᵐ[volume] 0 := by
    filter_upwards [hz', u.property.2] with k hzero hout
    by_cases hk : k ∈ dialRadialBand a b
    · have hleft : a < ‖k‖ := hk.1
      have hright : ‖k‖ < b := hk.2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright))
      have hn' : margin n < min (‖k‖ - a) (b - ‖k‖) := hn
      have hkn : k ∈ U n := ⟨by linarith [(lt_min_iff.mp hn').1], by linarith [(lt_min_iff.mp hn').2]⟩
      have hχnz : χ n k ≠ 0 := by
        change k ∈ Function.support (χ n)
        rwa [hsupp n]
      have hzero' := hzero n
      change χ n k • f k = 0 at hzero'
      exact (smul_eq_zero.mp hzero').resolve_left hχnz
    · exact hout hk
  apply Subtype.ext
  exact frameRep_ext (hu0.trans realFrame_rep_zero.symm)

end QG.Scalar.Laboratory
