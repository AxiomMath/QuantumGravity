import QG.Scalar.Measurements.Stations.Readout.StationReaderEnergy
import QG.Scalar.Measurements.Stations.Pulses.StationArrayPrefix

/-! Choose the individual column tolerances after fixing the array.
The resulting covariance constant depends only on the design norm and code level. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares QG.Boson Canonical Canonical.Stations Canonical.StationFlags
open QG.Scalar.Geometry
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {w : Field x}
  {χ : Test} {b L C : ℝ} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅}

open Filter
open scoped Topology
open private equatorialWriter_valid from QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry

variable {R K B : ℝ}

def stationArrayCovarianceCap (R : ℝ) (level : ℕ) : ℝ :=
  stationPrefixBoundConstant R (stationPrefixBoundConstant R 2 (2*(level : ℝ)+1)) 1

theorem stationArrayCovarianceCap_nonneg (R : ℝ) (level : ℕ) :
    0 ≤ stationArrayCovarianceCap R level := by
  unfold stationArrayCovarianceCap stationPrefixBoundConstant
  positivity

private theorem prefixCap_mono {r k : ℝ} (d : ℝ) (hr : 0 ≤ r)
    (hk : 0 ≤ k) (hR : r ≤ R) (hK : k ≤ K) :
    stationPrefixBoundConstant r k d ≤ stationPrefixBoundConstant R K d := by
  unfold stationPrefixBoundConstant
  have hK₀ := hk.trans hK
  gcongr

theorem stationSynthesisBound.enlarge {ι : Type} [Fintype ι] {f : AxisIndex ι → Amp}
    (h : stationSynthesisBound f K) (hKR : K ≤ R) : stationSynthesisBound f R :=
  fun a => (h a).trans (mul_le_mul_of_nonneg_right hKR (Real.sqrt_nonneg _))

private theorem arrayTolerance (A : Slots P k) (B : ℝ) (hKR : K < R) :
    ∃ ε > 0,
      stationPrefixPerturbedNorm (fun i => groupAt k i none) Finset.univ K (B*ε) ≤ R ∧
      stationPrefixPerturbedNorm A.layout.group Finset.univ K (B*ε) ≤ R ∧
      stationPrefixPerturbedSkew K (B*ε) * stationPrefixAxisCount A.layout.group Finset.univ ≤ 1/2 := by
  have small (g : ℝ → ℝ) (a : ℝ) (hc : Continuous g) (hg : g 0 < a) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), g ε < a :=
    (hc.continuousAt.continuousWithinAt).eventually (gt_mem_nhds hg)
  have hw : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      stationPrefixPerturbedNorm (fun i => groupAt k i none) Finset.univ K (B*ε) < R := by
    apply small
    · unfold stationPrefixPerturbedNorm
      fun_prop
    · simpa only [stationPrefixPerturbedNorm,mul_zero,zero_mul,add_zero] using hKR
  have hr : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      stationPrefixPerturbedNorm A.layout.group Finset.univ K (B*ε) < R := by
    apply small
    · unfold stationPrefixPerturbedNorm
      fun_prop
    · simpa only [stationPrefixPerturbedNorm,mul_zero,zero_mul,add_zero] using hKR
  have hs : ∀ᶠ ε in 𝓝[>] (0:ℝ), stationPrefixPerturbedSkew K (B*ε) *
      stationPrefixAxisCount A.layout.group Finset.univ < 1/2 := by
    apply small
    · unfold stationPrefixPerturbedSkew
      fun_prop
    · norm_num [stationPrefixPerturbedSkew]
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,hw',hr',hs'⟩ := (hp.and (hw.and (hr.and hs))).exists
  exact ⟨ε,he,hw'.le,hr'.le,hs'.le⟩

/-- The writer synthesis used to set the levels is available on
the installed columns before either apparatus has been built. -/
theorem stationWriter_synthesis (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) (A : Slots P k)
    (hKR : K < R) :
    ∃ ε > 0, ∀ θ : P.box,
      stationBoundedAxesOn N b K (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s)) →
      ∀ t ∈ Icc 0 P.time, ∀ L > 0, ∀ (X : OscFrame w k.Ports)
        (raw : AxisIndex k.Ports → Amp) {η : ℝ}, η ≤ ε →
      StationSources.corrected b L η (fun i => held S P θ L t (A.sample θ i.1 i.2)) raw (axis X) →
      ∀ i, stationSynthesisBound (returnedGroup w S (P.z θ.val) L t X (groupAt k i none) 0) R := by
  obtain ⟨B,hB,h⟩ := stationPrior_transport hF
  have hb : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨ε,hε,hw,_⟩ := arrayTolerance A B hKR
  refine ⟨ε,hε,?_⟩
  intro θ hRows t ht L hL X raw η hη hc i
  let G := fun i => returnedGroup w S (P.z θ.val) L t X (groupAt k i none) 0
  have hI := (stationArray_idealSynthesis A θ hRows).1
  have hG (l) := stationAxis_valid (stationReturnedGroup_shift S (P.z θ.val) hL t X
    (groupAt k l none))
  have hErr (l : Fin k.s) (_ : l ∈ Finset.univ) (j : AxisIndex ↥(groupAt k l none)) :
      normAmp (G l j - stationEquatorialWriterAxes A θ l j) ≤ B*ε := by
    simp only [G,returnedGroup,add_zero]
    refine (stationReturnedAxis_error _ hL hb ?_ (stationAxis_valid X.skew (j.1.val,j.2))
      (equatorialWriter_valid l j) (hc.2.1 (j.1.val,j.2)).2.2.2).trans
        (mul_le_mul_of_nonneg_left hη hb)
    exact fun f hf => (((h (P := P) θ).1 t ht).1.2 f hf).2
  exact ((hI.perturb (g := G) hG equatorialWriter_valid
    (mul_nonneg hb hε.le) hErr).group (Finset.mem_univ i)).enlarge hw

/-- One positive tolerance suffices for every fitted member, date,
record and mask. The estimates hold on every sublist with no repetitions. -/
theorem stationReader_covariance_bound (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (A : Slots P k) (hK : 0 ≤ K) (hKR : K < R) :
    ∃ ε > 0, ∀ {C₅ : Encoder} {E : Code k C₅} {L C : ℝ} {T : PilotPlan w P N L C}
      (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C), 0 < L →
      D.approximationError ≤ ε → ∀ r ∈ T.records,
      (W (T.estimate r)).approximationError ≤ ε →
      stationBoundedAxesOn N b K (fun i s => stationEquatorialReaderAxis A (T.estimate r) (i,s)) →
      (∀ i, stationSynthesisBound (stationPredictionReaderAxes D r i) R) ∧
      ∀ l : List (StationRows.Group k A.layout.rows), l.Nodup →
        ∀ f h, Amplitude f → Amplitude h →
        |stationPredictionReaderCovariance D (W (T.estimate r)) r l f h| ≤
          stationArrayCovarianceCap R k.level * normAmp f * normAmp h := by
  obtain ⟨B,hB,h⟩ := stationPrior_transport hF
  have hb : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨ε,hε,hw,hr,hs⟩ := arrayTolerance A B hKR
  refine ⟨ε,hε,?_⟩
  intro C₅ E L C T D W hL he r hrec hew hRows
  have ht := (h (P := P) (T.estimate r)).1
  obtain ⟨hIw,hIr⟩ := stationArray_idealSynthesis A (T.estimate r) hRows
  have hε' := mul_nonneg hb hε.le
  have hBoth := stationPredictionReaderBounds_of_ideal D W hL r hrec hb hK hK hε' hε'
    (fun f hf => ((ht _ (Ioo_subset_Icc_self (stationWriter_inside (W (T.estimate r))))).1.2 f hf).2)
    (fun i f hf => ((ht _ (Ioo_subset_Icc_self (stationReader_inside D r hrec i))).1.2 f hf).2)
    (mul_le_mul_of_nonneg_left hew hb) (mul_le_mul_of_nonneg_left he hb) hIw hIr hRows.1 hs
  refine ⟨fun i => (hBoth.1 i).enlarge hr,?_⟩
  intro l hl f g hf hg
  refine (hBoth.2 l hl f g hf hg).trans ?_
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ normAmp g from Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ normAmp f from Real.sqrt_nonneg _)
  apply prefixCap_mono 1 _ _ hr
  · exact prefixCap_mono _ (by unfold stationPrefixPerturbedNorm; positivity) (by norm_num) hw le_rfl
  · unfold stationPrefixPerturbedNorm
    positivity
  · unfold stationPrefixBoundConstant
    positivity

end QG.Scalar.Measurements.Stations
