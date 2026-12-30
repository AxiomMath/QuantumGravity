import QG.Scalar.Measurements.Stations.Pulses.StationPrefixBound
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderFold

/-! Apply the prefix estimate to the literal writer and predicted reader covariances. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}

def stationPredictionWriterAxes (W : Writer w S P A E θ L C) (i : Fin k.s) :
    AxisIndex ↥(groupAt k i none) → Amp :=
  returnedGroup w S (P.z θ.val) L (2*W.σ) W.T (groupAt k i none) 0

/-- All writer groups share one returned frame at one mark, so the
off-block skew is exactly zero by the disjoint group membership. -/
private theorem writerAxes_skew_zero (W : Writer w S P A E θ L C) (hL : 0 < L)
    {i q : Fin k.s} (hi : i ≠ q) (p : AxisIndex ↥(groupAt k i none))
    (j : AxisIndex ↥(groupAt k q none)) :
    stationSkew (stationPredictionWriterAxes W i) (stationPredictionWriterAxes W q) p j = 0 := by
  let U : Finset k.Ports := Finset.univ
  let G := returnedGroup w S (P.z θ.val) L (2*W.σ) W.T U 0
  let pp : AxisIndex ↥U := (⟨p.1.val, Finset.mem_univ _⟩, p.2)
  let jj : AxisIndex ↥U := (⟨j.1.val, Finset.mem_univ _⟩, j.2)
  have he :=
    congrFun (congrFun (stationSkew_canonical
      (stationReturnedGroup_shift S (P.z θ.val) hL (2*W.σ) W.T U)) pp) jj
  change stationSkew (stationPredictionWriterAxes W i) (stationPredictionWriterAxes W q) p j =
      symplecticMatrix ↥U pp jj at he
  have hp := p.1.property
  have hj := j.1.property
  simp only [groupAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp hj
  have hport : p.1.val ≠ j.1.val := by
    intro h
    exact hi (hp.symm.trans ((congrArg (fun p : k.Ports => p.2.1) h).trans hj))
  have hindex : pp.1 ≠ jj.1 := fun h => hport (congrArg Subtype.val h)
  rw [he]
  simp [symplecticMatrix, hindex]

theorem stationPredictionWriterCovariance_bound (W : Writer w S P A E θ L C)
    (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R)
    (hS : StationPrefixSynthesisBound (stationPredictionWriterAxes W) Finset.univ R)
    {f h : Amp} (hf : Amplitude f) (hh : Amplitude h) :
    |stationPredictionWriterCovariance W f h| ≤
      stationPrefixBoundConstant R 2 (2*(k.level : ℝ)+1) * normAmp f * normAmp h := by
  let l := List.ofFn (fun i : Fin k.s => i)
  have hl : l.Nodup := List.nodup_ofFn_ofInjective fun _ _ h => h
  have hset : l.toFinset = Finset.univ := by ext i; simp [l]
  have hvalid (i : Fin k.s) : ∀ j, Amplitude (stationPredictionWriterAxes W i j) :=
    stationAxis_valid (stationReturnedGroup_shift S (P.z θ.val) hL (2*W.σ) W.T (groupAt k i none))
  have hs : StationPrefixSynthesisBound (stationPredictionWriterAxes W) l.toFinset R := hset ▸ hS
  have hOff : ∀ i ∈ l, ∀ q ∈ l, i ≠ q → ∀ p j,
      |stationSkew (stationPredictionWriterAxes W i) (stationPredictionWriterAxes W q) p j| ≤ (0:ℝ) := by
    intro i _ q _ hi p j
    simp [writerAxes_skew_zero W hL hi p j]
  have hVac : ∀ f h, Amplitude f → Amplitude h →
      |2 * (pairAmp f h).re| ≤ 2 * normAmp f * normAmp h := by
    intro f h hf hh
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (pair_bound hf hh)) (by norm_num)
  exact stationPrefixCovariance_fold_bound hvalid l hl hR (by norm_num) (by norm_num)
    hs hOff (by norm_num) hVac hf hh

local notation "Row" => StationRows.Group k A.layout.rows

theorem stationPredictionReaderCovariance_bound (D : Reader w S A T)
    (W : Writer w S P A E θ L C) (hL : 0 < L) (r : Record) (l : List Row) (hl : l.Nodup)
    {R₀ R δ : ℝ} (hR₀ : 0 ≤ R₀) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hW : StationPrefixSynthesisBound (stationPredictionWriterAxes W) Finset.univ R₀)
    (hS : StationPrefixSynthesisBound (stationPredictionReaderAxes D r) l.toFinset R)
    (hOff : ∀ i ∈ l, ∀ q ∈ l, i ≠ q → ∀ p j,
      |stationSkew (stationPredictionReaderAxes D r i) (stationPredictionReaderAxes D r q) p j| ≤ δ)
    (hsmall : δ * stationPrefixAxisCount A.layout.group l.toFinset ≤ 1/2)
    {f h : Amp} (hf : Amplitude f) (hh : Amplitude h) :
    |stationPredictionReaderCovariance D W r l f h| ≤
      stationPrefixBoundConstant R (stationPrefixBoundConstant R₀ 2 (2*(k.level : ℝ)+1)) 1 *
        normAmp f * normAmp h := by
  have hvalid (i : Row) : ∀ j, Amplitude (stationPredictionReaderAxes D r i j) :=
    stationAxis_valid (stationReturnedGroup_shift S (P.z (T.estimate r).val) hL
      (D.date r i) (D.frame r i) (A.layout.group i))
  exact stationPrefixCovariance_fold_bound hvalid l hl hR
    (by unfold stationPrefixBoundConstant; positivity) hδ hS hOff hsmall
    (fun _ _ => stationPredictionWriterCovariance_bound W hL hR₀ hW) hf hh

end QG.Scalar.Measurements.Stations
