import QG.Scalar.Scattering.DatedPackets.DatedFlightLegCut
import QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry
import QG.Scalar.Scattering.Products.OrderedBlock

/-! Extension of the coherent gap identity to the bounded adjacent block. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private config_total from QG.Boson.Removal.Extension
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private clusterPowerOutside clusterPowerOutside_measurable clusterPowerLegCut
  clusterPowerLegCut_expVec from QG.Scalar.Scattering.Clustering.ClusterPowerDense

/-- The one-to-two operator on the active factor with `m` common legs. -/
def datedGapBlock {H : Hilbert} (S : Sectors H) (m : ℕ) (B : Op H) : Op H :=
  orderedBlock S 2 1 B m

/-- The coherent spectator identity on amplitudes vanishing outside the closed ball. -/
def DatedGapLiftOnBall {H : Hilbert} (S : Sectors H) (m : ℕ) (R : ℝ) (A B : Op H) : Prop :=
  ∀ f g : Amp, Amplitude f → Amplitude g →
    (∀ k, R < ‖k‖ → f k = 0) → (∀ k, R < ‖k‖ → g k = 0) →
    ⟪datedGapPower S (2+m) f, A (datedGapPower S (1+m) g)⟫_ℂ =
      ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ *
        ⟪datedGapPower S 2 f, B (datedGapPower S 1 g)⟫_ℂ

variable {c : Constants} {x : Realized c}

private theorem datedGap_cut_config (p : Packets x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (R : ℝ) (a : realFrameSpace) :
    ∃ (b : realFrameSpace) (f : Amp), Amplitude f ∧ (∀ k, R < ‖k‖ → f k = 0) ∧
      datedFlightLegCut S R (S.expVec (configuration a)) = S.expVec (configuration b) ∧
      S.expVec (configuration b) = S.expVec f := by
  let f := (clusterPowerOutside R)ᶜ.indicator (configuration a)
  have hf : Amplitude f := amplitude_offBand (clusterPowerOutside_measurable R) (config_valid a)
  obtain ⟨b, hb, _⟩ := datedFlight_power_mask p S hF R a
  have hmask : configuration b =ᵐ[volume] f := by
    refine (Boson.undo_congr hb).trans (ae_of_all _ fun k => ?_)
    by_cases hk : ‖k‖ ≤ R
    · have hOutside : k ∈ (clusterPowerOutside R)ᶜ := not_lt_of_ge hk
      rw [show f k = configuration a k from indicator_of_mem hOutside _]
      funext i
      simp [configuration, undoScalar, hk]
    · have hOutside : k ∉ (clusterPowerOutside R)ᶜ :=
        notMem_compl_iff.mpr (show k ∈ clusterPowerOutside R from lt_of_not_ge hk)
      rw [show f k = 0 from indicator_of_notMem hOutside _]
      funext i
      simp [undoScalar, hk]
  have hExp := S.expVec_congr (config_valid b) hf hmask
  refine ⟨b, f, hf, fun k hk => ?_, ?_, hExp⟩
  · exact indicator_of_notMem
      (notMem_compl_iff.mpr (show k ∈ clusterPowerOutside R from hk)) _
  · change clusterPowerLegCut S R (S.expVec (configuration a)) = S.expVec (configuration b)
    exact (clusterPowerLegCut_expVec S R (config_valid a)).trans hExp.symm

/-- Equality on coherent powers in the closed ball determines the adjacent
matrix for every pair fixed by the common momentum leg cut. -/
theorem datedGap_block (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (A B : Op x.H) (h : DatedGapLiftOnBall S m R A B)
    {u v : x.H.E} (hu : datedFlightLegCut S R u = u) (hv : datedFlightLegCut S R v = v) :
    ⟪orderedCount S (2+m) u, A (orderedCount S (1+m) v)⟫_ℂ = ⟪u, datedGapBlock S m B v⟫_ℂ := by
  let P := datedFlightLegCut S R
  let L := P ∘L orderedCount S (2+m) ∘L A ∘L orderedCount S (1+m) ∘L P
  let K := P ∘L datedGapBlock S m B ∘L P
  have hPadj : P.adjoint = P := (datedFlight_leg_cut p S hF hR).1
  have hLK : L = K := by
    apply onTotal (config_total S)
    intro b
    apply eqByTotal (config_total S)
    intro a
    let E (q : realFrameSpace) := S.expVec (configuration q)
    change ⟪E a, P (orderedCount S (2+m) (A (orderedCount S (1+m) (P (E b)))))⟫_ℂ =
      ⟪E a, P (datedGapBlock S m B (P (E b)))⟫_ℂ
    rw [← P.adjoint_inner_left, ← P.adjoint_inner_left, hPadj]
    obtain ⟨a', f, hf, hfR, hCutA, hExpA⟩ := datedGap_cut_config p S hF R a
    obtain ⟨b', g, hg, hgR, hCutB, hExpB⟩ := datedGap_cut_config p S hF R b
    change P (E a) = E a' at hCutA
    change P (E b) = E b' at hCutB
    rw [hCutA, hCutB, ← (orderedCount S (2+m)).adjoint_inner_left, orderedCount_adjoint]
    change ⟪orderedPower S (2+m) a', A (orderedPower S (1+m) b')⟫_ℂ =
      ⟪E a', orderedBlock S 2 1 B m (E b')⟫_ℂ
    rw [orderedBlock_pair, mul_comm]
    simpa only [datedGapPower, ← hExpA, ← hExpB, orderedPower] using h f g hf hg hfR hgR
  have hPair := congrArg (fun z : x.H.E => ⟪u, z⟫_ℂ) (DFunLike.congr_fun hLK v)
  change ⟪u, P (orderedCount S (2+m) (A (orderedCount S (1+m) (P v))))⟫_ℂ =
    ⟪u, P (datedGapBlock S m B (P v))⟫_ℂ at hPair
  rw [← P.adjoint_inner_left, ← P.adjoint_inner_left, hPadj, hu, hv,
    ← (orderedCount S (2+m)).adjoint_inner_left, orderedCount_adjoint] at hPair
  exact hPair

/-- The same adjacent matrix on the free-energy spectral window at `c.hbar * R`. -/
theorem datedGap_block_lowEnergy (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (A B : Op x.H) (h : DatedGapLiftOnBall S m R A B)
    {u v : x.H.E} (hu : boundedEnergy x (c.hbar * R) u) (hv : boundedEnergy x (c.hbar * R) v) :
    ⟪orderedCount S (2+m) u, A (orderedCount S (1+m) v)⟫_ℂ = ⟪u, datedGapBlock S m B v⟫_ℂ := by
  obtain ⟨_, _, _, _, hFix, _⟩ := datedFlight_leg_cut p S hF hR
  exact datedGap_block p S hF hR m A B h (hFix u hu) (hFix v hv)

end QG.Scalar.Scattering
