import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentSupport
import QG.Scalar.BlackHoles.Records.Memory.EntropyCommonSupport

/-! Finite measured entropy on the common coherent cut support. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Finite measured-retained entropy on one actual output state, using the
common coherent support on every selected cut. -/
theorem run_centralCoherentCutEntropy_retained (V : Run Q r) (ρ : State Letters)
    (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    (hρ : Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ)
    {Y : Set ℝ} {last : ℕ} {η : ℝ} (hR : 0 < R) (hη : η ≤ 1)
    (herror : ErrorLE V.read.record.pull (V.inverse.read 0) η)
    (hdates : ∀ y ∈ Y, 120 ≤ y ∧ y ≤ V.read.last ∧ measuredPrefixLength Q.route y ≤ last)
    (τ : Path Q.timing)
    (hret : ∀ m ≤ last,
      0 < ((selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
        (centralInputMatrix Q v))ᴴ *
        selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
          (centralInputMatrix Q v)).trace.re) :
    ∃ a : State Q.tape.H, Reduced V.read.record.pull ρ a ∧ ∀ y, ∀ hy : y ∈ Y,
      let m := measuredPrefixLength Q.route y
      let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
        (centralInputMatrix Q v)
      ∃ H, V.read.d.size a (Q.tape.through y) H ∧
        |H - thermalPeakRetainedEntropy Q.timing m τ r (centralInputMatrix Q v)
          (hret m (hdates y hy).2.2)| ≤
          η * (2 + Real.log (Module.finrank ℂ (centralCoherentCut V y).E) - Real.log η) +
            Real.log 3 + Real.log 2 +
            (1 - (Wᴴ * W).trace.re) *
              Real.log (Fintype.card (Σ e : Fin (Q.start + 1), Fin (D d R e.val))) := by
  obtain ⟨α, hα⟩ := channelState V.read.record ρ
  have hα' : Reduced V.read.record.pull ρ α := fun T => (hα T).symm
  have hcmp := herror
  obtain ⟨_, Z, hp, _⟩ := hcmp
  obtain ⟨β, hβ⟩ := channelState Z ρ
  have hβ' : Reduced (V.inverse.read 0) ρ β := fun T => by
    rw [(hp T).2]
    exact (hβ T).symm
  have hd := predual_of_error herror (Set.mem_univ ρ) hα' hβ'
  let X := centralInputMatrix Q v
  have hX : (Xᴴ * X).trace = 1 := centralInputMatrix_trace Q v hv
  have hbare := run_centralMeasuredBareGram_of_purification V ρ hR v hv hρ Y
    (fun y hy => (hdates y hy).1) τ
  refine ⟨α, hα', fun y hy => ?_⟩
  let S := Q.tape.through y
  let K := V.occupiedRead.coords
  obtain ⟨H, G, hH, hG, hclock⟩ :=
    cut_entropy_common_support V.read.d S (centralCoherentCutIso V y)
      (centralCoherentCut_actual V y hα')
      (centralCoherentCut_ideal V hR (hdates y hy).1 hβ')
      hd hη
  obtain ⟨w₀, I, L, J₀, q, u, hI, hw, hq, hu, hS, hg⟩ := hbare β hβ' y hy
  let : FiniteDimensional ℂ I.E := hI
  obtain ⟨G', hG', hidle⟩ := measuredEntropy_remove_idle K hw J₀ hq hu hS hg
  have he := measuredSize_unique V.read.d hG hG'
  have hdiscard := measuredEntropy_discard Q.timing hR r (measuredPrefixLength_le_total Q.route y)
    τ X hX (hret _ (hdates y hy).2.2)
  subst G'
  exact ⟨H, hH, ((abs_sub_le _ G _).trans
    (add_le_add hclock ((abs_sub_le _ _ _).trans (add_le_add hidle hdiscard)))).trans_eq (by ring)⟩

end QG.Scalar.Records
