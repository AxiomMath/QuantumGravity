import QG.Scalar.Dynamics.Einstein.Response.ResponseLabelDecode
import QG.Scalar.Fields.Returns.Laws.ScalarParity

/-! One amplitude representative for the derivative in all weighted label norms. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

theorem response_label_derivative {x : ℝ → Amp} {u : ℝ}
    (h : ∀ᶠ t in 𝓝 u, Amplitude (x t) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (x t)))
    (hs : ∀ m, ContDiffAt ℝ 3 (fun t => ampLp (weightAmp (labelWeight m) (x t))) u)
    {k : ℕ} (hk : k ≤ 3) :
    ∃ d : Amp, Amplitude d ∧ ∀ m, Amplitude (weightAmp (labelWeight m) d) ∧
      ampLp (weightAmp (labelWeight m) d) =
        iteratedDeriv k (fun t => ampLp (weightAmp (labelWeight m) (x t))) u := by
  have hValid (m : ℕ) : ∀ᶠ t in 𝓝 u, Amplitude (x t) ∧ Amplitude (weightAmp (labelWeight m) (x t)) :=
    h.mono fun _ ht => ⟨ht.1, ht.2 m⟩
  obtain ⟨d, hd, _, hRep, _⟩ := response_label_decode 0 (hValid 0) (hs 0) hk
  refine ⟨d, hd, fun m => ?_⟩
  obtain ⟨e, he, hWeighted, hRep', hDeriv⟩ := response_label_decode m (hValid m) (hs m) hk
  have hEq : d =ᵐ[volume] e := by
    have hRead := frameRep_ampLp hd
    rw [hRep.trans hRep'.symm] at hRead
    exact hRead.symm.trans (frameRep_ampLp he)
  have hWeightedEq : weightAmp (labelWeight m) d =ᵐ[volume] weightAmp (labelWeight m) e :=
    hEq.mono fun q hq => by simp only [weightAmp, hq]
  have hdWeighted := (amplitude_congr hWeightedEq).mpr hWeighted
  exact ⟨hdWeighted, (ampLp_congr hdWeighted hWeighted hWeightedEq).trans hDeriv⟩

end QG.Scalar.Dynamics.Einstein
