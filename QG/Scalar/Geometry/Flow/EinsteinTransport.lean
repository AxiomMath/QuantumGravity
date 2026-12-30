import QG.Scalar.Geometry.Flow.TangentRestart
import QG.Scalar.Geometry.Flow.SymplecticTransport
import QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
import QG.Scalar.Geometry.Normalization.CoreExtension
import QG.Scalar.Geometry.Flow.CoreTangent

/-! The actual symplectic derivative and its inverse on the entire
physical amplitude space. The common time bound allows a restart from
the reached state. The two weak estimates have the same constant. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Boson Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {F : EinsteinFlow c} {K T S t : ℝ} {x z v w : Amp}

private theorem physical_eq (c : Constants) (h : v =ᵐ[volume] w) :
    toAmp c v =ᵐ[volume] toAmp c w :=
  h.mono fun k hk => by simp only [toAmp, weightedAmp, hk]

namespace TangentInterval

private theorem initial_amplitude (h : F.TangentInterval K x T) (hv : AmpCore c v) :
    Amplitude (toAmp c (F.tangent x v 0)) := by
  have he := physical_eq c (h.initial v hv.1)
  refine ⟨fun i => (memLp_congr_ae (he.fun_comp fun y => y i)).mpr (hv.2.1 i), ?_⟩
  filter_upwards [he, hv.2.2] with k hk hs
  rwa [hk]

theorem physical (h : F.TangentInterval K x T) (hv : AmpCore c v) :
    (∀ t, |t| ≤ T → AmpCore c (F.tangent x v t) ∧
      normAmp (F.tangent x v t) ≤ K * normAmp v) ∧
    ContinuousOn (fun t => ampLp (toAmp c (F.tangent x v t))) (Icc (-T) T) := by
  have he := h.equation v hv.1
  obtain ⟨ha, hc, _⟩ := F.gradient.tangent_amplitude F.subset h.solved he (h.initial_amplitude hv)
  exact ⟨fun t ht => ⟨⟨(he t ht).1, ha t ht⟩, h.bound v hv.1 t ht⟩, hc⟩

theorem symplectic (h : F.TangentInterval K x T) (ht : |t| ≤ T)
    (hv : AmpCore c v) (hw : AmpCore c w) :
    (pairAmp (toAmp c (F.tangent x v t)) (toAmp c (F.tangent x w t))).im =
      (pairAmp (toAmp c v) (toAmp c w)).im := by
  rw [F.gradient.tangent_symplectic F.subset h.solved (h.equation v hv.1)
    (h.equation w hw.1) (h.initial_amplitude hv) (h.initial_amplitude hw) t ht,
    realFrame_pair_congr (physical_eq c (h.initial v hv.1)) (physical_eq c (h.initial w hw.1))]

/-- The reverse energy estimate and symplecticity convert the forward
energy estimate into a physical amplitude estimate with the same bound. -/
theorem core (h : F.TangentInterval K x T) (h' : F.TangentInterval K z S)
    (hK : 1 ≤ K) (ht : |t| < T) (ht' : 2 * |t| ≤ S)
    (hz : F.flow z (-t) =ᵐ[volume] x) :
    CoreOperator c K (fun v => F.tangent x v t) := by
  have hS : |-t| ≤ S := by rw [abs_neg]; linarith [abs_nonneg t]
  let A := fun v => F.tangent x v t
  let B := fun v => F.tangent z v (-t)
  have hA (v : Amp) (hv : AmpCore c v) := (h.physical hv).1 t ht.le
  have hB (v : Amp) (hv : AmpCore c v) := (h'.physical hv).1 (-t) hS
  refine ⟨fun v hv => (hA v hv).1,
    amplitude_transfer_full c (T := A) (U := B) (zero_lt_one.trans_le hK) hA hB ?_,
    fun _ _ hv hw => h.linear ht hv.1 hw.1⟩
  intro v w hv hw
  have hinv : A (B w) =ᵐ[volume] w := by
    simpa only [neg_neg] using h'.inverse h (t := -t) (by rwa [abs_neg])
      (by rw [abs_neg]; exact ht.le) hz hw.1
  have hpair := h.symplectic ht.le hv (hB w hw).1
  change (pairAmp (toAmp c (A v)) (toAmp c (A (B w)))).im = _ at hpair
  rw [realFrame_pair_congr Filter.EventuallyEq.rfl (physical_eq c hinv)] at hpair
  exact hpair

end TangentInterval

/-- Realize a canonical symplectic automorphism, including on amplitudes
of infinite energy. Its direct and inverse maps are fixed on the smooth
core by the derivatives at the two endpoints of the same signed wait. -/
theorem amplitude_transport (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {δ : ℝ} {x : Amp} {t : ℝ}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        |t| ≤ τ / δ → ∃ R : ScalarModel.Tangent, TangentBound K R ∧
          (∀ v, AmpCore c v → R.direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent x v t)) ∧
          (∀ v, AmpCore c v → R.inverse (toAmp c v) =ᵐ[volume]
            toAmp c (F.tangent (F.flow x t) v (-t))) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, K, hK, h⟩ := F.reversible_intervals
  refine ⟨d, hd, hdF, τ, hτ, hτF, K, hK, ?_⟩
  intro δ x t hδ hx hs ht
  obtain ⟨T, S, htT, htT₂, htS, htS₂, h₁, h₂, hback⟩ := h hδ hx hs ht
  have hA := h₁.core h₂ hK htT htS₂ hback
  have hB := h₂.core h₁ hK (t := -t) (by rwa [abs_neg]) (by rwa [abs_neg])
    (by rw [neg_neg])
  have hK₀ := zero_le_one.trans hK
  obtain ⟨A, ha, haK, hA'⟩ := hA.extend hK₀
  obtain ⟨B, hb, hbK, hB'⟩ := hB.extend hK₀
  have hinv (v : Amp) (hv : AmpCore c v) :
      F.tangent x (F.tangent (F.flow x t) v (-t)) t =ᵐ[volume] v ∧
      F.tangent (F.flow x t) (F.tangent x v t) (-t) =ᵐ[volume] v := by
    refine ⟨?_, h₁.inverse h₂ htT₂ htS.le Filter.EventuallyEq.rfl hv.1⟩
    simpa only [neg_neg] using h₂.inverse h₁ (t := -t) (by rwa [abs_neg])
      (by rw [abs_neg]; exact htT.le) hback hv.1
  obtain ⟨R, hRA, hRB, hRK⟩ := core_tangent hK hA hB ha hb haK hbK hA' hB' hinv
    (fun _ _ hv hw => h₁.symplectic htT.le hv hw)
  exact ⟨R, hRK, hRA.symm ▸ hA', hRB.symm ▸ hB'⟩

end QG.Scalar.Geometry.EinsteinFlow
