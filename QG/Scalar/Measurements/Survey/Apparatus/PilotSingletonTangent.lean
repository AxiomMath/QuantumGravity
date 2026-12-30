import QG.Scalar.Fields.Peierls.WaitMarkedTangent

/-! Identifying the actual predicted singleton history on the same signed wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
  QG.Scalar.Geometry.Dirichlet
open private l2Limit_unique tangent_inverse_agrees markedDate from QG.Scalar.Fields.Peierls.WaitMarkedTangent

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {S : History → Tangent}

private theorem empty_tangent_inverse (hS : Canonical.Linearizes e S) {f : Amp}
    (hf : Amplitude f) : (S []).inverse f =ᵐ[volume] f := by
  change (S []).inverse f =ᵐ[volume] tangentId.inverse f
  apply tangent_inverse_agrees (c := c) (f := f) _ hf
  intro z
  let v := energyData c z
  have hReg : Canonical.Regular e [] := fun i => Fin.elim0 i
  have hLimit := (hS [] hReg z).2
  have hRay := (rayDerivative_label c z).physical
  change L2Limit (𝓝[≠] (0 : ℝ)) (fun t => toAmp c (t⁻¹ • (t • v - 0)))
    ((S []).direct (amplitude c.hbar z)) at hLimit
  have hRay' : L2Limit (𝓝[≠] (0 : ℝ)) (fun t => toAmp c (t⁻¹ • (t • v - 0))) (toAmp c v) := by
    simpa only [variationQuotient, zero_smul] using hRay
  exact (l2Limit_unique hLimit hRay').trans (QG.Scalar.Fields.energy_toAmp_ae c z)

/-- The already chosen canonical tangent agrees with the actual Einstein
transport on every physical amplitude on the same singleton signed wait.
On its smooth core this also identifies the precise tangent in the PDE. -/
theorem matchedEinstein_singleton_direct (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x), e.flow = F.flow →
        e.small ≤ d → e.time ≤ τ →
        ∀ (S : History → Tangent), Canonical.Linearizes e S →
        ∀ {z : Label} {T : ℝ}, Canonical.Regular e [(z, T)] →
        ∃ R : ℝ → Tangent,
          (∀ t ∈ uIcc (0 : ℝ) T, TangentBound K (R t) ∧
            (∀ a, Amplitude a → (S [(z, t)]).direct a =ᵐ[volume] (R t).direct a) ∧
            (∀ v, AmpCore c v → (S [(z, t)]).direct (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (energyData c z) v t))) ∧
          ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((S [(z, t)]).direct a)) (uIcc 0 T) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, K, hK, hTransport⟩ :=
    QG.Scalar.Fields.matchedEinstein_wait_marked_tangent F
  refine ⟨d, hd, hdF, τ, hτ, hτF, K, hK, ?_⟩
  intro x e hFlow hSmall hTime S hS z T hReg
  let D : History := [(z, T)]
  have hi : 0 < D.length := by simp [D]
  have hWait : waitTime D 0 = T := by simp [D, waitTime]
  have hStart : Canonical.restart e D 0 = energyData c z := by
    simp [D, Canonical.restart, Canonical.follow]
  obtain ⟨R, hR, hStrong, hFactor⟩ := hTransport e hFlow hSmall hTime hReg hi
  have hAgree (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) T) (a : Amp) (ha : Amplitude a) :
      (S [(z, t)]).direct a =ᵐ[volume] (R t).direct a := by
    have ht' : t ∈ uIcc (0 : ℝ) (waitTime D 0) := hWait.symm ▸ ht
    have hDate : atDate D 0 t = [(z, t)] := by
      simpa [D] using (markedDate e hReg hi ht').2
    change (tangentInv (S [(z, t)])).inverse a =ᵐ[volume] (tangentInv (R t)).inverse a
    apply tangent_inverse_agrees (c := c) (f := a) _ ha
    intro z'
    let a' := amplitude c.hbar z'
    have ha' : Amplitude a' := amplitude_valid c.quantum z'
    change (S [(z, t)]).inverse a' =ᵐ[volume] (R t).inverse a'
    have h := hFactor S hS t ht' a' ha'
    rw [hDate, List.take_zero] at h
    exact h.trans (empty_tangent_inverse hS (mapValid (R t).continuous.2 ha'))
  refine ⟨R, fun t ht => ?_, fun a ha => ?_⟩
  · have ht' : t ∈ uIcc (0 : ℝ) (waitTime D 0) := hWait.symm ▸ ht
    refine ⟨(hR t ht').1, hAgree t ht, fun v hv => ?_⟩
    exact (hAgree t ht (toAmp c v) hv.2).trans (hStart ▸ (hR t ht').2.1 v hv)
  · have hCont : ContinuousOn (fun t => ampLp ((R t).direct a)) (uIcc 0 T) := by
      have hc := (hStrong a ha).1
      change ContinuousOn (fun t => ampLp ((R t).direct a)) (uIcc 0 (waitTime D 0)) at hc
      rwa [hWait] at hc
    refine hCont.congr fun t ht => ?_
    exact ampLp_congr
      (mapValid (S [(z, t)]).continuous.1 ha) (mapValid (R t).continuous.1 ha)
      (hAgree t ht a ha)

end QG.Scalar.Laboratory.NativePilotAdmission
