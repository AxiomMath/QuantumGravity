import QG.Scalar.Measurements.Area.Multipoles.FlatMarkCoordinates
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! The tangent and its inverse at the opening of a strict-cap singleton history. -/

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (boundedReal_limit x_add x_smul xNorm_add_le xNorm_smul)
open QG.Scalar.Fields (energy_toAmp_ae)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private l2Limit_unique from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private start_eq from QG.Scalar.Measurements.Area.Multipoles.FlatMarkCoordinates

theorem stationVary_initial {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} (hS : Canonical.Linearizes e S)
    {z : Label} (hz : xNorm 6 (energyData c z) < e.small) {f : Amp} (hf : Amplitude f) :
    (S [(z,0)]).direct f =ᵐ[volume] f ∧ (S [(z,0)]).inverse f =ᵐ[volume] f := by
  let y := energyData c z
  have hδ : e.small ∈ Ioc 0 e.small := ⟨e.positive.2.1, le_rfl⟩
  have hy : SmoothEnergy y := QG.Canonical.CarrierLabels.smoothLabels c z
  have hReg : QG.Canonical.Regular e [(z, 0)] := by
    intro i
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hRestart : QG.Canonical.restart e [(z, 0)] i.val = y := by
      simp [y, QG.Canonical.restart, QG.Canonical.follow]
    refine ⟨hRestart ▸ hy, e.small, hδ.1, ?_, ?_, ?_⟩
    · rw [hRestart]
      exact hz.le
    · simpa only [add_zero] using hδ.2
    · simpa [hi] using e.positive.2.2.1.le
  have hBase := start_eq (e := e) hy hz.le hδ
  have hLabel (u : Label) : (S [(z, 0)]).direct (amplitude c.hbar u) =ᵐ[volume] amplitude c.hbar u := by
    have hu := QG.Canonical.CarrierLabels.smoothLabels c u
    have hNear : ∀ᶠ s : ℝ in 𝓝[≠] 0, xNorm 6 y + |s| * xNorm 6 (energyData c u) < e.small := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      have hCont : Continuous (fun s : ℝ => xNorm 6 y + |s| * xNorm 6 (energyData c u)) :=
        continuous_const.add (continuous_abs.mul continuous_const)
      exact hCont.continuousAt.eventually (gt_mem_nhds (by simpa only [abs_zero, zero_mul, add_zero] using hz))
    let quotient (s : ℝ) := toAmp c (s⁻¹ • (QG.Canonical.follow e [(z, 0)] (s • energyData c u) -
      QG.Canonical.follow e [(z, 0)]))
    have hQuotient : ∀ᶠ s in 𝓝[≠] 0, quotient s =ᵐ[volume] amplitude c.hbar u := by
      filter_upwards [hNear, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with s hs hs₀
      have hne : s ≠ 0 := hs₀
      have hSize : xNorm 6 (s • energyData c u + y) ≤ e.small := by
        refine (xNorm_add_le (x_smul s (hu 6)) (hy 6)).trans ?_
        rw [xNorm_smul s (hu 6), add_comm]
        exact hs.le
      have hVar := start_eq (e := e) (fun m => x_add (x_smul s (hu m)) (hy m)) hSize hδ
      have hEnergy : s⁻¹ • (e.flow (s • energyData c u + y) 0 - e.flow y 0) =ᵐ[volume] energyData c u := by
        filter_upwards [hBase, hVar] with k hk₀ hk
        simp only [Pi.smul_apply, Pi.sub_apply, hk₀, hk, Pi.add_apply, add_sub_cancel_right,
          smul_smul, inv_mul_cancel₀ hne, one_smul]
      refine EventuallyEq.trans ?_ (energy_toAmp_ae c u)
      filter_upwards [hEnergy] with k hk
      simp [quotient, QG.Canonical.follow, toAmp, weightedAmp, y, hk]
    have hAmp := amplitude_valid c.quantum u
    have hLimit : L2Limit (𝓝[≠] (0 : ℝ)) quotient (amplitude c.hbar u) := by
      refine ⟨hAmp, hQuotient.mono (fun _ hs => amplitude_congr hs.symm hAmp), ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hQuotient] with s hs
      rw [norm_congr (hs.sub EventuallyEq.rfl), sub_self, normAmp_zero]
    exact l2Limit_unique (hS _ hReg u).2 hLimit
  have hDirect {a : Amp} (ha : Amplitude a) : (S [(z, 0)]).direct a =ᵐ[volume] a := by
    obtain ⟨u, hApprox⟩ := label_approx c.quantum ha
    have hAmp (n : ℕ) := amplitude_valid c.quantum (u n)
    have hLimit : L2Limit atTop (fun n => amplitude c.hbar (u n)) a :=
      ⟨ha, Eventually.of_forall hAmp, (ampLp_tendsto hAmp ha).mp hApprox⟩
    have hMapped (n : ℕ) := mapValid (S [(z, 0)]).continuous.1 (hAmp n)
    have hMappedLimit : L2Limit atTop (fun n => (S [(z, 0)]).direct (amplitude c.hbar (u n))) a := by
      refine ⟨ha, Eventually.of_forall hMapped, (ampLp_tendsto hMapped ha).mp ?_⟩
      exact hApprox.congr (fun n => (ampLp_congr (hMapped n) (hAmp n) (hLabel (u n))).symm)
    exact l2Limit_unique (boundedReal_limit (S [(z, 0)]).continuous.1 hLimit) hMappedLimit
  have hInverse := mapValid (S [(z, 0)]).continuous.2 hf
  exact ⟨hDirect hf, (hDirect hInverse).symm.trans ((S [(z, 0)]).onto f hf).1⟩

end QG.Scalar.Measurements.Stations
