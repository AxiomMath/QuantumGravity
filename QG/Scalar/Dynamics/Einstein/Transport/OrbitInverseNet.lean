import QG.Scalar.Geometry.Flow.StrongTransport
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTangentCompact

/-! Total boundedness under inverse tangent maps on moving amplitudes. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (AmpCore TangentBound)
open private boundedReal_dist from QG.Scalar.Geometry.Flow.StrongTransport

set_option autoImplicit false

/-- A uniform inverse bound extends total boundedness on each fixed core
direction to any moving direction with a totally bounded amplitude range. -/
theorem orbit_inverse_net {c : Constants} {K : ℝ} {R : ℕ → Tangent}
    (hR : ∀ n, TangentBound K (R n))
    (hCore : ∀ v, AmpCore c v →
      TotallyBounded (range fun n => ampLp ((R n).inverse (toAmp c v))))
    {a : ℕ → Amp} (ha : ∀ n, Amplitude (a n))
    (hNet : TotallyBounded (range fun n => ampLp (a n))) :
    TotallyBounded (range fun n => ampLp ((R n).inverse (a n))) := by
  classical
  have hK : 0 < K := zero_lt_one.trans_le (hR 0).1
  apply totallyBounded_range_of_eventual_approx
  intro ε hε
  let δ := (ε / K) / 2
  have hδ : 0 < δ := half_pos (div_pos hε hK)
  obtain ⟨J, hSubset, hFinite, hCover⟩ := Metric.finite_approx_of_totallyBounded hNet δ hδ
  let : Finite J := hFinite
  choose j hj using fun w : J => hSubset w.property
  have hDense (w : J) : ∃ v : Amp, AmpCore c v ∧ dist w.val (ampLp (toAmp c v)) < δ := by
    obtain ⟨z, hz⟩ := label_approx c.quantum (ha (j w))
    let v (k : ℕ) := energyData c (z k)
    have hv (k : ℕ) : AmpCore c (v k) :=
      ⟨QG.Canonical.CarrierLabels.smoothLabels c _, energy_toAmp c _⟩
    have hConv : Tendsto (fun k => ampLp (toAmp c (v k))) atTop (𝓝 w.val) := by
      rw [← hj w]
      exact hz.congr fun k => (ampLp_congr (hv k).2 (amplitude_valid c.quantum _)
        (energy_toAmp_ae c _)).symm
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hConv δ hδ).exists
    exact ⟨v k, hv k, by rwa [dist_comm]⟩
  choose v hv hDist using hDense
  have hClose (n : ℕ) : ∃ w : J, dist (ampLp (a n)) (ampLp (toAmp c (v w))) < ε / K := by
    obtain ⟨z, hz, hNear⟩ := mem_iUnion₂.mp (hCover (mem_range_self n))
    let w : J := ⟨z, hz⟩
    refine ⟨w, (dist_triangle _ w.val _).trans_lt ?_⟩
    exact (add_lt_add (Metric.mem_ball.mp hNear) (hDist w)).trans_eq (add_halves _)
  choose centre hCentre using hClose
  let u (n : ℕ) := ampLp ((R n).inverse (toAmp c (v (centre n))))
  have hu : TotallyBounded (range u) := by
    apply (totallyBounded_iUnion.mpr (fun w : J => hCore (v w) (hv w))).subset
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨centre n, mem_range_self n⟩
  refine ⟨u, hu, Eventually.of_forall fun n => ?_⟩
  have hLip := boundedReal_dist (R n).continuous.2
    (fun f hf => ((hR n).2 f hf).2) (ha n) (hv (centre n)).2
  calc
    _ ≤ K * dist (ampLp (a n)) (ampLp (toAmp c (v (centre n)))) := hLip
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left (hCentre n).le hK.le
    _ = ε := by rw [mul_comm K, div_mul_cancel₀ _ hK.ne']

end QG.Scalar.Dynamics.Einstein
