import QG.Scalar.Scattering.Radial.RadialMotionEntryGeometry
import QG.Scalar.Scattering.Radial.RadialMotionScreened

/-! Weak covariance of the conserving entries under simultaneous finite spin sums. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.RadialForms
open private shellPair shellPair_preserving bracket_motion from
  QG.Scalar.Scattering.Radial.RadialMotionEntryGeometry

private theorem column_gram {ι : Type} [Fintype ι] [DecidableEq ι] (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0)
    (u v : ι → ℂ) (m : ℂ) :
    (∑ a, conj (∑ j, W a j * v j) * m * (∑ i, W a i * u i)) =
      ∑ i, conj (v i) * m * u i := by
  have he (a : ι) :
      conj (∑ j, W a j * v j) * m * (∑ i, W a i * u i) =
        ∑ j, ∑ i, (conj (W a j) * W a i) * (conj (v j) * m * u i) := by
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ j, ∑ i, (∑ a, conj (W a j) * W a i) * (conj (v j) * m * u i) := by
      simp only [he, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp [hW, ite_mul]

private theorem spinBracket_gram {ι : Type} [Fintype ι] [DecidableEq ι] (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0)
    {r s : ℕ} (M : Spins r → Spins s → ℂ) (u : ι → Spins r → ℂ) (v : ι → Spins s → ℂ) :
    (∑ a, spinBracket M (∑ i, W a i • u i) (∑ i, W a i • v i)) =
      ∑ a, spinBracket M (u a) (v a) := by
  simp only [spinBracket, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset (Spins r)))]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (Spins r)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset (Spins s)))]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (Spins s)))]
  exact Finset.sum_congr rfl fun j _ => column_gram W hW (fun a => u a i) (fun a => v a j) (M i j)

theorem entry_sum (S : RadialMotion) {c : Constants} {x : Realized c} (p : Packets x)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (K : KernelRS r s)
    (href : RadialReflections K) (hrot : RotationLaw K)
    (hoff : ∀ᵐ z ∂p.measure r s, Canonical.ActiveBands.OffPairPoles r s z.1 z.2) :
    S.EntryInvariant p K := by
  intro ι _ _ W hW u u' v v' hu hv hok hok' hU hV
  let e := shellPair S r s
  have hμ := p.coarea r s hr hs
  have he : MeasurePreserving e (p.measure r s) (p.measure r s) := shellPair_preserving S hμ
  obtain ⟨hf, hg⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hei : ∀ᵐ z ∂p.measure r s,
      (∑ i, contraction K (u' i) (v' i) (e z)) = S.scalar (∑ i, contraction K (u i) (v i) z) := by
    filter_upwards [hμ.1, hoff, hf.ae (ae_all_iff.mpr hu), hg.ae (ae_all_iff.mpr hv),
      he.quasiMeasurePreserving.ae (hf.ae (ae_all_iff.mpr hU)),
      he.quasiMeasurePreserving.ae (hg.ae (ae_all_iff.mpr hV))]
      with z hz hreg hsu hsv hU' hV'
    have hu' (a : ι) : u' a (e z).1 = ∑ i, W a i • S.onSector c (u i) (e z).1 := by
      simpa only [Finset.sum_apply, Pi.smul_apply] using hU' a
    have hv' (a : ι) : v' a (e z).2 = ∑ i, W a i • S.onSector c (v i) (e z).2 := by
      simpa only [Finset.sum_apply, Pi.smul_apply] using hV' a
    change (∑ i, spinBracket (K (e z).1 (e z).2) (u' i (e z).1) (v' i (e z).2)) =
      S.scalar (∑ i, spinBracket (K z.1 z.2) (u i z.1) (v i z.2))
    simp only [hu', hv']
    rw [spinBracket_gram W hW, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      bracket_motion S c K href hrot hz.1 hz.2.1 hz.2.2 hreg (hsu i) (hsv i)
  unfold entry
  rw [← integral_finsetSum _ (fun i _ => hok' i),
    ← integral_finsetSum _ (fun i _ => hok i), scalar_integral]
  rw [← he.integral_comp e.measurableEmbedding]
  exact integral_congr_ae hei

end QG.Scalar.Scattering.RadialMotion
