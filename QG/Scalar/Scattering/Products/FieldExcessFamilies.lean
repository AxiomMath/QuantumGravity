import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Products.FieldGroupLeading
import QG.Scalar.Scattering.Transport.FieldPacketAdjoint

/-! Finite synthesis of field-excess families from oscillating spin coefficients. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

private theorem fieldExcess_families_of_packets {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hS : S.wave = x.F.wave)
    (hpacket : ∀ (k : ℕ) (i : Spins k) (π : SignedPhasePartition k), FieldMany π →
      ∀ a : Fields.SpinWave k, (fun t => (Fields.spinCoord S k i).adjoint
        (fieldPacketPhase volume c measurable_id π t a)) ∈ fieldFamilies x)
    {n : ℕ} {u : ℝ → x.H.E} (h : FieldExcess x n u) (hn : 2 ≤ n) :
    u ∈ fieldFamilies x := by
  classical
  obtain ⟨N, hN, hlo, hhi⟩ := h
  have hphase (k : ℕ) : FieldPhaseOn c FieldMany (fun t => x.F.wave k (u t)) := by
    by_cases hk : n < k
    · obtain ⟨f, hf, hs, hw⟩ := hhi k hk
      exact ⟨f, hf, fun π hp => hs π (fun hb => hp ⟨n, hb, hn, hk⟩), hw⟩
    · exact (FieldPhaseOn.zero c FieldMany).congr fun t => (hlo k (le_of_not_gt hk) t).symm
  choose f hf hs hw using hphase
  let a (k : ℕ) (i : Spins k) (π : SignedPhasePartition k) : Fields.SpinWave k :=
    (hf k π i).toLp (fun q => f k π q i)
  let U (k : ℕ) (i : Spins k) (π : SignedPhasePartition k) (t : ℝ) : Fields.SpinWave k :=
    fieldPacketPhase volume c measurable_id π t (a k i π)
  let F (k : ℕ) (i : Spins k) (π : SignedPhasePartition k) (t : ℝ) : x.H.E :=
    (Fields.spinCoord S k i).adjoint (U k i π t)
  have hcoord (k : ℕ) (i : Spins k) (t : ℝ) :
      Fields.spinCoord S k i (u t) = ∑ π, U k i π t := by
    have hpacketAE (π : SignedPhasePartition k) :
        ⇑(U k i π t) =ᵐ[volume] fun q => signedPhaseFactor c π t q * f k π q i := by
      refine (fieldPacketPhase_ae volume c measurable_id π t (a k i π)).trans ?_
      exact (hf k π i).coeFn_toLp.mono fun q hq =>
        congrArg (signedPhaseFactor c π t q * ·) hq
    apply Lp.ext
    filter_upwards [Fields.spinCoord_ae S (u t) i, hw k t,
      Lp.coeFn_fun_finsetSum Finset.univ (fun π => U k i π t), ae_all_iff.mpr hpacketAE]
      with q hc hq hsum hterms
    rw [hc, hS, congrFun hq i, hsum]
    exact Finset.sum_congr rfl (fun π _ => (hterms π).symm)
  have hfinite (v : x.H.E) (t : ℝ) :
      ⟪v, u t⟫_ℂ =
        ∑ k ∈ Finset.range (N + 1), sectorInner (S.wave k v) (S.wave k (u t)) := by
    rw [← (S.inner v (u t)).tsum_eq, tsum_eq_sum (s := Finset.range (N + 1))]
    intro k hk
    have hNk : N < k := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
    rw [sectorInner_congr EventuallyEq.rfl
      (show S.wave k (u t) =ᵐ[volume] 0 from hS.symm ▸
        (finiteCount_iff N (u t)).mp (hN t) k hNk)]
    simp [sectorInner]
  have heq : u = ∑ k ∈ Finset.range (N + 1), ∑ i, ∑ π, F k i π := by
    funext t
    apply ext_inner_left ℂ
    intro v
    rw [hfinite v t]
    simp only [Finset.sum_apply, inner_sum, F, ContinuousLinearMap.adjoint_inner_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fields.sector_pairing]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord, inner_sum]
  rw [heq]
  apply (fieldFamilies x).sum_mem
  intro k _
  apply (fieldFamilies x).sum_mem
  intro i _
  apply (fieldFamilies x).sum_mem
  intro π _
  by_cases hp : FieldMany π
  · exact hpacket k i π hp (a k i π)
  · have ha : a k i π = 0 := by
      apply Lp.ext
      filter_upwards [(hf k π i).coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (Shell k))]
        with q hq hzero
      exact hq.trans (by rw [hs k π hp]; exact hzero.symm)
    have hzero : F k i π = 0 := by
      funext t
      simp [F, U, ha]
    rw [hzero]
    exact (fieldFamilies x).zero_mem

private theorem fieldSpinCoord_phase {c : Constants} (x : Realized c) (S : Sectors x.H)
    (hS : S.wave = x.F.wave) {k : ℕ} (i : Spins k)
    {E : Shell k → ℝ} (hm : Measurable E)
    (he : ∀ (σ : Equiv.Perm (Fin k)) q, E (q ∘ σ) = E q) (t : ℝ) (v : x.H.E) :
    ⇑(Fields.spinCoord S k i (fieldSectorPhase x hm t v)) =ᵐ[volume]
      fun q => cis (-(t / c.hbar) * E q) * Fields.spinCoord S k i v q := by
  filter_upwards [Fields.spinCoord_ae S (fieldSectorPhase x hm t v) i,
    Fields.spinCoord_ae S v i, (fieldSectorPhase_wave x hm he t v).1]
    with q hout hin hq
  simp only [hout, hin, hS, congrFun hq i, Pi.smul_apply, smul_eq_mul]

theorem FieldExcess.families {c : Constants} {x : Realized c} {n : ℕ}
    {u : ℝ → x.H.E} (h : FieldExcess x n u) (hn : 2 ≤ n) : u ∈ fieldFamilies x := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  refine fieldExcess_families_of_packets S rfl ?_ h hn
  intro k i π hp a
  exact fieldPacketAdjoint x measurable_id (Fields.spinCoord S k i)
    (fieldSpinCoord_phase x S rfl i) hp a

end QG.Scalar.Scattering
