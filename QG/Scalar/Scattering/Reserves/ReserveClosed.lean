import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Reserves.CellProfile
import QG.Scalar.Fields.Occupation.FockSector
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Closedness of the exact tensor range via finite-dimensional pointwise
limits on the actual log-mass sections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem reserve_wave_subsequence (x : Realized c) (l : ℕ) {v : ℕ → x.H.E}
    {u : x.H.E} (hv : Tendsto v atTop (𝓝 u)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ᵐ k ∂volume,
      Tendsto (fun m => x.F.wave l (v (a m)) k) atTop (𝓝 (x.F.wave l u k)) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have extract (i : Spins l) {a : ℕ → ℕ} (ha : StrictMono a) :
      ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ k ∂volume,
        Tendsto (fun m => x.F.wave l (v (a (b m))) k i) atTop (𝓝 (x.F.wave l u k i)) := by
    let T := Fields.spinCoord S l i
    have hT : Tendsto (fun m => T (v (a m))) atTop (𝓝 (T u)) :=
      (T.continuous.continuousAt.tendsto.comp hv).comp ha.tendsto_atTop
    obtain ⟨b, hb, hB⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
    refine ⟨b, hb, ?_⟩
    filter_upwards [hB, Fields.spinCoord_ae S u i,
      ae_all_iff.2 (fun m : ℕ => Fields.spinCoord_ae S (v (a (b m))) i)] with k hk hu hm
    change T u k = x.F.wave l u k i at hu
    rw [← hu]
    exact hk.congr (fun m => hm m)
  have finite (I : Finset (Spins l)) :
      ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ᵐ k ∂volume, ∀ i ∈ I,
        Tendsto (fun m => x.F.wave l (v (a m)) k i) atTop (𝓝 (x.F.wave l u k i)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, ae_of_all _ (by simp)⟩
    | @insert i I _ hI =>
      obtain ⟨a, ha, hA⟩ := hI
      obtain ⟨b, hb, hB⟩ := extract i ha
      refine ⟨a ∘ b, ha.comp hb, ?_⟩
      filter_upwards [hA, hB] with k hAk hBk
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hBk
      · exact (hAk s hs).comp hb.tendsto_atTop
  obtain ⟨a, ha, hA⟩ := finite Finset.univ
  exact ⟨a, ha, hA.mono fun k hk => tendsto_pi_nhds.mpr fun i => hk i (Finset.mem_univ i)⟩

private def reserveColumn (p : Profile c M ϑ j) (k : Shell (2+n)) :
    (Spins (2+n) → ℂ) →ₗ[ℂ] (Spins (2+n) → ℂ) where
  toFun b := cartesian c (transportedProfile p (fun _ _ => b)) k
  map_add' b d := by
    funext i
    simp only [cartesian, transportedProfile, Pi.add_apply]
    split_ifs
    · simp only [transport, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
    · simp
  map_smul' a b := by
    funext i
    simp only [cartesian, transportedProfile, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp only [transport, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]
      ring
    · simp

private theorem reserveColumn_profile (p : Profile c M ϑ j) (s : ShapeField (2+n))
    (k : Shell (2+n)) :
    cartesian c (transportedProfile p s) k =
      reserveColumn p k (s (total (c.hbar • k)).2 (restShape (c.hbar • k))) := by
  funext i
  change transportedProfile p s (c.hbar • k) i / (jac c (c.hbar • k) : ℂ) =
    transportedProfile p (fun _ _ => s (total (c.hbar • k)).2 (restShape (c.hbar • k)))
      (c.hbar • k) i / (jac c (c.hbar • k) : ℂ)
  simp only [transportedProfile]

/-- The submodule with exactly the canonical tensor-range membership. -/
def reserveRange (x : Realized c) (p : Profile c M ϑ j)
    (shapes : Space3 → Set (Shell (2+n))) : Submodule ℂ x.H.E where
  carrier := {v | tensorRange x p shapes v}
  zero_mem' := by
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    refine ⟨fun l _ => Fields.wave_zero S l, (fun _ _ => 0), fun _ _ _ => rfl, ?_⟩
    refine (Fields.wave_zero S (2+n)).trans (ae_of_all _ fun k => ?_)
    rw [reserveColumn_profile p (fun _ _ => 0) k]
    exact (map_zero (reserveColumn p k)).symm
  add_mem' := by
    intro u v hu hv
    obtain ⟨hu₀, a, ha, hu⟩ := hu
    obtain ⟨hv₀, b, hb, hv⟩ := hv
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    let d : ShapeField (2+n) := fun P q => a P q + b P q
    refine ⟨fun l hl => (S.wave_add l _ _).trans (((hu₀ l hl).add (hv₀ l hl)).trans (by simp)),
      d, fun P q hq => ?_, ?_⟩
    · change a P q + b P q = 0
      rw [ha P q hq, hb P q hq, add_zero]
    · refine (S.wave_add (2+n) _ _).trans ((hu.add hv).trans (ae_of_all _ fun k => ?_))
      rw [Pi.add_apply, reserveColumn_profile p a k, reserveColumn_profile p b k,
        reserveColumn_profile p d k]
      exact (map_add (reserveColumn p k) _ _).symm
  smul_mem' := by
    intro a v hv
    obtain ⟨hv₀, b, hb, hv⟩ := hv
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    let d : ShapeField (2+n) := fun P q => a • b P q
    refine ⟨fun l hl => (S.wave_smul l _ _).trans (((hv₀ l hl).const_smul a).trans (by simp)),
      d, fun P q hq => ?_, ?_⟩
    · change a • b P q = 0
      rw [hb P q hq, smul_zero]
    · refine (S.wave_smul (2+n) _ _).trans ((hv.const_smul a).trans (ae_of_all _ fun k => ?_))
      rw [Pi.smul_apply, reserveColumn_profile p b k, reserveColumn_profile p d k]
      exact (map_smul (reserveColumn p k) a _).symm

private theorem reserve_ae_chart (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {A : Shell (2+n) → Prop} (hA : ∀ᵐ k ∂volume, A k) :
    ∀ᵐ z ∂occupationLogMassProduct n, A (c.hbar⁻¹ • occupationLogMassShell ϑ z) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae hA
  have hp := hs.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
    (fun p => ENNReal.ofReal (onShell p))).ae_le
  exact (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp

set_option maxHeartbeats 700000 in
/-- No measurability, spin-screening or topology hypothesis is imposed on
the fields witnessing the exact tensor range. -/
theorem reserveRange_closed (x : Realized c) (p : Profile c M ϑ j)
    (shapes : Space3 → Set (Shell (2+n))) : IsClosed ((reserveRange x p shapes : Submodule ℂ x.H.E) : Set x.H.E) := by
  apply isSeqClosed_iff_isClosed.mp
  intro v u hv hu
  have hV (m : ℕ) : tensorRange x p shapes (v m) := hv m
  choose s hs hw using fun m => (hV m).2
  obtain ⟨a, _, hA⟩ := reserve_wave_subsequence x (2+n) hu
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨b, _, hB⟩ := reserve_wave_subsequence x l hu
    filter_upwards [hB, ae_all_iff.2 (fun m : ℕ => (hV (b m)).1 l hl)] with k hk hz
    simp only [hz] at hk
    exact tendsto_nhds_unique hk tendsto_const_nhds
  · let K (z : OccupationLogMassSpace n) := c.hbar⁻¹ • occupationLogMassShell ϑ z
    let good (z : OccupationLogMassSpace n) :=
      (Tendsto (fun m => x.F.wave (2+n) (v (a m)) (K z)) atTop (𝓝 (x.F.wave (2+n) u (K z)))) ∧
      (∀ m, x.F.wave (2+n) (v (a m)) (K z) = reserveColumn p (K z) (s (a m) z.1.1 z.1.2))
    have hgood : ∀ᵐ z ∂occupationLogMassProduct n, good z := by
      filter_upwards [reserve_ae_chart c ϑ n hA,
        reserve_ae_chart c ϑ n (ae_all_iff.2 (fun m : ℕ => hw (a m))),
        ae_occupationLogMassProduct_restTotal n] with z hz he hq
      have hcoord : occupationLogMassCoordinates ϑ (c.hbar • K z) = z := by
        change occupationLogMassCoordinates ϑ (c.hbar • (c.hbar⁻¹ • occupationLogMassShell ϑ z)) = z
        rw [smul_inv_smul₀ c.quantum.ne']
        exact occupationLogMassCoordinates_shell ϑ z hq
      have hp := congrArg (fun w : OccupationLogMassSpace n => w.1.1) hcoord
      have hq' := congrArg (fun w : OccupationLogMassSpace n => w.1.2) hcoord
      refine ⟨hz, fun m => (he m).trans ?_⟩
      change (total (c.hbar • K z)).2 = z.1.1 at hp
      change restShape (c.hbar • K z) = z.1.2 at hq'
      rw [reserveColumn_profile, hp, hq']
    have select (P : Space3) (q : Shell (2+n)) :
        ∃ b : Spins (2+n) → ℂ, (q ∉ shapes P → b = 0) ∧ ∀ y, good ((P,q),y) →
          x.F.wave (2+n) u (K ((P,q),y)) = reserveColumn p (K ((P,q),y)) b := by
      by_cases hq : q ∈ shapes P
      · let Y := {y : ℝ // good ((P,q),y)}
        let T : (Spins (2+n) → ℂ) →ₗ[ℂ] (Y → Spins (2+n) → ℂ) := {
          toFun b y := reserveColumn p (K ((P,q), y.1)) b
          map_add' b d := funext fun y => map_add (reserveColumn p (K ((P,q), y.1))) b d
          map_smul' b d := funext fun y => map_smul (reserveColumn p (K ((P,q), y.1))) b d }
        have hc : IsClosed (LinearMap.range T : Set (Y → Spins (2+n) → ℂ)) :=
          (LinearMap.range T).closed_of_finiteDimensional
        have hlimit : Tendsto (fun m => T (s (a m) P q)) atTop
            (𝓝 (fun y : Y => x.F.wave (2+n) u (K ((P,q),y.1)))) := by
          refine tendsto_pi_nhds.mpr fun y => y.2.1.congr fun m => ?_
          exact y.2.2 m
        obtain ⟨b, hb⟩ := LinearMap.mem_range.mp
          (hc.mem_of_tendsto hlimit (Eventually.of_forall fun m => LinearMap.mem_range_self T _))
        exact ⟨b, fun h => (h hq).elim, fun y hy => (congrFun hb ⟨y,hy⟩).symm⟩
      · refine ⟨0, fun _ => rfl, fun y hy => ?_⟩
        have hz (m : ℕ) : x.F.wave (2+n) (v (a m)) (K ((P,q),y)) = 0 := by
          rw [hy.2 m, hs (a m) P q hq, map_zero]
        rw [map_zero]
        exact tendsto_nhds_unique hy.1 (by simpa only [hz] using tendsto_const_nhds (x := (0 : Spins (2+n) → ℂ)))
    choose b hb hB using select
    refine ⟨b, hb, ?_⟩
    have hms := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
      c.quantum.ne').ae (ae_shell_massShell c (n := 2+n) (by omega))
    filter_upwards [ae_occupationLogMassCoordinates_cartesian c ϑ n hgood, hms] with k hg hk
    let z := occupationLogMassCoordinates ϑ (c.hbar • k)
    have he : K z = k := by
      change c.hbar⁻¹ • occupationLogMassShell ϑ (occupationLogMassCoordinates ϑ (c.hbar • k)) = k
      rw [occupationLogMassShell_coordinates ϑ hk, inv_smul_smul₀ c.quantum.ne']
    have h := hB z.1.1 z.1.2 z.2 (show good (z.1,z.2) from hg)
    rw [show (z.1,z.2) = z from rfl, he] at h
    exact h.trans (reserveColumn_profile p b k).symm

end QG.Scalar.Scattering
