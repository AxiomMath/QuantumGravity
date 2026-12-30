import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalFibre
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport

/-! Support of the full physical moving fibre, including the countable internal sum. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.MovingFibreSupport

set_option maxHeartbeats 1000000

open MovingCellCoefficients (Base State)
open MovingCellInternal (Allowed internal)
open QG.Boson (WaveIndex)

private theorem ae_zero_of_hasSum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {f : ι → Lp ℂ 2 μ} {v : Lp ℂ 2 μ} {S : Ω → Prop}
    (hs : HasSum f v) (hf : ∀ i, ∀ᵐ e ∂μ, ¬ S e → f i e = 0) :
    ∀ᵐ e ∂μ, ¬ S e → v e = 0 := by
  obtain ⟨s, _, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae'
  have hsum : ∀ᵐ e ∂μ, ∀ n : ℕ, (∑ i ∈ s n, f i) e = ∑ i ∈ s n, f i e :=
    ae_all_iff.mpr fun n => Lp.coeFn_fun_finsetSum (s n) f
  filter_upwards [ae_all_iff.mpr hf, hsum, hlim] with e he hsum hlim hbad
  have hz (n : ℕ) : (∑ i ∈ s n, f i) e = 0 :=
    (hsum n).trans (Finset.sum_eq_zero fun i _ => he i hbad)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (v e)) := by
    simpa only [hz] using hlim
  exact tendsto_nhds_unique hzero tendsto_const_nhds

variable {c : Constants} (x : Realized c)

private theorem single_eq_pair {a : Cell} {first N : ℕ} (hN : 0 < N)
    (u : (internal x.H N).E) (i : Allowed N) :
    lp.single (E := fun _ : Allowed N => x.H.E) 2 i (u i) =
      (MovingCellSections.product (a := a) (first := first) x hN).split.pair (u i)
        ((MovingCellSections.product (a := a) (first := first) x hN).basis i) := by
  symm
  apply lp.ext
  funext j
  change (MovingCellInternal.split x.H N).pair (u i) (MovingCellInternal.basis N i) j =
    lp.single (E := fun _ : Allowed N => x.H.E) 2 i (u i) j
  rw [MovingCellInternal.split_pair_apply,
    orthonormal_iff_ite.mp (MovingCellInternal.basis N).orthonormal, lp.single_apply]
  by_cases h : j = i <;> simp [h]

/-- The full read is supported on the travelling cut and on the union of
the nonzero complementary basis profiles. -/
theorem read_support_of_basis {a : Cell} {first N : ℕ} (hN : 0 < N)
    {D : HardMeasure c a.hardCount} {d : ℝ} {P : Space3} [SFinite (D.recoiling d P)]
    (K : FibreEmbedding (MovingCellSections.product (a := a) (first := first) x hN) D d P)
    (u : (internal x.H N).E) {travel : Occupation → Prop}
    {profile : Allowed N → Shell a.hardCount × Occupation → ℂ}
    (htravel : ∀ i : Allowed N, ∀ᵐ q ∂occupationMeasure, ¬ travel q →
      x.F.wave q.1 (u i) q.2.1 q.2.2 = 0)
    (hprofile : ∀ i : Allowed N, ∀ᵐ q ∂D.recoiling d P,
      K.remainingRead (K.complement ((MovingCellSections.product (a := a) (first := first) x hN).basis i))
        q = profile i q) :
    ∀ᵐ e ∂occupationMeasure.prod (D.recoiling d P),
      K.read (K.transfer u) e ≠ 0 → travel e.1 ∧ ∃ i : Allowed N, profile i e.2 ≠ 0 := by
  let X := MovingCellSections.product (a := a) (first := first) x hN
  let L : X.internal.E →ₗᵢ[ℂ] Lp ℂ 2 (occupationMeasure.prod (D.recoiling d P)) :=
    K.read.comp K.transfer
  have hsingle (i : Allowed N) : ∀ᵐ e ∂occupationMeasure.prod (D.recoiling d P),
      L (lp.single (E := fun _ : Allowed N => x.H.E) 2 i (u i)) e = x.F.wave e.1.1 (u i) e.1.2.1 e.1.2.2 * profile i e.2 := by
    rw [single_eq_pair x hN (a := a) (first := first)]
    change ∀ᵐ e ∂occupationMeasure.prod (D.recoiling d P),
      K.read (K.transfer (X.split.pair (u i) (X.basis i))) e = _
    rw [K.onPair]
    filter_upwards [K.readPair (u i) (K.complement (X.basis i)),
      Measure.quasiMeasurePreserving_snd.ae (hprofile i)] with e hp hr
    rw [hp, hr]
  have hs : HasSum (fun i : Allowed N => L (lp.single (E := fun _ : Allowed N => x.H.E) 2 i (u i))) (L u) :=
    (lp.hasSum_single ENNReal.ofNat_ne_top u).mapL L.toContinuousLinearMap
  have he := ae_zero_of_hasSum (S := fun e => travel e.1 ∧ ∃ i : Allowed N, profile i e.2 ≠ 0) hs
    (fun i => by
      filter_upwards [hsingle i, Measure.quasiMeasurePreserving_fst.ae (htravel i)] with e hb ht hn
      rw [hb]
      by_cases he : travel e.1
      · have hz : profile i e.2 = 0 := by
          by_contra hz
          exact hn ⟨he, i, hz⟩
        rw [hz, mul_zero]
      · rw [ht he, zero_mul])
  filter_upwards [he] with e he hn
  by_contra hbad
  exact hn (he hbad)

open MovingFillingFamilies

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ}
  (F : Family p C τ m N) (a : ActiveCell m)

/-- The half-density, normalized marker-weighted filling, and signed hard
coefficient in the physical complementary basis read. -/
def complementProfile (c : Constants) (i : Allowed (N (rowCell a)))
    (q : Shell a.val.hardCount × Occupation) : ℂ :=
  ((MovingHardGeometry.hardMeasure c a.val).halfDensity q.1 : ℂ) *
    MovingMarkerFilling.fill F c a q.2.1 i.1.1 q.2.2.1 q.2.2.2 *
    MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)

/-- At a fixed admitted base point, the canonical physical read has the
support supplied by the travelling vector and its concrete profiles. -/
theorem physical_read_support {first : ℕ} (hN : 0 < N (rowCell a)) {d : ℝ} {P : Space3}
    (hz : a.val.fibreDomain first d P)
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (u : (internal x.H (N (rowCell a))).E)
    (htravel : ∀ i : Allowed (N (rowCell a)), ∀ᵐ q ∂occupationMeasure,
      ¬ a.val.enlarged d P q.1 q.2.1 c → x.F.wave q.1 (u i) q.2.1 q.2.2 = 0) :
    ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling d P),
      let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
      K.read (K.transfer u) e ≠ 0 → a.val.enlarged d P e.1.1 e.1.2.1 c ∧
        ∃ i : Allowed (N (rowCell a)), complementProfile F a c i e.2 ≠ 0 := by
  exact read_support_of_basis x hN (MovingPhysicalFibre.fibre x F a hN hz hmargin) u htravel
    (fun i => MovingComplement.complementRead_raw (MovingCellSections.product x hN) d P
      (MovingPhysicalFibre.filling x F a) (MovingPhysicalFibre.supported F a hz hmargin) i)

open private ae_occupation_iff branch from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

/-- On almost every admitted base point, the curried section has the same
support in the physical fibre measure. -/
theorem curry_read_support {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (v : State a.val c first (N (rowCell a))) :
    ∀ᵐ z ∂(volume : Measure MovingCellCoefficients.Base), ∀ hz : a.val.fibreDomain first z.1 z.2,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
        K.read (K.transfer (MovingCellSections.curry x v z)) e ≠ 0 →
          a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c ∧
            ∃ i : Allowed (N (rowCell a)), complementProfile F a c i e.2 ≠ 0 := by
  filter_upwards [MovingSectionSupport.curry_wave_support x v] with z htravel hz
  refine physical_read_support x F a hN hz hmargin (MovingCellSections.curry x v z) (fun i => ?_)
  apply ae_occupation_iff.mpr
  intro q
  filter_upwards [htravel i q.1] with k hk hcut
  exact congrFun (hk fun h => hcut h.2.2) q.2

end QG.Scalar.Binding.MovingFibreSupport
