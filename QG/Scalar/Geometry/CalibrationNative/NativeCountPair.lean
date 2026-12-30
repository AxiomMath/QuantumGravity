import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairPositionCarrier

/-! Pair removal on the full Fock carrier after the total occupation cap. -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.NativeCountPair

open ScalarModel BH Boson Removal Recognition QG.Scalar.Fields
open private regularSector_tail regularSector_mass_sum regularSector_mass_nonneg
  from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private regularPairContract_rows from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract

variable {H : Hilbert} (S : Sectors H) (T : Op H) (cap : ℝ)
    (hCap : ∀ v (m : ℕ), cap < (m : ℝ) → S.wave m (T v) =ᵐ[volume] 0)

include hCap in
private theorem countRaw_sq (v : H.E) (n : ℕ) :
    let u := S.wave (2 + n) (T v)
    (∫ p : Modes 2 × Modes n, ‖regularAnnularRaw Set.univ u p.1 p.2‖ ^ 2
      ∂(dm 2).prod (dm n)) ≤ cap ^ 2 * (sectorInner u u).re := by
  dsimp only
  apply regularAnnularRaw_integral_sq MeasurableSet.univ (S.valid _ _)
  by_cases h : cap < (↑(2 + n) : ℝ)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hCap v (2 + n) h)] with z hz
    simp [hz]
  · exact ae_of_all _ fun z _ => by simpa using le_of_not_gt h

private def countPairWave (K : RegularRemovedKernel) (v : H.E) (n : ℕ) : Sector n :=
  regularPairContract K (Set.univ)
    (S.wave (2 + n) (T v))

private theorem countPairWave_valid (K : RegularRemovedKernel) (v : H.E) (n : ℕ) :
    SymmetricSector (countPairWave S T K v n) :=
  regularPairContract_valid (MeasurableSet.univ) (S.valid _ _) (Lp.memLp K)

include hCap in
private theorem countPairWave_sq (K : RegularRemovedKernel) (v : H.E) (n : ℕ) :
    let w := countPairWave S T K v n
    let u := S.wave (2 + n) (T v)
    (sectorInner w w).re ≤ ‖K‖ ^ 2 * cap ^ 2 *
      (sectorInner u u).re := by
  dsimp only
  let u := S.wave (2 + n) (T v)
  have hh := (regularPairContract_sq (MeasurableSet.univ)
    (S.valid (2 + n) (T v)) (Lp.memLp K)).2
  have hcount := countRaw_sq S T cap hCap v n
  have hnorm := sqNorm (Lp.memLp K)
  rw [sqRepEq (Lp.memLp K), Lp.toLp_coeFn] at hnorm
  rw [← sector_integral_sq (countPairWave_valid S T K v n),
    hnorm, mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hcount (integral_nonneg fun _ => sq_nonneg _))

include hCap in
private theorem countPairPoint_exists (K : RegularRemovedKernel) (v : H.E) :
    ∃ w : H.E, ∀ n, S.wave n w =ᵐ[volume] countPairWave S T K v n := by
  let w := countPairWave S T K v
  have hw : ∀ n, SymmetricSector (w n) := countPairWave_valid S T K v
  apply S.full w hw
  have hs := (regularSector_tail S (T v)).1
  refine (hs.mul_left (‖K‖ ^ 2 * cap ^ 2)).of_nonneg_of_le
    (fun n => regularSector_mass_nonneg (hw n)) ?_
  exact countPairWave_sq S T cap hCap K v

/-- The contraction for a fixed removed kernel, reconstructed in the supplied
Fock carrier rather than a second Fock representation. -/
def countPairPoint (K : RegularRemovedKernel) (v : H.E) : H.E :=
  (countPairPoint_exists S T cap hCap K v).choose

theorem countPairPoint_wave (K : RegularRemovedKernel) (v : H.E) (n : ℕ) :
    S.wave n (countPairPoint S T cap hCap K v) =ᵐ[volume]
      countPairWave S T K v n :=
  (countPairPoint_exists S T cap hCap K v).choose_spec n

theorem countPairPoint_norm (hcap : 0 ≤ cap) (K : RegularRemovedKernel) (v : H.E) :
    ‖countPairPoint S T cap hCap K v‖ ≤
      (cap * ‖T v‖) * ‖K‖ := by
  let u := T v
  let w := countPairPoint S T cap hCap K v
  let C := cap
  have hC : 0 ≤ C := hcap
  have hs := regularSector_mass_sum S w
  have htail := regularSector_tail S u
  have hh (n : ℕ) : (sectorInner (S.wave n w) (S.wave n w)).re ≤
      (‖K‖ ^ 2 * C ^ 2) * (sectorInner (S.wave (2 + n) u) (S.wave (2 + n) u)).re := by
    let he := countPairPoint_wave S T cap hCap K v n
    rw [sectorInner_congr he he]
    exact countPairWave_sq S T cap hCap K v n
  have hpos : 0 ≤ C * ‖u‖ * ‖K‖ := mul_nonneg
    (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
  apply le_of_sq_le_sq _ hpos
  change ‖w‖ ^ 2 ≤ (C * ‖u‖ * ‖K‖) ^ 2
  calc
    _ ≤ ∑' n, (‖K‖ ^ 2 * C ^ 2) * (sectorInner (S.wave (2 + n) u) (S.wave (2 + n) u)).re := by
      rw [← hs.tsum_eq]
      exact hs.summable.tsum_le_tsum hh (htail.1.mul_left _)
    _ ≤ (‖K‖ ^ 2 * C ^ 2) * ‖u‖ ^ 2 := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left htail.2 (by positivity)
    _ = _ := by ring

/-- The same pointwise reconstruction is continuous in the removed kernel. -/
def countPairPointKernel (hcap : 0 ≤ cap) (v : H.E) : RegularRemovedKernel →L[ℂ] H.E := by
  let A : RegularRemovedKernel →ₗ[ℂ] H.E :=
    { toFun := fun K => countPairPoint S T cap hCap K v
      map_add' := fun K M => by
        apply S.ext
        intro n
        let u := S.wave (2 + n) (T v)
        let ann : Set Space3 := Set.univ
        filter_upwards [countPairPoint_wave S T cap hCap (K + M) v n,
          S.wave_add n (countPairPoint S T cap hCap K v)
            (countPairPoint S T cap hCap M v),
          countPairPoint_wave S T cap hCap K v n,
          countPairPoint_wave S T cap hCap M v n,
          regularPairContract_rows (MeasurableSet.univ)
            (S.valid (2 + n) (T v))]
          with q h₁ h₂ h₃ h₄ hr
        rw [h₁, h₂, Pi.add_apply, h₃, h₄]
        funext p
        change (∫ a, (K + M) a * regularAnnularRaw ann u a (q, p) ∂dm 2) = _
        have h₀ := Lp.coeFn_add K M
        calc
          _ = ∫ a, K a * regularAnnularRaw ann u a (q, p) +
              M a * regularAnnularRaw ann u a (q, p) ∂dm 2 := by
            apply integral_congr_ae
            filter_upwards [h₀] with a ha
            rw [ha, Pi.add_apply, add_mul]
          _ = _ := integral_add ((Lp.memLp K).integrable_mul (hr p))
            ((Lp.memLp M).integrable_mul (hr p))
      map_smul' := fun q K => by
        apply S.ext
        intro n
        filter_upwards [countPairPoint_wave S T cap hCap (q • K) v n,
          S.wave_smul n q (countPairPoint S T cap hCap K v),
          countPairPoint_wave S T cap hCap K v n] with k h₁ h₂ h₃
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
        funext p
        simp only [countPairWave, regularPairContract, Pi.smul_apply, smul_eq_mul,
          ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul q K] with a ha
        rw [ha, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  exact A.mkContinuous _ (countPairPoint_norm S T cap hCap hcap · v)

end QG.Scalar.Geometry.NativeCountPair
