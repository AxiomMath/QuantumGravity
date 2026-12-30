import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract
import QG.Boson.Coordinates
import QG.Recognition.Square

/-! Reconstruction of the pair contraction on the original completed carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal Recognition

open private regularPairContract_rows from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract

abbrev RegularRemovedKernel := Lp ℂ 2 (dm 2)

private theorem regularSector_mass_sum {H : Hilbert} (S : Sectors H) (v : H.E) :
    HasSum (fun n => (sectorInner (S.wave n v) (S.wave n v)).re) (‖v‖ ^ 2) := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using Complex.hasSum_re (S.inner v v)

private theorem regularSector_mass_nonneg {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    0 ≤ (sectorInner u u).re := by
  rw [← sector_integral_sq hu]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem regularSector_tail {H : Hilbert} (S : Sectors H) (v : H.E) :
    let a n := (sectorInner (S.wave (2 + n) v) (S.wave (2 + n) v)).re
    Summable a ∧ (∑' n, a n) ≤ ‖v‖ ^ 2 := by
  have hs := regularSector_mass_sum S v
  dsimp only
  have he : (fun n : ℕ => (sectorInner (S.wave (2 + n) v) (S.wave (2 + n) v)).re) =
      (fun n : ℕ => (sectorInner (S.wave (n + 2) v) (S.wave (n + 2) v)).re) := by
    funext n
    rw [Nat.add_comm 2 n]
  rw [he]
  refine ⟨(summable_nat_add_iff 2).mpr hs.summable, ?_⟩
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 2]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg (fun n _ => regularSector_mass_nonneg (S.valid n v)))

variable {H : Hilbert} (S : Sectors H) (c : Constants) (s : Schedule)
  (j : ℕ) (wide : Plateau) {L : ℝ} (hL : 0 < L)

private def regularPairWide : Op H :=
  wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1

private def regularPairCap : ℝ := (2 * wide.edge j / L) * (r j) ^ 2

private def regularPairCutWave (K : RegularRemovedKernel) (v : H.E) (n : ℕ) : Sector n :=
  regularPairContract K (regularRemovalAnnulus c s j L)
    (S.wave (2 + n) (regularPairWide S c s j wide v))

private theorem regularPairCutWave_valid (K : RegularRemovedKernel) (v : H.E) (n : ℕ) :
    SymmetricSector (regularPairCutWave S c s j wide (L := L) K v n) :=
  regularPairContract_valid (regularRemovalAnnulus_measurable c s j L) (S.valid _ _) (Lp.memLp K)

private theorem regularPairCutWave_sq (hL : 0 < L) (K : RegularRemovedKernel) (v : H.E) (n : ℕ) :
    let w := regularPairCutWave S c s j wide (L := L) K v n
    let u := S.wave (2 + n) (regularPairWide S c s j wide v)
    (sectorInner w w).re ≤ ‖K‖ ^ 2 * (regularPairCap j wide (L := L)) ^ 2 *
      (sectorInner u u).re := by
  dsimp only
  let u := S.wave (2 + n) (regularPairWide S c s j wide v)
  have hh := (regularPairContract_sq (regularRemovalAnnulus_measurable c s j L)
    (S.valid (2 + n) (regularPairWide S c s j wide v)) (Lp.memLp K)).2
  have hcount := regularCutAnnularRaw_integral_sq S c s j n wide v hL
  have hnorm := sqNorm (Lp.memLp K)
  rw [sqRepEq (Lp.memLp K), Lp.toLp_coeFn] at hnorm
  rw [← sector_integral_sq (regularPairCutWave_valid S c s j wide (L := L) K v n),
    hnorm, mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hcount (integral_nonneg fun _ => sq_nonneg _))

private theorem regularPairPoint_exists (hL : 0 < L) (K : RegularRemovedKernel) (v : H.E) :
    ∃ w : H.E, ∀ n, S.wave n w =ᵐ[volume] regularPairCutWave S c s j wide (L := L) K v n := by
  let w := regularPairCutWave S c s j wide (L := L) K v
  have hw : ∀ n, SymmetricSector (w n) := regularPairCutWave_valid S c s j wide K v
  apply S.full w hw
  have hs := (regularSector_tail S (regularPairWide S c s j wide v)).1
  refine (hs.mul_left (‖K‖ ^ 2 * (regularPairCap j wide (L := L)) ^ 2)).of_nonneg_of_le
    (fun n => regularSector_mass_nonneg (hw n)) ?_
  exact regularPairCutWave_sq S c s j wide hL K v

/-- The contraction for a fixed removed kernel, reconstructed in the supplied
Fock carrier rather than a second Fock representation. -/
def regularPairPoint (K : RegularRemovedKernel) (v : H.E) : H.E :=
  (regularPairPoint_exists S c s j wide hL K v).choose

theorem regularPairPoint_wave (K : RegularRemovedKernel) (v : H.E) (n : ℕ) :
    S.wave n (regularPairPoint S c s j wide hL K v) =ᵐ[volume]
      regularPairCutWave S c s j wide (L := L) K v n :=
  (regularPairPoint_exists S c s j wide hL K v).choose_spec n

theorem regularPairPoint_norm (K : RegularRemovedKernel) (v : H.E) :
    ‖regularPairPoint S c s j wide hL K v‖ ≤
      (regularPairCap j wide (L := L) * ‖regularPairWide S c s j wide v‖) * ‖K‖ := by
  let u := regularPairWide S c s j wide v
  let w := regularPairPoint S c s j wide hL K v
  let C := regularPairCap j wide (L := L)
  have hC : 0 ≤ C := by
    have he := (wide.smooth j).1
    unfold C regularPairCap
    positivity
  have hs := regularSector_mass_sum S w
  have htail := regularSector_tail S u
  have hh (n : ℕ) : (sectorInner (S.wave n w) (S.wave n w)).re ≤
      (‖K‖ ^ 2 * C ^ 2) * (sectorInner (S.wave (2 + n) u) (S.wave (2 + n) u)).re := by
    let he := regularPairPoint_wave S c s j wide hL K v n
    rw [sectorInner_congr he he]
    exact regularPairCutWave_sq S c s j wide hL K v n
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
def regularPairPointKernel (v : H.E) : RegularRemovedKernel →L[ℂ] H.E := by
  let A : RegularRemovedKernel →ₗ[ℂ] H.E :=
    { toFun := fun K => regularPairPoint S c s j wide hL K v
      map_add' := fun K M => by
        apply S.ext
        intro n
        let u := S.wave (2 + n) (regularPairWide S c s j wide v)
        let ann := regularRemovalAnnulus c s j L
        filter_upwards [regularPairPoint_wave S c s j wide hL (K + M) v n,
          S.wave_add n (regularPairPoint S c s j wide hL K v)
            (regularPairPoint S c s j wide hL M v),
          regularPairPoint_wave S c s j wide hL K v n,
          regularPairPoint_wave S c s j wide hL M v n,
          regularPairContract_rows (regularRemovalAnnulus_measurable c s j L)
            (S.valid (2 + n) (regularPairWide S c s j wide v))]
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
        filter_upwards [regularPairPoint_wave S c s j wide hL (q • K) v n,
          S.wave_smul n q (regularPairPoint S c s j wide hL K v),
          regularPairPoint_wave S c s j wide hL K v n] with k h₁ h₂ h₃
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
        funext p
        simp only [regularPairCutWave, regularPairContract, Pi.smul_apply, smul_eq_mul,
          ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul q K] with a ha
        rw [ha, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  exact A.mkContinuous _ (regularPairPoint_norm S c s j wide hL · v)

end QG.Scalar.Fields
