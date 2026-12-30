import QG.Scalar.Fields.Peierls.WaitChartGaugeCutoff
import QG.Scalar.Fields.Peierls.WaitMixedBoundaryFourier
import QG.Geometry.Hamiltonian.GaugePairing

/-! The longitudinal correction pairs to zero against the restored
trace-free transverse metric on the Dirichlet completion. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private longitudinal_pair traceFree_zero longitudinal_trace from QG.Geometry.Hamiltonian.GaugePairing
open private integral_partialD_compact from QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy
open private holder_nnreal holder_three_halves_three from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private spatialCutoff_integrable spatialCutoff_integral_tendsto from QG.Scalar.Fields.Peierls.WaitMixedBoundaryFourier

private theorem longitudinal_pair_zero_of_dirichlet {B : Metric3} {Y : Vector3}
    (hB : MatSmooth 1 B) (hS : ∀ x, (B x).IsSymm) (hT : ∀ x, (B x).trace = 0)
    (hD : ∀ i x, ∑ j, entryD B j i j x = 0)
    (hBL : ∀ i j, MemLp (fun x => B x i j) 2 volume)
    (hY : Current Y) (hYL : ∀ i, MemLp (Y i) 6 volume)
    (hYD : ∀ i j, MemLp (partialD (Y i) j) 2 volume) :
    let A (x : Space3) := dot3 (B x) (longitudinalAt Y x)
    Integrable A ∧ (∫ x, A x) = 0 := by
  intro A
  let f (i j : Axis) (x : Space3) := B x i j * partialD (Y i) j x
  have hI (i j : Axis) : Integrable (f i j) := (hBL i j).integrable_mul (hYD i j)
  have h₀ (i : Axis) (n : ℕ) :
      (∫ x, ∑ j : Axis, partialD (fun r => sobolevCutoff n r * (Y i r * B r i j)) j x) = 0 := by
    have hC (j : Axis) : ContDiff ℝ 1 (fun x => sobolevCutoff n x * (Y i x * B x i j)) :=
      (sobolevCutoff n).contDiff.mul ((hY i).mul (hB i j))
    have hK (j : Axis) : HasCompactSupport (fun x => sobolevCutoff n x * (Y i x * B x i j)) :=
      (sobolevCutoff n).hasCompactSupport.mul_right
    have hJ (j : Axis) : Integrable (partialD (fun x => sobolevCutoff n x * (Y i x * B x i j)) j) :=
      ((hC j).fderiv_right (m := 0) (by simp) |>.clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
        ((hK j).fderiv_apply ℝ (axis j))
    rw [integral_finsetSum _ (fun j _ => hJ j)]
    simp only [integral_partialD_compact (hC _) (hK _),Finset.sum_const_zero]
  have hSplit (i : Axis) (n : ℕ) (x : Space3) :
      (∑ j : Axis, partialD (fun r => sobolevCutoff n r * (Y i r * B r i j)) j x) =
        (∑ j : Axis, partialD (sobolevCutoff n) j x * (Y i x * B x i j)) +
        ∑ j : Axis, sobolevCutoff n x * f i j x := by
    have he (j : Axis) :
        partialD (fun r => sobolevCutoff n r * (Y i r * B r i j)) j x =
          partialD (sobolevCutoff n) j x * (Y i x * B x i j) +
            sobolevCutoff n x * f i j x + (sobolevCutoff n x * Y i x) * entryD B j i j x := by
      have hYd := (hY i).differentiable one_ne_zero x
      have hBd := hB.differentiable le_rfl i j x
      have hCd := ((sobolevCutoff n).contDiff (n := 1)).differentiable one_ne_zero x
      rw [partialD_mul (f := sobolevCutoff n) (g := fun r => Y i r * B r i j) hCd
        (hYd.mul hBd), partialD_mul (f := Y i) (g := fun r => B r i j) hYd hBd]
      change _ = _ + _ + (sobolevCutoff n x * Y i x) *
        partialD (fun r => B r i j) j x
      unfold f
      ring
    simp_rw [he, Finset.sum_add_distrib]
    have hz : ∑ j, (sobolevCutoff n x * Y i x) * entryD B j i j x = 0 := by
      rw [← Finset.mul_sum, hD, mul_zero]
    rw [hz,add_zero]
  let _ : ENNReal.HolderTriple (3/2) 3 1 := holder_three_halves_three
  let _ : ENNReal.HolderTriple 3 (3/2) 1 := holder_three_halves_three.symm
  let _ : ENNReal.HolderTriple 6 2 (3/2) := by
    simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
      holder_nnreal 6 2 (3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hTop : (3/2 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hSmall (i j : Axis) := gaugeCutoffJet_mul_tendsto_L1 [j] (by simp) (p := 3)
    (by norm_num) (by norm_num) (by norm_num) hTop (by norm_num) ((hYL i).mul (hBL i j))
  have hCI (i j : Axis) (n : ℕ) :
      Integrable (fun x => partialD (sobolevCutoff n) j x * (Y i x * B x i j)) :=
    (hSmall i j).1 n
  have hErr (i j : Axis) :
      Tendsto (fun n => ∫ x, partialD (sobolevCutoff n) j x * (Y i x * B x i j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (hSmall i j).2
    intro n
    change ‖∫ x, partialD (sobolevCutoff n) j x * (Y i x * B x i j)‖ ≤
      lpNorm (fun x => partialD (sobolevCutoff n) j x * (Y i x * B x i j)) 1 volume
    exact (norm_integral_le_integral_norm _).trans_eq
      (lpNorm_one_eq_integral_norm (hCI i j n).aestronglyMeasurable).symm
  have hRow (i : Axis) : (∑ j, ∫ x, f i j x) = 0 := by
    have hF := tendsto_finsetSum Finset.univ (fun j _ => spatialCutoff_integral_tendsto (hI i j))
    have hE := tendsto_finsetSum Finset.univ (fun j _ => hErr i j)
    have hLim := hE.add hF
    simp only [Finset.sum_const_zero, zero_add] at hLim
    refine tendsto_nhds_unique hLim (tendsto_const_nhds.congr ?_)
    intro n
    rw [← integral_finsetSum _ (fun j _ => hCI i j n),
      ← integral_finsetSum _ (fun j _ => spatialCutoff_integrable (hI i j) n),
      ← integral_add (integrable_finsetSum _ fun j _ => hCI i j n)
        (integrable_finsetSum _ fun j _ => spatialCutoff_integrable (hI i j) n)]
    simpa only [← hSplit i n] using (h₀ i n).symm
  have he : A = fun x => 2 * ∑ i, ∑ j, f i j x :=
    funext fun x => longitudinal_pair (hS x) (hT x) Y x
  rw [he]
  refine ⟨(integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j).const_mul 2, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  simp only [integral_finsetSum _ (fun j _ => hI _ j),hRow,Finset.sum_const_zero,mul_zero]

/-- The real trace and longitudinal corrections of an arbitrary
order-two auxiliary direction vanish in the mixed boundary pairing
against a square-integrable direction in the two flat gauges. -/
theorem longitudinalBoundary_pair_zero {Z : Space3 → Direction}
    (hZ : CanonicalDirectionL2 Z) (hs : ∀ x, (Z x).metric.IsSymm)
    (hM : MatSmooth 1 (fun x => (Z x).metric))
    (hD : ∀ i x, ∑ j, partialD (fun r => traceFree (Z r).metric i j) j x = 0)
    (b : Auxiliary 2) :
    let A (x : Space3) := dot3 (Z x).metric (longitudinalAt (realizeAux b).1.2 x)
    Integrable A ∧ (∫ x, A x) = 0 := by
  intro A
  let B : Metric3 := fun x => traceFree (Z x).metric
  let Y := (realizeAux b).1.2
  have hS (x : Space3) : (B x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [B,traceFree,Matrix.of_apply,(hs x).apply i j,kr,eq_comm (a := j) (b := i)]
  have hB : MatSmooth 1 B := fun i j => (hM i j).sub
    ((contDiff_const.mul (ContDiff.sum fun k _ => hM k k)).div_const _)
  have hBL (i j : Axis) : MemLp (fun x => B x i j) 2 volume := by
    have hTrace := (memLp_finsetSum Finset.univ fun k _ => hZ.metric k k).const_mul (kr i j / 3)
    exact ((hZ.metric i j).sub hTrace).ae_eq (.of_forall fun x => by
      change (Z x).metric i j - (kr i j / 3) * (∑ k, (Z x).metric k k) =
        (Z x).metric i j - kr i j * (∑ k, (Z x).metric k k) / 3
      ring)
  have hY (i : Axis) : Y i = fun x => scalarValue x (slot (false,some i) b) :=
    auxiliarySlot_realizeAux b (false,some i)
  have hy : Current Y := fun i => by
    rw [hY i]
    exact scalarDerivativeBCF_contDiff _
  have hYL (i : Axis) : MemLp (Y i) 6 volume := by
    rw [hY i]
    exact (Lp.memLp _).ae_eq (scalarDerivativeBCF_ae_L6 [] (by simp) _).symm
  have hYD (i j : Axis) : MemLp (partialD (Y i) j) 2 volume := by
    rw [hY i]
    exact (Lp.memLp _).ae_eq (gradientRate_ae j _)
  change Integrable A ∧ (∫ x, A x) = 0
  have he : A = fun x => dot3 (B x) (longitudinalAt Y x) :=
    funext fun x => (traceFree_pair (Z x).metric _ (longitudinal_trace Y x)).symm
  rw [he]
  exact longitudinal_pair_zero_of_dirichlet hB hS (fun _ => traceFree_zero _) hD hBL hy hYL hYD

end QG.Scalar.Fields
