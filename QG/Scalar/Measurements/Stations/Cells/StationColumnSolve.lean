import QG.Scalar.Measurements.Stations.Cells.StationIncomingOperator
import QG.Scalar.Measurements.Stations.Cells.StationColumnFamily
import QG.Scalar.Measurements.Stations.Cells.StationRadialSolve

/-! The two-component effective source and the time jets of its advanced integral. -/

noncomputable section

open Set BoundedContinuousFunction
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationRadial_slices from QG.Scalar.Measurements.Stations.Cells.StationRadialSolve

set_option autoImplicit false

local notation "X" => ((ℝ × ℝ) →ᵇ ℝ)

private theorem columnTranslate {g : ℝ × ℝ → ℝ} (hg : StationRadialData 2 g) :
    ∃ G : ℝ → X, ContDiff ℝ 2 G ∧
      ∀ s : ℝ, ∀ p : ℝ × ℝ, G s p = g (p.1+s,p.2) := by
  obtain ⟨G,hG,hVal⟩ := stationRadialTranslate hg.jets hg.derivative
  exact ⟨G,hG,by simpa only [stationWaveTime,iteratedDeriv_zero] using hVal⟩

private theorem columnTranslate_norm {G : ℝ → X} {g : ℝ × ℝ → ℝ}
    (hG : ∀ s : ℝ, ∀ p : ℝ × ℝ, G s p = g (p.1+s,p.2)) (s : ℝ) :
    ‖G s‖ ≤ ‖G 0‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => ?_
  have he : G s p = G 0 (p.1+s,p.2) := by simp only [hG,add_zero]
  rw [he]
  exact (G 0).norm_coe_le_norm _

theorem stationColumnSolve {P : ℝ → ℝ} (hP : Continuous P) (hP' : Continuous (deriv P))
    {R b : ℝ} (hR : 0 < R)
    {f : Fin 2 → ℝ × ℝ → ℝ} {q r : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    (hf : ∀ i, StationRadialData 2 (f i)) (hq : ∀ i j, StationRadialData 2 (q i j))
    (hr : ∀ i j, StationRadialData 2 (r i j))
    (hs : ∀ i, ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → f i p = 0) :
    ∃ h : Fin 2 → ℝ × ℝ → ℝ, (∀ i, StationRadialData 2 (h i)) ∧
      (∀ i p, h i p = f i p - ∑ j,
        (q i j p * stationRadialIntegral P R R 0 (h j) p +
         r i j p * stationRadialIngoing P R (h j) (p.1,stationRadialRadius R p.2))) ∧
      (∀ i, ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → h i p = 0) ∧
      (∀ i (x : ℝ), ContDiff ℝ 2 (fun s => stationRadialIntegral P R R 0 (h i) (s,x))) ∧
      ∀ i, ∀ j ≤ 2, Continuous (stationWaveTime (stationRadialIntegral P R R 0 (h i)) j) ∧
        stationWaveTime (stationRadialIntegral P R R 0 (h i)) j =
          stationRadialIntegral P R R 0 (stationWaveTime (h i) j) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hP.abs.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hP'.abs.continuousOn
  have hPBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |P s| ≤ C := hC ⟨s,hs,rfl⟩
  have hP'Bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |deriv P s| ≤ D := hD ⟨s,hs,rfl⟩
  have hC₀ := (abs_nonneg _).trans (hPBound 0 ⟨le_rfl,zero_le_one⟩)
  have hD₀ := (abs_nonneg _).trans (hP'Bound 0 ⟨le_rfl,zero_le_one⟩)
  choose Q hQ hQ' using fun i j => columnTranslate (hq i j)
  choose E hE hE' using fun i j => columnTranslate (hr i j)
  let M := ∑ i, ∑ j, (‖Q i j 0‖ + ‖E i j 0‖)
  have hM : 0 ≤ M := by unfold M; positivity
  have hEntry (i j : Fin 2) : ‖Q i j 0‖ + ‖E i j 0‖ ≤ M :=
    (Finset.single_le_sum (f := fun k => ‖Q i k 0‖ + ‖E i k 0‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ m, (‖Q k m 0‖ + ‖E k m 0‖))
        (fun _ _ => by positivity) (Finset.mem_univ i))
  have hCost (i j : Fin 2) (s : ℝ) : ‖Q i j s‖ ≤ M ∧ ‖E i j s‖ ≤ M :=
    ⟨(columnTranslate_norm (hQ' i j) s).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hEntry i j)),
      (columnTranslate_norm (hE' i j) s).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hEntry i j))⟩
  let L := 1+2*M*(R*C+(D+1))
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨A,hA,hA'⟩ := stationRadialOperator hR hR hL hC₀ hP hPBound
  obtain ⟨B,hB,hB',hBShift,hBSupport⟩ := stationIncomingOperator hR hR hL hD₀ hP' hP'Bound
  have hSmall : 2*(M*‖A‖+M*‖B‖) < 1 := by
    calc
      _ ≤ 2*(M*(R*C/L)+M*((D+1)/L)) := by gcongr
      _ = (2*M*(R*C+(D+1)))/L := by ring
      _ < 1 := (div_lt_one hL).mpr (lt_add_of_pos_left _ zero_lt_one)
  choose F hF hF' using fun i => stationRadialExponential (hf i).jets (hf i).derivative L
  simp only [stationWaveTime,iteratedDeriv_zero] at hF'
  let S := {p : ℝ × ℝ | b ≤ p.1 + stationRadialRadius R p.2}
  have hS (i : Fin 2) (p : ℝ × ℝ) (hp : p ∈ S) : F i 0 p = 0 := by
    simp only [hF',add_zero,Prod.eta,hs i p hp,mul_zero]
  have hAS (g : X) (hg : ∀ p ∈ S, g p = 0) (p : ℝ × ℝ) (hp : p ∈ S) : A g p = 0 := by
    rw [hA']
    exact stationRadialIntegral_support hR hR g hg p hp
  obtain ⟨z,hz,hEq,hShift,hzS⟩ := stationColumnFamily A B F Q E hF hQ hE hM hCost hSmall
    (fun _ _ _ => by simp only [hF',add_zero])
    (fun _ _ _ _ => by simp only [hQ',add_zero])
    (fun _ _ _ _ => by simp only [hE',add_zero])
    (fun s g k h p => by rw [hA',hA']; exact stationRadialIntegral_shift P R R L s g k h p)
    hBShift S hS hAS (hBSupport b)
  let h (i : Fin 2) (p : ℝ × ℝ) := Real.exp (-L*p.1) * z i 0 p
  let g (i : Fin 2) (s : ℝ) := Real.exp (-L*s) • z i s
  have hg (i : Fin 2) : ContDiff ℝ 2 (g i) :=
    (contDiff_const.mul contDiff_id).exp.smul (hz i)
  have ht (i : Fin 2) (s : ℝ) (p : ℝ × ℝ) : h i (p.1+s,p.2) = Real.exp (-L*p.1) * g i s p := by
    change Real.exp (-L*(p.1+s)) * z i 0 (p.1+s,p.2) =
      Real.exp (-L*p.1) * (Real.exp (-L*s) * z i s p)
    rw [hShift i s p,mul_add,Real.exp_add,mul_assoc]
  have hEquation (i : Fin 2) (p : ℝ × ℝ) :
      h i p = f i p - ∑ j, (q i j p * stationRadialIntegral P R R 0 (h j) p +
        r i j p * stationRadialIngoing P R (h j) (p.1,stationRadialRadius R p.2)) := by
    have heq := congrArg (fun k : X => k p) (hEq i)
    simp only [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      hF',hQ',hE',add_zero,Prod.eta] at heq
    change Real.exp (-L*p.1) * z i 0 p = _
    rw [heq,mul_sub,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [stationRadialIntegral_unweight P R R L (z j 0) (h j) (fun _ => rfl),← hA',
      show stationRadialIngoing P R (h j) (p.1,stationRadialRadius R p.2) =
        Real.exp (-L*p.1) * B (z j 0) p from hB' (z j 0) p]
    ring
  have hCompact (i : Fin 2) : HasCompactSupport (h i) := by
    let K := tsupport (f i) ∪ ⋃ j, (tsupport (q i j) ∪ tsupport (r i j))
    have hK : IsCompact K := (hf i).compact.union
      (isCompact_iUnion fun j => (hq i j).compact.union (hr i j).compact)
    refine HasCompactSupport.intro hK fun p hp => ?_
    have hpf : p ∉ tsupport (f i) := fun h => hp (Or.inl h)
    have hpc (j : Fin 2) : p ∉ tsupport (q i j) ∪ tsupport (r i j) :=
      fun h => hp (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
    have hTerm (j : Fin 2) :
        q i j p * stationRadialIntegral P R R 0 (h j) p +
          r i j p * stationRadialIngoing P R (h j) (p.1,stationRadialRadius R p.2) = 0 := by
      obtain ⟨hpq,hpr⟩ := not_or.mp (hpc j)
      simp only [image_eq_zero_of_notMem_tsupport hpq,image_eq_zero_of_notMem_tsupport hpr,
        zero_mul,add_zero]
    simp only [hEquation,image_eq_zero_of_notMem_tsupport hpf,hTerm,Finset.sum_const_zero,sub_zero]
  have hTime (i : Fin 2) := stationRadialIntegral_time A hA' (g i) (hg i) (ht i)
  have hBase (i : Fin 2) (s x : ℝ) : h i (s,x) = g i s (0,x) := by
    simpa only [zero_add,mul_zero,Real.exp_zero,one_mul] using ht i s (0,x)
  refine ⟨h,fun i => ⟨hCompact i,fun j hj => (hTime i j hj).1,
    stationRadial_slices (hg i) (hBase i)⟩,hEquation,?_,?_,fun i j hj => (hTime i j hj).2⟩
  · intro i p hp
    exact mul_eq_zero_of_right _ (hzS i p hp)
  · intro i x
    refine stationRadial_slices (g := fun s => A (g i s)) (A.contDiff.comp (hg i)) ?_ x
    intro s y
    have hShift' := stationRadialIntegral_shift P R R 0 s (fun p => h i (p.1+s,p.2)) (h i)
      (fun _ => rfl) (0,y)
    rw [stationRadialIntegral_unweight P R R L (g i s) _ (ht i s)] at hShift'
    simpa only [hA',zero_add,mul_zero,Real.exp_zero,one_mul] using hShift'.symm

end QG.Scalar.Measurements.Stations
