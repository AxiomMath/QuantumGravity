import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhaseGraph
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure
import QG.Spectral.Weights

/-! Finite tests of the first particle-number moment on the original Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Recognition Spectral
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private cappedJointWeight_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure

set_option autoImplicit false

/-- The finite number cut gives a test in the first capped graph at zero
energy weight. The mixed and diagonal readings give the same number moment. -/
theorem stationCountTest {c : Constants} (x : Realized c) (v : x.H.E)
    (s : Finset ℕ) :
    let z := ∑ n ∈ s, x.F.number.P {(n:ℝ)} v
    let y := ∑ n ∈ s, (1 + (n:ℝ)) • x.F.number.P {(n:ℝ)} v
    Graph ((QG.Scalar.Laboratory.oneDateCappedJointSpectrum (originalSectors x) 0 1).power 1) z y ∧
    (⟪v,y-z⟫_ℂ).re = (∑ n ∈ s, (n:ℝ)*‖x.F.number.P {(n:ℝ)} v‖^2) ∧
    ⟪z,y-z⟫_ℂ = ⟪v,y-z⟫_ℂ := by
  intro z y
  let S := originalSectors x
  let F := QG.Scalar.Laboratory.faceStepEnergyShell _ (cappedJointWeight_measurable 0 1)
  let P (n : ℕ) := x.F.number.P {(n:ℝ)}
  let u (n : ℕ) := P n v
  have hValue (m : ℕ) (k : Shell m) : F.value m k = (m:ℝ) := by
    change (∑ j : Fin m, min (1:ℝ) (1 + 0 * ‖k j‖)) = _
    simp
  have hSingle (n : ℕ) :
      Graph ((F.spectral S).mult (powerSymbol 1)) (u n) ((1 + (n:ℝ)) • u n) := by
    apply (F.spectral_graph S (powerMeas 1) _ _).mpr
    intro m
    have hWave : ∀ᵐ k ∂volume, S.wave m (u n) k = if m = n then S.wave m v k else 0 := by
      simpa only [S, originalSectors, u, P, Set.mem_singleton_iff, Nat.cast_inj] using
        x.F.count {(n:ℝ)} (measurableSet_singleton _) m v
    have hScale : S.wave m ((1 + (n:ℝ)) • u n) =ᵐ[volume]
        (1 + (n:ℝ)) • S.wave m (u n) := by
      simpa only [Complex.coe_smul] using S.wave_smul m (↑(1 + (n:ℝ)) : ℂ) (u n)
    filter_upwards [hWave, hScale] with k hk hs
    rw [hValue, powerSymbol, Real.rpow_one, Complex.coe_smul, hs, Pi.smul_apply]
    by_cases hmn : m = n
    · subst m
      rfl
    · rw [hk, ite_eq_right hmn, smul_zero, smul_zero]
  have hGraph : Graph ((QG.Scalar.Laboratory.oneDateCappedJointSpectrum S 0 1).power 1) z y := by
    change Graph ((F.spectral S).mult (powerSymbol 1)) (∑ n ∈ s, u n)
      (∑ n ∈ s, (1 + (n:ℝ)) • u n)
    simpa only [one_smul] using graphSum s (fun _ => (1:ℂ)) hSingle
  have hDiff : y - z = ∑ n ∈ s, (n:ℝ) • u n := by
    change (∑ n ∈ s, (1 + (n:ℝ)) • u n) - (∑ n ∈ s, u n) = _
    simp only [add_smul, one_smul, Finset.sum_add_distrib, add_sub_cancel_left]
  have hComp (n m : ℕ) : P n (u m) = if n = m then u m else 0 := by
    change x.F.number.P {(n:ℝ)} (x.F.number.P {(m:ℝ)} v) = _
    rw [← mul_apply_eq_comp, ← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
    by_cases h : n = m
    · subst m
      rw [Set.inter_self, ite_eq_left rfl]
    · have hDis : Disjoint ({(n:ℝ)} : Set ℝ) {(m:ℝ)} :=
        Set.disjoint_singleton.mpr fun e => h (Nat.cast_injective e)
      rw [Set.disjoint_iff_inter_eq_empty.mp hDis, ite_eq_right h]
      exact (lawZero x.F.number MeasurableSet.empty v).mp measure_empty
  have hFixed (n : ℕ) (hn : n ∈ s) : P n z = u n := by
    change P n (∑ m ∈ s, u m) = u n
    rw [map_sum, Finset.sum_eq_single_of_mem n hn]
    · rw [hComp, ite_eq_left rfl]
    · intro m _ hmn
      rw [hComp, ite_eq_right hmn.symm]
  let E := fromSpectral x.F.number
  have hDiag (n : ℕ) : ⟪v,u n⟫_ℂ = (‖u n‖^2 : ℝ) :=
    E.expect (measurableSet_singleton (n:ℝ)) v
  have hMixed (n : ℕ) (hn : n ∈ s) : ⟪z,u n⟫_ℂ = ⟪v,u n⟫_ℂ := by
    calc
      _ = ⟪P n z,v⟫_ℂ := (E.flip (measurableSet_singleton (n:ℝ)) z v).symm
      _ = ⟪u n,v⟫_ℂ := by rw [hFixed n hn]
      _ = _ := E.flip (measurableSet_singleton (n:ℝ)) v v
  refine ⟨hGraph, ?_, ?_⟩
  · rw [hDiff, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => by
      rw [← Complex.coe_smul, inner_smul_right, hDiag, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [hDiff, inner_sum, inner_sum]
    exact Finset.sum_congr rfl fun n hn => by
      simp only [← Complex.coe_smul, inner_smul_right, hMixed n hn]

end QG.Scalar.Measurements.Stations
