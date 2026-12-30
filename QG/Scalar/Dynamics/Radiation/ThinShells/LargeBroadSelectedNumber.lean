import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl

/-! Selected occupation bounds from the physical count in a momentum band. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Spectral Fields Oscillator
open QG.Scalar.Laboratory
open private hitColumns hit_cut_idem hit_cut_iterates from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl
open private wickOccupationCut_apply wickOccupationCut_adjoint wickOccupation_total
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (S : Sectors H) {d : ℕ} (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i=j then 1 else 0)

/-- A physical count bound in a band containing all selected modes fixes
the selected occupation cut. -/
theorem broad_selected_of_band {V : Set Space3} (hV : MeasurableSet V)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (n : ℕ) {v : H.E}
    (hv : ((relativeEntry_countBandNumber V hV).spectral S).P (Iic (n:ℝ)) v = v) :
    newton_hit_occupation_cut S e he ho n v = v := by
  let T := hitColumns S e he ho
  let A := (relativeEntry_countBandNumber V hV).spectral S
  let P := A.P (Iic (n:ℝ))
  let R := newton_hit_occupation_cut S e he ho n
  have hPR : P.comp R = P := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change P (R (T.V a w)) = P (T.V a w)
    have hR := wickOccupationCut_apply T n a w
    change R (T.V a w) = _ at hR
    rw [hR]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha]
    rw [ite_eq_right ha, map_zero]
    symm
    have hAbove : A.P (Ici (level a:ℝ)) (T.V a w) = T.V a w :=
      relativeEntry_wickOccupation_band_support S e he ho hV hs a w
    have hOrder : (n:ℝ) < level a := by exact_mod_cast (lt_of_not_ge ha)
    have hEmpty : Iic (n:ℝ) ∩ Ici (level a:ℝ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hOrder.not_ge (hs.2.trans hs.1)
    calc
      _ = P (A.P (Ici (level a:ℝ)) (T.V a w)) := (congrArg P hAbove).symm
      _ = (P * A.P (Ici (level a:ℝ))) (T.V a w) := rfl
      _ = A.P ∅ (T.V a w) := by rw [← A.inter _ _ measurableSet_Iic measurableSet_Ici, hEmpty]
      _ = 0 := (lawZero A MeasurableSet.empty _).mp measure_empty
  have hRP := congrArg ContinuousLinearMap.adjoint hPR
  have hP : P.adjoint = P := (A.symm _ measurableSet_Iic).adjoint_eq
  have hR : R.adjoint = R := wickOccupationCut_adjoint T n
  rw [ContinuousLinearMap.adjoint_comp, hP, hR] at hRP
  have hh := DFunLike.congr_fun hRP v
  change R (P v) = P v at hh
  have hvP : P v = v := hv
  rwa [hvP] at hh

/-- The Weyl estimate charges only the count in a band containing the
selected modes and the selected output cutoff. -/
theorem broad_selected_weyl {V : Set Space3} (hV : MeasurableSet V)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0)
    (j : Fin d) {g : Amp} (hg : Amplitude g) (m n q : ℕ) (v : H.E)
    (hv : ((relativeEntry_countBandNumber V hV).spectral S).P (Iic (n:ℝ)) v = v) :
    |2 * (pairAmp g (e j)).re|^q *
        ‖newton_hit_occupation_cut S e he ho m (S.displacement g v)‖ ≤
      (2 * Real.sqrt ((m:ℝ) + q) + 2 * Real.sqrt ((n:ℝ) + q))^q * ‖v‖ := by
  let R := newton_hit_occupation_cut S e he ho m
  let w := S.displacement g v
  let y := R w
  have hy : R y = y := DFunLike.congr_fun (hit_cut_idem S e he ho m) w
  have hR : R.adjoint = R := wickOccupationCut_adjoint _ m
  have hf : Amplitude (Complex.I • e j) := amplitude_smul Complex.I (he j)
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  obtain ⟨u, hu₀, hu, huN⟩ := hit_cut_iterates S e he ho j Complex.I hX m q hy
  obtain ⟨f, hf₀, hfG, hfN⟩ := hit_cut_iterates S e he ho j Complex.I hX n q
    (broad_selected_of_band S e he ho hV hs n hv)
  have h := newton_hit_weyl_iterates S hf hg hX q u f
    (by positivity) (by positivity) (fun i _ => hu i) (fun i _ => hfG i) huN hfN
  simp only [hu₀, hf₀, Complex.norm_I, mul_one, pair_smul_right, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h
  change |2 * (pairAmp g (e j)).re|^q * ‖⟪y,w⟫_ℂ‖ ≤ _ at h
  have hPair : ⟪y,w⟫_ℂ = ⟪y,y⟫_ℂ := by
    simpa only [hR, hy] using R.adjoint_inner_left w y
  rw [hPair, ← inner_self_re_eq_norm, ← norm_sq_eq_re_inner] at h
  change |2 * (pairAmp g (e j)).re|^q * ‖y‖ ≤ _
  by_cases hZero : ‖y‖ = 0
  · rw [hZero, mul_zero]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hZero))
    convert h using 1 <;> ring

end QG.Scalar.Dynamics.Radiation
