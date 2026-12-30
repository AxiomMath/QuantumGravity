import QG.Scalar.Geometry.Dirichlet.ScalarFourier

/-! Compact smooth observation coefficients vary in the Schwartz topology
and therefore through the ordinary Fourier load and the elliptic test operator. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff SchwartzMap

namespace QG.Scalar.Fields
open ScalarModel

private theorem compact_slice_iterated {f : Four → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (t : ℝ) (r : Space3) :
    iteratedFDeriv ℝ n (fun x => f (t,x)) r =
      (iteratedFDeriv ℝ n f (t,r)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ Space3) := by
  let a : Four := (t,0)
  let R := ContinuousLinearMap.inr ℝ ℝ Space3
  have he : (fun x => f (t,x)) = ((f ∘ (fun x => a + x)) ∘ R) := by
    funext x
    simp [a,R]
  have ht : ContDiff ℝ ∞ (f ∘ (fun x => a + x)) := hf.comp (contDiff_const.add contDiff_id)
  rw [he, R.iteratedFDeriv_comp_right ht r (by simp)]
  change (iteratedFDeriv ℝ n (fun x : Four => f (a + x)) (R r)).compContinuousLinearMap
    (fun _ => R) = _
  rw [iteratedFDeriv_comp_add_left]
  simp [a,R]

/-- Taking a spatial Schwartz section is continuous for smooth jointly
parameterized test functions supported in a common spatial compact set. -/
theorem continuous_compactSliceSchwartz {f : Four → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set Space3} (hK : IsCompact K) (hzero : ∀ t r, r ∉ K → f (t,r) = 0) :
    Continuous (fun t => (HasCompactSupport.intro hK (hzero t)).toSchwartzMap
      (hf.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun r : Space3 => (t,r))))) := by
  let q (t : ℝ) : Test := (HasCompactSupport.intro hK (hzero t)).toSchwartzMap
    (hf.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun r : Space3 => (t,r))))
  change Continuous q
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto q (𝓝 t) (𝓝 (q t))
  rw [(schwartz_withSeminorms ℝ Space3 ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let D (p : Four) := (iteratedFDeriv ℝ n f p).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inr ℝ ℝ Space3)
  have hD : Continuous D :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ ℝ Space3)).continuous.comp
      (hf.continuous_iteratedFDeriv (m := n) (by simp))
  have hq (s : ℝ) (r : Space3) : iteratedFDeriv ℝ n (q s) r = D (s,r) :=
    compact_slice_iterated hf n s r
  have hqz (s : ℝ) (r : Space3) (hr : r ∉ K) : iteratedFDeriv ℝ n (q s) r = 0 := by
    have he : (q s : Space3 → ℝ) =ᶠ[𝓝 r] (fun _ => 0) :=
      Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hr) fun x hx => hzero s x hx
    have he' : (q s : Space3 → ℝ) =ᶠ[𝓝[univ] r] (fun _ => 0) := by
      simpa using he
    rw [← iteratedFDerivWithin_univ, he'.iteratedFDerivWithin_eq (hzero s r hr) n,
      iteratedFDerivWithin_univ]
    simp
  obtain ⟨M,hM⟩ := (hK.image continuous_norm).bddAbove
  let B := max M 1
  have hB : 1 ≤ B := le_max_right ..
  have hBr (r : Space3) (hr : r ∈ K) : ‖r‖ ≤ B :=
    (hM (mem_image_of_mem norm hr)).trans (le_max_left ..)
  let η := ε / (2 * B ^ k)
  have hη : 0 < η := div_pos hε (by positivity)
  let U : Set Four := {p | ‖D p - D (t,p.2)‖ < η}
  have hU : IsOpen U :=
    isOpen_lt (hD.sub (hD.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
  have hbase : ({t} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨s,r⟩ ⟨hs,_⟩
    change s = t at hs
    subst s
    simpa only [U, mem_ofPred_eq, sub_self, norm_zero] using hη
  obtain ⟨V,W,hV,_,htV,hKW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hU hbase
  filter_upwards [hV.mem_nhds (htV (mem_singleton t))] with s hs
  change SchwartzMap.seminorm ℝ k n (q s - q t) < ε
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le fun r => ?_)
    (half_lt_self hε)
  have he : ((q s - q t : Test) : Space3 → ℝ) =
      (q s : Space3 → ℝ) - (q t : Space3 → ℝ) := rfl
  rw [he, iteratedFDeriv_sub ((q s).smooth n) ((q t).smooth n)]
  simp only [Pi.sub_apply]
  by_cases hr : r ∈ K
  · rw [hq, hq]
    have hclose : ‖D (s,r) - D (t,r)‖ ≤ η := (hVW ⟨hs,hKW hr⟩).le
    calc
      _ ≤ B ^ k * η := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBr r hr) k)
        hclose (norm_nonneg _) (by positivity)
      _ = ε / 2 := by
        dsimp only [η]
        field_simp [show B ≠ 0 by positivity]
  · rw [hqz s r hr, hqz t r hr, sub_self, norm_zero, mul_zero]
    exact (half_pos hε).le

end QG.Scalar.Fields
