import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureExpOrbitLaw
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularQuarter

/-! Product spectral readback of a positive coherent weight in a fixed occupation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory.Enlargement

open private cut_exponential_graph from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularQuarter
open private enclosureExpSymbol_mul enclosureExpSymbol_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody
open private screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

variable {H : Hilbert} {hbar : ℝ}

/-- The weighted coherent graph determines the product law on an exact
physical occupation whenever the input has bounded log-weight support. -/
private theorem coherentWeight_occupationLaw_of_cut (F : Fock H hbar)
    (K : Spectrum areaEnclosureScreenHilbert) (D : Spectrum H) (hD : D.nonnegative)
    (hGraph : coherentWeightGraph F (K.mult (enclosureExpSymbol 1)) ⊆
      (D.operator.graph : Set (H.E × H.E)))
    (n m : ℕ) (a : dialScreen) (ha : ∀ᵐ k ∂K.law a, k ∈ band freq m) :
    D.law (screenExpOccupation F n a) =
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ •
        Measure.map (fun k : Fin n → ℝ => Real.exp (∑ j, k j))
          (Measure.pi (fun _ : Fin n => K.law a)) := by
  choose g hg using cut_exponential_graph K ha
  let u (t : ℝ) := screenExpOccupation F n (g t)
  have hStep (t : ℝ) : Graph D.operator (u t) (u (t+1)) := by
    apply graphMem.mpr
    apply hGraph
    apply coherentWeightGraph_occupation F _ _ n
    apply (graphProduct (enclosureExpSymbol_measurable t) (enclosureExpSymbol_measurable 1)
      (hg t)).mpr
    rw [enclosureExpSymbol_mul, add_comm 1 t]
    exact hg _
  let := K.finite a
  let μ := Measure.pi (fun _ : Fin n => K.law a)
  let l (k : Fin n → ℝ) := ∑ j, k j
  have hCoord : ∀ᵐ k ∂μ, ∀ j : Fin n, |k j| ≤ (m : ℝ) :=
    eventually_all.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => K.law a) (i := j)).eventually
        (ha.mono fun k hk => by simpa only
          [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs] using hk)
  have hB : ∀ᵐ k ∂μ, |l k| ≤ (n : ℝ) * m := by
    filter_upwards [hCoord] with k hk
    calc
      |l k| ≤ ∑ j, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (m : ℝ) := Finset.sum_le_sum fun j _ => hk j
      _ = _ := by simp
  have hl := expOrbit_spectralLaw (μ := μ) D hD l (by dsimp [l]; fun_prop) hB u
    (d := (n.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos n)
    hStep (by simpa only [u,l,μ,integral_complex_ofReal,Complex.ofReal_natCast] using
      occupationExpOrbit_gram F K n a g hg)
  have hZero : g 0 = a := graphUnique (hg 0)
    (by rw [enclosureExpSymbol_zero]; exact graphOne K a)
  simpa only [u,hZero,l,μ] using hl

/-- The spectral law on a physical coherent occupation is the normalized
pushforward of the full product of its one-particle laws. No bounded spectral
support is required of the label. -/
theorem coherentWeight_occupationLaw (F : Fock H hbar)
    (K : Spectrum areaEnclosureScreenHilbert) (D : Spectrum H) (hD : D.nonnegative)
    (hGraph : coherentWeightGraph F (K.mult (enclosureExpSymbol 1)) ⊆
      (D.operator.graph : Set (H.E × H.E)))
    (n : ℕ) (a : dialScreen) :
    D.law (screenExpOccupation F n a) =
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ •
        Measure.map (fun k : Fin n → ℝ => Real.exp (∑ j, k j))
          (Measure.pi (fun _ : Fin n => K.law a)) := by
  let s (m : ℕ) := band freq m
  have hs (m : ℕ) : MeasurableSet (s m) := bandMeas freqMeas m
  let am (m : ℕ) := K.P (s m) a
  let v := screenExpOccupation F n a
  let vm (m : ℕ) := screenExpOccupation F n (am m)
  have ha : Tendsto am atTop (𝓝 a) := bandLimit K freqMeas a
  have hv : Tendsto vm atTop (𝓝 v) :=
    ((F.number.P ({(n : ℝ)} : Set ℝ)).continuous.tendsto _).comp
      (((screenExp_continuous F).tendsto a).comp ha)
  let kExp (k : Fin n → ℝ) := Real.exp (∑ j, k j)
  have hkExp : Measurable kExp := by dsimp [kExp]; fun_prop
  let := K.finite a
  let μ := Measure.pi (fun _ : Fin n => K.law a)
  let S (m : ℕ) := (univ : Set (Fin n)).pi (fun _ => s m)
  have hmono : Monotone S := by
    intro i j hij k hk
    rw [Set.mem_pi] at hk ⊢
    intro l hl
    change ‖freq (k l)‖ ≤ (j : ℝ)
    exact (show ‖freq (k l)‖ ≤ (i : ℝ) from hk l hl).trans (Nat.cast_le.mpr hij)
  have hcover : ⋃ m, S m = univ := by
    apply eq_univ_of_forall
    intro k
    choose d hd using fun j : Fin n => exists_nat_ge ‖freq (k j)‖
    refine mem_iUnion.mpr ⟨Finset.univ.sup d, Set.mem_pi.mpr fun j _ => ?_⟩
    exact (hd j).trans (Nat.cast_le.mpr (Finset.le_sup (f := d) (Finset.mem_univ j)))
  have he (m : ℕ) : D.law (vm m) =
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ • Measure.map kExp (μ.restrict (S m)) := by
    rw [coherentWeight_occupationLaw_of_cut F K D hD hGraph n m (am m)
      (by rw [show K.law (am m) = (K.law a).restrict (s m) from projLaw K (hs m) a]
          exact ae_restrict_mem (hs m)), Measure.restrict_pi_pi]
    simp only [am,projLaw K (hs m),kExp]
  ext T hT
  have hm (w : H.E) : D.law w T = ENNReal.ofReal (‖D.P T w‖ ^ 2) := by
    let := D.finite w
    rw [← D.mass w T hT, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hL : Tendsto (fun m => D.law (vm m) T) atTop (𝓝 (D.law v T)) := by
    simp only [hm]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((((D.P T).continuous.tendsto _).comp hv).norm.pow 2)
  have hSet : ⋃ m, kExp ⁻¹' T ∩ S m = kExp ⁻¹' T := by
    rw [← inter_iUnion, hcover, inter_univ]
  have hR := tendsto_measure_iUnion_atTop (μ := μ)
    (s := fun m => kExp ⁻¹' T ∩ S m)
    (fun _ _ hij => inter_subset_inter_right _ (hmono hij))
  rw [hSet] at hR
  have hEval (m : ℕ) : D.law (vm m) T =
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ * μ (kExp ⁻¹' T ∩ S m) := by
    rw [he, Measure.smul_apply, Measure.map_apply hkExp hT,
      Measure.restrict_apply (hkExp hT)]
    rfl
  change D.law v T = _
  rw [Measure.smul_apply, Measure.map_apply hkExp hT]
  have hScaled : Tendsto (fun m => ENNReal.ofReal (n.factorial : ℝ)⁻¹ *
      μ (kExp ⁻¹' T ∩ S m)) atTop
      (𝓝 (ENNReal.ofReal (n.factorial : ℝ)⁻¹ * μ (kExp ⁻¹' T))) :=
    ENNReal.Tendsto.const_mul hR (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_nhds_unique hL (hScaled.congr fun m => (hEval m).symm)

/-- For a positive one-particle weight the original occupation law is
the product pushforward on the original spectral variables. -/
theorem coherentPositiveWeight_occupationLaw (F : Fock H hbar)
    (K : Spectrum areaEnclosureScreenHilbert) (D : Spectrum H) (hD : D.nonnegative)
    (f : ℝ → ℝ) (hf : Measurable f) (hfpos : ∀ k, 0 < f k)
    (hGraph : coherentWeightGraph F (K.mult (fun k => (f k : ℂ))) ⊆
      (D.operator.graph : Set (H.E × H.E)))
    (n : ℕ) (a : dialScreen) :
    D.law (screenExpOccupation F n a) =
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ •
        Measure.map (fun k : Fin n → ℝ => ∏ j, f (k j))
          (Measure.pi (fun _ : Fin n => K.law a)) := by
  let l (k : ℝ) := Real.log (f k)
  have hl : Measurable l := Real.measurable_log.comp hf
  let L := (marginal K hl).spectral
  have hEq : L.mult (enclosureExpSymbol 1) = K.mult (fun k => (f k : ℂ)) := by
    apply graphExt
    intro b w
    rw [show L = (marginal K hl).spectral from rfl, marginalGraph K hl (enclosureExpSymbol_measurable 1)]
    have he : enclosureExpSymbol 1 ∘ l = (fun k => (f k : ℂ)) := by
      funext k
      simp only [Function.comp_apply, enclosureExpSymbol, one_mul, l, Real.exp_log (hfpos k)]
    rw [he]
  rw [coherentWeight_occupationLaw F L D hD (by rwa [hEq]) n a]
  have hLaw : L.law a = Measure.map l (K.law a) := rfl
  let := K.finite a
  let : IsFiniteMeasure (Measure.map l (K.law a)) := Measure.isFiniteMeasure_map _ _
  let P (k : Fin n → ℝ) (j : Fin n) := l (k j)
  have hP : Measurable P := Measurable.of_eval fun j => hl.comp (measurable_pi_apply j)
  have hExp : Measurable (fun k : Fin n → ℝ => Real.exp (∑ j, k j)) := by fun_prop
  simp only [hLaw]
  rw [← Measure.pi_map_pi (fun _ : Fin n => hl.aemeasurable), Measure.map_map hExp hP]
  congr 2
  funext k
  simp only [Function.comp_apply, Real.exp_sum, P, l, Real.exp_log (hfpos _)]

end QG.Scalar.Laboratory.Enlargement
