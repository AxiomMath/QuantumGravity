import QG.Scalar.Scattering.Trees.Expansion.FastTreePairing

/-! Iterated laboratory integrals in an injective linear chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open Boson Boson.TensorTests Fields

namespace FastTreeLayout

variable {L : FastTreeLayout} {s : Spins 7}
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (X Y Z : FastTreeArrow)
    (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3))

private theorem iterated_integrable (h : L.Fits s) (C : Finset (Fin 7)) (j : ℕ) (r r' : ℝ)
    {b : ℝ} (hb : 0 < b) (u : Sector 2) (v : Sector 3)
    (hi : Integrable (L.amplitude c cut D s X Y Z σ τ j b u v)) :
    Integrable (fun k => L.phase C r r' k * L.amplitude c cut D s X Y Z σ τ j 1
      (rescalePacket b u) (rescalePacket b v) k) := by
  let g (k : Shell 4) := L.phase C r r' k * L.amplitude c cut D s X Y Z σ τ j 1
    (rescalePacket b u) (rescalePacket b v) k
  let G (k : Shell 4) := L.phase C (b*r) (b*r') k * L.amplitude c cut D s X Y Z σ τ j b u v k
  let d : ℂ := (Real.sqrt b : ℂ)^3
  let w : ℂ := (((b⁻¹ * Real.sqrt b⁻¹)^2 : ℝ) : ℂ) * (((b⁻¹ * Real.sqrt b⁻¹)^3 : ℝ) : ℂ)
  have hEnergy (I : Finset (Fin 7)) : Continuous (fastTreeEnergy I) :=
    continuous_finsetSum _ fun i _ => (fastTreeLeg i).continuous_of_finiteDimensional.norm
  have hPhase : Continuous (L.phase C (b*r) (b*r')) := by
    unfold phase cis
    have hC := hEnergy C
    have hIn := hEnergy L.incoming
    have hOut := hEnergy L.outgoing
    fun_prop
  have hG : Integrable G := by
    apply hi.bdd_mul (c := 1) hPhase.aestronglyMeasurable
    exact .of_forall fun k => le_of_eq (Complex.norm_exp_I_mul_ofReal _)
  have hd : d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne')
  have he : (fun k => d * g (b • k)) =ᵐ[volume] fun k => w * G k := by
    filter_upwards [h.product_scale c cut D X Y Z j hb] with k hk
    simp only [g, G, w, amplitude, L.phase_scale C r r' hb, fastTreeTrial_scale _ _ _ _ _ _ hb,
      map_mul, Complex.conj_ofReal]
    rw [← hk]
    ring
  have hD := (hG.const_mul w).congr he.symm
  have hComp : Integrable (fun k => g (b • k)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hd, one_mul] using hD.const_mul d⁻¹
  exact (integrable_comp_smul_iff volume g hb.ne').mp hComp

variable {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)}
    {G : Set (Sector 3)} {a : ℕ → ℝ} {t : ℕ → Dates}

/-- The same decay holds with one momentum integrated first and the other
three integrated afterwards in any fixed injective linear chart. -/
theorem Fits.iterated (h : L.Fits s) (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    (out : Bool) (C : Finset (Fin 7))
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    {u : ℕ → Sector 2} {v : ℕ → Sector 3} (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G)
    (E : Shell 4 →ₗ[ℝ] Shell 3 × Space3) (hE : Function.Injective E)
    (f : ℕ → Shell 3 → Space3 → ℂ) :
    let r := fun j => if out then (t j).outgoing else (t j).incoming
    let r' := fun j => if out then (t j).incoming else (t j).outgoing
    (∀ j k, f j (E k).1 (E k).2 = L.phase C (r j) (r' j) k *
      L.amplitude c cut D s X Y Z σ τ j 1 (rescalePacket (a j) (u j))
        (rescalePacket (a j) (v j)) k) →
    Tendsto (fun j => (∫ q, ∫ p, f j q p) / (a j : ℂ)^3) atTop (𝓝 0) := by
  intro r r' hf
  have hDim : Module.finrank ℝ (Shell 4) = Module.finrank ℝ (Shell 3 × Space3) := by
    simp [Shell, Module.finrank_pi_fintype, Module.finrank_prod]
  have hSurj : Function.Surjective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hE
  let e := (LinearEquiv.ofBijective E ⟨hE, hSurj⟩).toContinuousLinearEquiv
  let ν : Measure (Shell 3 × Space3) := (volume : Measure (Shell 3)).prod volume
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure
    (volume : Measure (Shell 3)) (volume : Measure Space3)
  let : ((volume : Measure (Shell 4)).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let d := Measure.addHaarScalarFactor ((volume : Measure (Shell 4)).map e) ν
  have hd : 0 < d := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hMap : (volume : Measure (Shell 4)).map e = d • ν :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let z : ℂ := ((d : ℝ) : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hd.ne')
  obtain ⟨hm, M, hM, hbound⟩ := h.amplitude c cut D X Y Z σ τ ht.1 hard hF hG hu hv
  have hPair (j : ℕ) : L.pairing c cut D s X Y Z σ τ C j (r j) (r' j)
      (rescalePacket (a j) (u j)) (rescalePacket (a j) (v j)) =
      z * ∫ q, ∫ p, f j q p := by
    let J (p : Shell 3 × Space3) := f j p.1 p.2
    have hComp : J ∘ e = fun k => L.phase C (r j) (r' j) k *
        L.amplitude c cut D s X Y Z σ τ j 1 (rescalePacket (a j) (u j))
          (rescalePacket (a j) (v j)) k := funext (hf j)
    have hScale : Integrable (L.amplitude c cut D s X Y Z σ τ j (a j) (u j) (v j)) :=
      hM.mono' (hm.measurable j).aestronglyMeasurable (hbound j)
    have hLab : Integrable (J ∘ e) := by
      rw [hComp]
      exact iterated_integrable c cut D X Y Z σ τ h C j (r j) (r' j) (ha j) (u j) (v j) hScale
    have hJ := e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr hLab
    change Integrable J ((volume : Measure (Shell 4)).map e) at hJ
    rw [hMap] at hJ
    have hP : Integrable J ν := (integrable_smul_measure (by exact_mod_cast hd.ne')
      ENNReal.coe_ne_top).mp hJ
    calc
      _ = ∫ k, J (e k) := by
        rw [FastTreeLayout.pairing, ← hComp]
        rfl
      _ = ∫ p, J p ∂(volume : Measure (Shell 4)).map e :=
        (e.toHomeomorph.measurableEmbedding.integral_map J).symm
      _ = _ := by
        rw [hMap, integral_smul_nnreal_measure, integral_prod J hP]
        rfl
  have hlim := (h.pairing c cut D X Y Z σ τ ht ha out C hard hF hG hu hv).const_mul z⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr fun j => ?_
  change z⁻¹ * (L.pairing c cut D s X Y Z σ τ C j (r j) (r' j)
    (rescalePacket (a j) (u j)) (rescalePacket (a j) (v j)) / (a j : ℂ)^3) = _
  rw [hPair, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

end FastTreeLayout

end QG.Scalar.Scattering
