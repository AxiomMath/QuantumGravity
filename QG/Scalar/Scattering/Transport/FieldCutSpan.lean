import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
import QG.Scalar.Scattering.Transport.FieldSectorPhase

/-! Closure on the physical Fock space of sections with a fixed
multiplier and observation. The mask can depend on the full shell. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase

variable {c : Constants} {x : Realized c} {k : ℕ} {S : Set x.H.E}

/-- A section property given by a fixed multiplier on a patch survives
both finite sums and closure, including for raw representatives. -/
theorem fieldCut_span_factor {ι : Type*} (s : Spins k) (D : Set (Shell k))
    (W : Shell k → ℂ) (obs : Shell k → ι)
    (h : ∀ u ∈ S, ∃ F : ι → ℂ,
      (D.indicator fun q => x.F.wave k u q s) =ᵐ[volume] fun q => W q * F (obs q))
    {v : x.H.E} (hv : v ∈ closure (Submodule.span ℂ S : Set x.H.E)) :
    ∃ F : ι → ℂ, (D.indicator fun q => x.F.wave k v q s) =ᵐ[volume]
      fun q => W q * F (obs q) := by
  let T := fieldSectorCoordinates x
  let a (u : x.H.E) := D.indicator fun q => x.F.wave k u q s
  have hspan (u : x.H.E) (hu : u ∈ Submodule.span ℂ S) :
      QG.Scalar.Binding.MovingMarkerClosed.Factors volume W obs (a u) := by
    induction hu using Submodule.span_induction with
    | mem u hu => exact h u hu
    | zero =>
      refine ⟨0, ?_⟩
      filter_upwards [wave_zero T k] with q hq
      change x.F.wave k 0 q = 0 at hq
      simp [a, indicator, hq]
    | add u w _ _ hu hw =>
      obtain ⟨f,hf⟩ := hu
      obtain ⟨g,hg⟩ := hw
      refine ⟨f + g, ?_⟩
      filter_upwards [T.wave_add k u w, hf, hg] with q hq hfu hgw
      change x.F.wave k (u+w) q = x.F.wave k u q + x.F.wave k w q at hq
      change a (u+w) q = W q * (f (obs q) + g (obs q))
      rw [mul_add, ← show a u q = _ from hfu, ← show a w q = _ from hgw]
      by_cases hd : q ∈ D <;> simp [a, hd, hq]
    | smul z u _ hu =>
      obtain ⟨f,hf⟩ := hu
      refine ⟨z • f, ?_⟩
      filter_upwards [T.wave_smul k z u, hf] with q hq hfu
      change x.F.wave k (z • u) q = z • x.F.wave k u q at hq
      change a (z • u) q = W q * (z * f (obs q))
      rw [mul_left_comm, ← show a u q = _ from hfu]
      by_cases hd : q ∈ D <;> simp [a, hd, hq]
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hv
  have ht := ((spinCoord T k s).continuous.tendsto v).comp hlim
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  apply QG.Scalar.Binding.MovingMarkerClosed.factors_of_ae_tendsto volume W obs (g := fun j => a (u (φ j)))
    (fun j => hspan _ (hu _))
  filter_upwards [hφ, spinCoord_ae T v s, ae_all_iff.mpr fun j => spinCoord_ae T (u (φ j)) s]
    with q hq hw hU
  by_cases hd : q ∈ D
  · simp only [a, indicator_of_mem hd]
    change Tendsto (fun j => spinCoord T k s (u (φ j)) q) atTop
      (𝓝 (spinCoord T k s v q)) at hq
    rw [hw] at hq
    exact hq.congr hU
  · simp [a, hd]

/-- Use the zero multiplier to exclude the complement of a support
on the full closed span. -/
theorem fieldCut_span_support (s : Spins k) (P : Shell k → Prop)
    (h : ∀ u ∈ S, ∀ᵐ q ∂volume, x.F.wave k u q s ≠ 0 → P q)
    {v : x.H.E} (hv : v ∈ closure (Submodule.span ℂ S : Set x.H.E)) :
    ∀ᵐ q ∂volume, x.F.wave k v q s ≠ 0 → P q := by
  have h0 (u : x.H.E) (hu : u ∈ S) :
      ∃ F : Unit → ℂ, ({q | ¬ P q}.indicator fun q => x.F.wave k u q s) =ᵐ[volume]
        fun q => (0 : ℂ) * F () := by
    refine ⟨0, ?_⟩
    filter_upwards [h u hu] with q hq
    by_cases hp : P q
    · simp [hp]
    · simp [hp, not_ne_iff.mp (mt hq hp)]
  obtain ⟨_,hz⟩ := fieldCut_span_factor (x := x) s {q | ¬ P q} 0 (fun _ => ()) h0 hv
  filter_upwards [hz] with q hq hn
  by_contra hp
  exact hn (by simpa [hp] using hq)

end QG.Scalar.Scattering
