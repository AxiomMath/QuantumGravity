import QG.Scalar.Scattering.Collision.Generators.SingleParticle

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} (p : Packets x)

private theorem single_wave_others {g : Amp} (hg : Amplitude g) (n : ℕ) (hn : n ≠ 1) :
    x.F.wave n (p.single g) =ᵐ[volume] 0 :=
  p.others 1 _ (ordered_oneBody_cartesian c hg) n (Ne.symm hn)

/-- In the one-particle sector the injection reads exactly the original amplitude. -/
theorem single_wave {g : Amp} (hg : Amplitude g) :
    x.F.wave 1 (p.single g) =ᵐ[volume] oneBody g := by
  refine (p.same 1 _ (ordered_oneBody_cartesian c hg)).trans ?_
  filter_upwards [oneBody_cartesian_ae c g] with k hk
  funext i
  simpa only [symmetrize, Equiv.Perm.coe_subsingleton, Function.comp_id, Fintype.sum_unique,
    Nat.factorial_one, Nat.cast_one, div_one] using congrFun hk i

private theorem count_one_iff (v : x.H.E) :
    x.F.number.P {1} v = v ↔ ∀ n : ℕ, n ≠ 1 → x.F.wave n v =ᵐ[volume] 0 := by
  classical
  have hc (n : ℕ) : ∀ᵐ k ∂volume, x.F.wave n (x.F.number.P {1} v) k =
      if n = 1 then x.F.wave n v k else 0 := by
    simpa only [Set.mem_singleton_iff, Nat.cast_eq_one] using
      x.F.count {1} (measurableSet_singleton 1) n v
  constructor
  · intro h n hn
    change ∀ᵐ k ∂volume, x.F.wave n v k = (0 : Spins n → ℂ)
    simpa only [h, ite_eq_right hn] using hc n
  · intro h
    apply wave_extensionality x.F
    intro n
    change ∀ᵐ k ∂volume, x.F.wave n (x.F.number.P {1} v) k = x.F.wave n v k
    by_cases hn : n = 1
    · simpa only [ite_eq_left hn] using hc n
    · filter_upwards [hc n, h n hn] with k hk hk₀
      change x.F.wave n v k = (0 : Spins n → ℂ) at hk₀
      simpa only [ite_eq_right hn, hk₀] using hk

private theorem recover_amplitude (v : x.H.E) :
    ∃ g, Amplitude g ∧ x.F.wave 1 v = oneBody g := by
  let g (k : Space3) (a : Component) := x.F.wave 1 v (fun _ => k) (fun _ => a)
  let e := (MeasurableEquiv.funUnique (Fin 1) Space3).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) Space3).symm _
  have hv := x.F.valid 1 v
  refine ⟨g, ⟨fun a => (hv.1 (fun _ => a)).comp_measurePreserving he, ?_⟩, ?_⟩
  · filter_upwards [he.quasiMeasurePreserving.ae hv.2.2] with k hk
    have h := hk (fun _ => sc) 0
    have hupdate (a : Component) :
        Function.update (fun _ : Fin 1 => sc) 0 a = fun _ => a := by
      funext j
      rw [Subsingleton.elim j 0, Function.update_self]
    have heval : e k = fun _ : Fin 1 => k := rfl
    simpa only [hupdate, heval, g] using h
  · funext k i
    have hk : (fun _ : Fin 1 => k 0) = k := funext fun a => congrArg k (Subsingleton.elim _ _)
    have hi : (fun _ : Fin 1 => i 0) = i := funext fun a => congrArg i (Subsingleton.elim _ _)
    simp only [oneBody, g, hk, hi]

/-- The singleton spectral projection has exactly the injected one-particle range. -/
theorem single_range (v : x.H.E) :
    x.F.number.P {1} v = v ↔ ∃ g, Amplitude g ∧ v = p.single g := by
  rw [count_one_iff]
  constructor
  · intro h
    obtain ⟨g, hg, hv⟩ := recover_amplitude v
    refine ⟨g, hg, wave_extensionality x.F (fun n => ?_)⟩
    by_cases hn : n = 1
    · subst n
      rw [hv]
      exact (single_wave p hg).symm
    · exact (h n hn).trans (single_wave_others p hg n hn).symm
  · rintro ⟨g, hg, rfl⟩
    exact single_wave_others p hg

private theorem sectorInner_oneBody (f g : Amp) :
    sectorInner (oneBody f) (oneBody g) = pairAmp f g := by
  unfold sectorInner pairAmp
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).integral_comp'
    (fun k => ∑ i, conj (f k i) * g k i)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  exact Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Component)) _ _ (fun _ => rfl)

/-- The injected vectors carry the original amplitude inner product. -/
theorem single_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪p.single f, p.single g⟫_ℂ = pairAmp f g := by
  apply (x.F.inner (p.single f) (p.single g)).unique
  refine (hasSum_ite_eq 1 (pairAmp f g)).congr_fun fun n => ?_
  by_cases hn : n = 1
  · subst n
    rw [Boson.sectorInner_congr (single_wave p hf) (single_wave p hg), sectorInner_oneBody]
    simp
  · rw [Boson.sectorInner_congr (single_wave_others p hf n hn) (single_wave_others p hg n hn)]
    simp [hn, sectorInner]

end QG.Scalar.Scattering
