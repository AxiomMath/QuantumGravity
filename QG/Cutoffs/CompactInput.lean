import QG.Cutoffs.Exponential

/-! Norm continuity after the positive right exponential on every
compact parameter set. No spectral truncation of the products. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {H : Hilbert} {f n : ℕ} {hbar β : ℝ}

theorem rootInputCompact (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc f) (hβ : 0 < β) :
    IsCompactOperator (rootInput hh U β) := by
  have he := weight_cofinite (a := powerWeight (n := f) 1) one_pos 0
    (fun m => (one_mul _).le)
  obtain ⟨R,hR,hi,_,_⟩ := compact_resolvent_diagonal_nonneg (occupationBasis hh U)
    (numberOp_graph hh U 1) he (fun m => (powerWeight_pos _ _).le) one_pos
  obtain ⟨_,_,h⟩ := rootInputOrder hh U hβ 1
  choose y hy _ using h
  obtain ⟨B,hB⟩ := boundedOnRange (numberOp_closed hh U 1) hy
  have hid : rootInput hh U β = R * (B - (-(↑(1:ℝ) : ℂ)) • rootInput hh U β) := by
    ext v
    rw [mul_apply_eq_comp,sub_apply,smul_apply,hB]
    exact ((hi _ _).mp (hy v)).symm
  rw [hid]
  exact hR.comp_clm _

theorem compactRight {Z : Type} [TopologicalSpace Z] {A : Z → Op H} {B : Op H} {K : Set Z}
    (hb : IsCompactOperator B) (hK : IsCompact K)
    (ha : ∀ x, ContinuousOn (fun z => A z x) K) :
    ContinuousOn (fun z => A z * B) K := by
  let F (z : K) := A z.val
  have hc (x : H.E) : Continuous fun z : K => F z x :=
    continuousOn_iff_continuous_domRestrict.mp (ha x)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := F) fun x => by
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (ha x)
    exact ⟨M,fun i => hM i.val i.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hu : TendstoUniformlyOn (fun i => ⇑(F i)) (F z) (𝓝 z)
      (closure (B '' Metric.closedBall 0 1)) := by
    apply Recognition.compactUniform (hb.isCompact_closure_image_closedBall 1)
      (F z).continuous.continuousOn
    intro x _
    exact Recognition.movingInput (A := fun i : K × H.E => F i.1)
      (fun i => hC i.1) (fun v => ((hc v).tendsto z).comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)] with i hi
  change dist (F i * B) (F z * B) < ε
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro x hx
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,← dist_eq_norm]
  exact (hi _ (subset_closure (Set.mem_image_of_mem B
    (show x ∈ Metric.closedBall (0 : H.E) 1 by simpa using hx.le)))).le

variable {c : Constants} {p : Plan c} {k : ℕ} {V : Visits p}

theorem Visits.dampedContinuous (V : Visits p) (a : Site) {d : ℕ} (he : Even d)
    (t : Wall) (β : Decay) (k : ℕ) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    ContinuousOn (V.damped a (d,t) β k n w) K := by
  let γ : Decay := ⟨β.val / 2,half_pos β.property⟩
  have hlt : γ.val < β.val := half_lt_self β.property
  have hid : V.damped a (d,t) β k n w = fun z => V.damped a (d,t) γ k n w z *
      rootInput c.quantum (p.coordinates a) (β.val - γ.val) :=
    funext fun z => V.rightFactor a he t k w z γ β hlt.le
  rw [hid]
  refine compactRight (rootInputCompact c.quantum (p.coordinates a) (sub_pos.mpr hlt)) hK ?_
  intro v
  let A := smoothRun (V.model a d he t) (Nat.add_pos_left a.hg _) γ.property w
  obtain ⟨y,hy,hg⟩ := A.property v k
  have hu : (fun z => V.damped a (d,t) γ k n w z v) = y := by
    funext z
    rw [damped,dite_eq_left he]
    exact graphUnique ((postcompose A k).choose_spec z v) (hg z)
  rw [hu]
  exact hy.continuousOn

theorem RootTests.continuous (G : RootTests V k) (β : Decay) (a : Site)
    (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    ContinuousOn (G.limit β a n w) K := by
  let _ := degreeNonempty a p.series
  exact (G.uniform β a w K hK).continuousOn
    (degreeEventually.mpr ⟨0,fun _ _ he _ t => V.dampedContinuous a he t β k w K hK⟩).frequently

end QG.Cutoffs
