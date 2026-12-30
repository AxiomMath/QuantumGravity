import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredPolarFaces

/-! Keep the full date interval of the registered incoming graph. The shorter
cap of the Bondi faces used in the chronology need not reach the data layer. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingAmbient
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {χ : Test} {hχ : Completion χ} {b τ a : ℝ} {θ : Param}

/-- The signed date graph before restricting the initial radius or strength. -/
structure IncomingTube where
  ε : ℝ
  R : (Param × ℝ) × ℝ → ℝ
  σ : (Param × ℝ) × ℝ → ℝ

namespace IncomingTube

/-- Both radius readings are on the original raw solution, including on the
signed extension through the vertex. -/
def Follows (T : IncomingTube) (θ : Param) (E : SeedDiamondRawInputs e z τ b) : Prop :=
  ∀ t ∈ Ioo (-T.ε) T.ε, T.σ ((θ,b),t) ∈ E.S ∧
    E.q (0,T.σ ((θ,b),t)) = (t,T.R ((θ,b),t)) ∧
    HasDerivAt (fun u => T.R ((θ,b),u))
      (-(seedUpper_speed (singletonPsi e z) (singletonLapse e z)
        (singletonShift e z) (t,T.R ((θ,b),t)))) t

structure Tracks (T : IncomingTube) (hχ : Completion χ) (τ : ℝ) (θ : Param)
    (D : Canonical.Null.Diamond e b z) : Prop where
  initial : T.R ((θ,b),0) = b
  rim : T.σ ((θ,b),0) = D.rim
  continuous : ∀ t ∈ Ioo (-T.ε) T.ε, ContinuousAt T.σ ((θ,b),t)
  smooth : 0 < θ.1 → ∀ t ∈ Ioo (-T.ε) T.ε,
    ContDiffAt ℝ ∞ T.R ((θ,b),t) ∧ ContDiffAt ℝ ∞ T.σ ((θ,b),t)
  chart : ∃ (E : SeedDiamondRawInputs e z τ b) (hs : Seed c χ θ z),
    E.realize hχ hs = D ∧ T.Follows θ E

/-- Retain both original functions and the same raw chart inside the
arbitrary face certificate accepted by the compact-family theorem. -/
theorem retain {P : ∀ (_θ : Param) {b : ℝ} {z : Label}, Canonical.Null.Diamond e b z → Prop}
    (h : SeedRegisteredRawFamily e hχ a τ P) :
    ∃ T : IncomingTube, 0 < T.ε ∧
      SeedRegisteredRawFamily e hχ a τ (fun θ {_} {_} D => P θ D ∧ T.Tracks hχ τ θ D) := by
  obtain ⟨k,hk,ε,hε,W,hW,hW₀,R,σ,hRC,hσC,hR,hσ,hRaw⟩ := h
  refine ⟨⟨ε,R,σ⟩,hε,k,hk,ε,hε,W,hW,hW₀,R,σ,hRC,hσC,hR,hσ,?_⟩
  intro w hw hb
  obtain ⟨E,hkE,hP,hR₀,hσ₀,hgraph⟩ := hRaw w hw hb
  refine ⟨E,hkE,⟨hP,hR₀,hσ₀,?_,?_,E,seedLabel_spec c χ w.1,rfl,hgraph⟩,hR₀,hσ₀,hgraph⟩
  · intro t ht
    exact hσC.continuousAt ((hW.prod isOpen_Ioo).mem_nhds ⟨hw,ht⟩)
  · intro hθ t ht
    have hopen : IsOpen (W ∩ {p : Param × ℝ | 0 < p.1.1}) :=
      hW.inter (isOpen_lt continuous_const continuous_fst.fst)
    have hu := (hopen.prod isOpen_Ioo).mem_nhds (show (w,t) ∈ _ from ⟨⟨hw,hθ⟩,ht⟩)
    exact ⟨hR.contDiffAt hu,hσ.contDiffAt hu⟩

variable {T : IncomingTube} {E : SeedDiamondRawInputs e z τ b}

theorem date_strictAnti (E : SeedDiamondRawInputs e z τ b) :
    StrictAntiOn (fun r => (E.q (0,r)).1) E.S := by
  apply strictAntiOn_of_deriv_neg E.convex_s
  · exact E.smooth.fst.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨E.zero_u,hr⟩)
  intro r hr
  obtain ⟨d,hd,hray⟩ := (E.ray (0,r) ⟨E.zero_u,interior_subset hr⟩).2
  have ht : HasDerivAt (fun s => (E.q (0,s)).1) (-d) r := by
    simpa using hray.hasFDerivAt.fst.hasDerivAt
  rw [ht.deriv]
  exact neg_lt_zero.mpr hd

theorem Follows.strictAnti (h : T.Follows θ E) :
    StrictAntiOn (fun t => T.σ ((θ,b),t)) (Ioo (-T.ε) T.ε) := by
  intro t ht u hu htu
  obtain ⟨hst,hqt,_⟩ := h t ht
  obtain ⟨hsu,hqu,_⟩ := h u hu
  apply lt_of_not_ge
  intro hn
  have hall := (date_strictAnti E).antitoneOn hst hsu hn
  simp only [hqt,hqu] at hall
  exact htu.not_ge hall

/-- No loss of rank at either endpoint of the areal arc. -/
theorem Follows.slope (h : T.Follows θ E) {t : ℝ} (ht : t ∈ Ioo (-T.ε) T.ε)
    (hs : DifferentiableAt ℝ (fun u => T.σ ((θ,b),u)) t) :
    0 < deriv (fun u => -T.σ ((θ,b),u)) t := by
  obtain ⟨d,hd,hD⟩ := (E.ray (0,T.σ ((θ,b),t)) ⟨E.zero_u,(h t ht).1⟩).2
  have hq : HasDerivAt (fun s => (E.q (0,s)).1) (-d) (T.σ ((θ,b),t)) := by
    simpa using hD.hasFDerivAt.fst.hasDerivAt
  have hId : (fun u => (E.q (0,T.σ ((θ,b),u))).1) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [(h u hu).2.1]
    rfl
  have hComp : HasDerivAt (fun u => (E.q (0,T.σ ((θ,b),u))).1)
      (-d * deriv (fun u => T.σ ((θ,b),u)) t) t :=
    hq.comp_of_eq t hs.hasDerivAt rfl
  have he := hComp.unique ((hasDerivAt_id t).congr_of_eventuallyEq hId)
  change 0 < deriv (-(fun u => T.σ ((θ,b),u))) t
  rw [hs.hasDerivAt.neg.deriv]
  by_contra! hneg
  have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (neg_nonpos.mp hneg)
  linarith only [he,this]

end IncomingTube
end QG.Scalar.Measurements.Stations
