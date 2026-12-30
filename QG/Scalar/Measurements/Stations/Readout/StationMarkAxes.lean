import QG.Scalar.Measurements.Stations.Readout.StationMarkMove
import QG.Scalar.Measurements.Stations.Readout.StationSharpOutput
import QG.Scalar.Measurements.Stations.Readout.StationFieldStock
import QG.Scalar.Measurements.Stations.Pulses.StationMomentOrdinary

/-! Marked occupation moves from the pulled-back ordinary field axes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace Matrix
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Canonical.InstalledSupply QG.Scalar.Fields
open private stationFieldStock_axis from QG.Scalar.Measurements.Stations.Readout.StationFieldStock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

/-- One ordinary number frame has both the unscaled field ladders and the
scaled ladders used on the common moment core. -/
theorem stationMarkOrdinary {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (w : Field x)
    (g : AxisIndex ι → Amp) (hg : Shift (fun i => g (i,false)) (fun i => g (i,true))) :
    ∃ Z : Columns x.H (ι → ℕ),
      (∀ i, ladderAt Z (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (g (i,false))) (w.freeΦ (g (i,true))) i) ∧
      (∀ i s n (v : Z.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (Z.V n v)
        (stationMomentStep s (n i) true • Z.V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • Z.V (changeNumber n i (n i-1)) v)) := by
  obtain ⟨Z,hZ⟩ := ordinary_ladders a S b hx w hg
  refine ⟨Z,hZ,fun i s n v => ?_⟩
  let r := Real.sqrt 2
  have hr : r ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have scale {g₀ : Amp} (hg₀ : Amplitude g₀) {y : x.H.E}
      (hy : Graph (w.freeΦ g₀).operator (Z.V n v) y) :
      Graph (w.freeΦ (r • g₀)).operator (Z.V n v) ((r:ℂ) • y) := by
    rw [Complex.coe_smul]
    exact ordinary_graph_real_smul S r (field_ordinary x a S b hx w hg₀)
      (field_ordinary x a S b hx w (amplitude_smul (r:ℂ) hg₀)) hy
  dsimp only [r] at hc
  cases s
  · have h := scale (hg.1 i).1 (hZ i n v).1
    simp only [r,LinearIsometryEquiv.coe_refl,id_eq,← Complex.coe_smul,
      Complex.ofReal_inv,smul_smul,mul_inv_cancel₀ hc,one_smul] at h
    simpa only [stationMomentStep,Bool.false_eq_true,ite_false,ite_true,one_mul,
      Complex.coe_smul] using h
  · have h := scale (hg.1 i).2 (hZ i n v).2
    have he : (r:ℂ) * (Complex.I / r) = Complex.I := by
      rw [mul_comm,div_mul_cancel₀ _ hc]
    dsimp only [r] at he
    simp only [r,LinearIsometryEquiv.coe_refl,id_eq,smul_smul,he,smul_sub] at h
    simpa only [stationMomentStep,Bool.false_eq_true,ite_false,ite_true,smul_smul,
      ← Complex.coe_smul,sub_eq_add_neg,neg_mul,neg_smul] using h

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- Weak marked ladder tests suffice for all bounded number transfers. -/
theorem markAxes_weak (Z : Columns x.H (k.Ports → ℕ)) {κ : Type} (V : Unitary Y Y) :
    let α := k.Ports ⊕ (κ ⊕ A.layout.Ports)
    ∀ (T₀ : (α → ℕ) → Iso B.idle Y) (R : AxisIndex α → Module.End ℂ Y.E),
    (∀ n z, T₀ (Sum.elim n (fun _ => 0)) z = B.number n z) →
    StationMomentLadder (fun n => T₀ n) R →
    (∀ (i : k.Ports) (s : Bool) (u : Y.E), u ∈ stationMomentCore (fun n => T₀ n) →
      ∀ (q : k.Ports → ℕ) (a : Z.rem.E) (z : B.rest.E),
        let f := fun n => B.R.pair (Z.V n a) z
        ⟪stationMomentStep s (q i) true • f (changeNumber q i (q i+1)) +
          stationMomentStep s (q i) false • f (changeNumber q i (q i-1)),V u⟫_ℂ =
          ⟪f q,V (R (.inl i,s) u)⟫_ℂ) →
    ∀ (i : k.Ports) n m p y, B.R.left.pull (stationMarkMove Z i n m) (V (B.number p y)) =
      if p i = n then V (B.number (changeNumber p i m) y) else 0 := by
  intro α T₀ R hStock hR hTest i n m p y
  let b (t : ℕ) : α → ℕ := Sum.elim (changeNumber p i t) (fun _ => 0)
  let f (t : ℕ) := V (T₀ (b t) y)
  have hOther {ι : Type} (v : ι → ℕ) {j l : ι} (h : j ≠ l) (t : ℕ) :
      changeNumber v l t j = v j :=
    @Function.update_of_ne ι (fun _ => ℕ) (Classical.decEq ι) j l h t v
  have hUpdate (t u : ℕ) : changeNumber (b t) (.inl i) u = b u := by
    funext a
    rcases a with j | j
    · by_cases h : j = i
      · subst j
        simp only [b,changeNumber,Function.update_self,Sum.elim_inl]
      · have hn : (Sum.inl j : α) ≠ .inl i := fun e => h (Sum.inl.inj e)
        rw [hOther _ hn]
        exact (hOther p h t).trans (hOther p h u).symm
    · have hn : (Sum.inr j : α) ≠ .inl i := by intro h; cases h
      rw [hOther _ hn]
      rfl
  have hf (t : ℕ) : f t = V (B.number (changeNumber p i t) y) := by
    exact congrArg V (hStock (changeNumber p i t) y)
  have hBase : f (p i) = V (B.number p y) := by
    simpa only [changeNumber, Function.update_eq_self] using hf (p i)
  have hMove := stationMarkMove_weak Z B.R i f (fun t s q a z => by
    have h := hTest i s (T₀ (b t) y) (Submodule.subset_span ⟨(b t,y),rfl⟩) q a z
    have ht : b t (.inl i) = t := by
      simp only [b,Sum.elim_inl,changeNumber,Function.update_self]
    rw [hR (Sum.inl i) s (b t) y, hUpdate, hUpdate, ht, map_add, map_smul, map_smul] at h
    exact h) n m (p i)
  rw [hBase, hf] at hMove
  exact hMove

/-- On the writer number columns, the pulled-back marked field axes give
the exact bounded transfers for every occupation. -/
theorem markAxes (g : AxisIndex k.Ports → Amp) (hg : ∀ i, Amplitude (g i))
    (Z : Columns x.H (k.Ports → ℕ))
    (hZ : ∀ i s n (v : Z.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (Z.V n v)
      (stationMomentStep s (n i) true • Z.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • Z.V (changeNumber n i (n i-1)) v))
    {κ : Type} [Fintype κ] (V : Unitary Y Y) :
    let α := k.Ports ⊕ (κ ⊕ A.layout.Ports)
    let Z₀ := stationStockAxes (fun j : k.Ports => (Sum.inl j : α))
    ∀ (T₀ : (α → ℕ) → Iso B.idle Y) (R : AxisIndex α → Module.End ℂ Y.E),
    (∀ n z, T₀ (Sum.elim n (fun _ => 0)) z = B.number n z) →
    StationMomentLadder (fun n => T₀ n) R →
    StationFieldAxes (x := x) B.R g (stationMomentCore (fun n => T₀ n)) R V Z₀ →
    ∀ (i : k.Ports) n m p y, B.R.left.pull (stationMarkMove Z i n m) (V (B.number p y)) =
      if p i = n then V (B.number (changeNumber p i m) y) else 0 := by
  intro α Z₀ T₀ R hStock hR hAxes
  obtain ⟨G,hLadder,hGraph⟩ :=
    stationMomentCore_actions (fun n => Z.V n) (fun j => w.freeΦ (Real.sqrt 2 • g j)) hZ
  apply B.markAxes_weak Z (κ := κ) V T₀ R hStock hR
  intro i s u hu q a z
  have h := hAxes.weak w hg (stationMomentCore (fun n => Z.V n)) G
    (fun j v hv => (hGraph j v hv).2.1) (i,s) u hu
    (Z.V q a) (Submodule.subset_span ⟨(q,a),rfl⟩) z
  change ⟪B.R.pair (G (i,s) (Z.V q a)) z,V u⟫_ℂ =
    ⟪B.R.pair (Z.V q a) z,V (stationMomentAxis R (Z₀.col (i,s)) u)⟫_ℂ at h
  dsimp only [Z₀] at h
  rw [hLadder i s q a, stationFieldStock_axis] at h
  change ⟪pairWith B.R z (_ + _),_⟫_ℂ = _ at h
  rw [map_add, map_smul, map_smul] at h
  exact h

end StationSharpRows

end QG.Scalar.Measurements.Stations
