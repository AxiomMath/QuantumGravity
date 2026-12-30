import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The exact rounded output atom controls the true generator on every
shell with a common positive lower bound on the occupied rounded bands. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private gridSumObservable from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy

variable {c : Constants} {s : IdleLaw.Setting}

/-- The literal stationary rounding changes one nonnegative frequency by
at most half the mesh spacing, including at the ties. -/
theorem center_sub_abs_le_half (hs : 0 < spacing s) {h : ℝ} (hh : 0 ≤ h) :
    |h - IdleLaw.center s h| ≤ spacing s / 2 := by
  let a := h / spacing s + (1 / 2 : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hlo := Nat.floor_le ha
  have hhi := Nat.lt_floor_add_one a
  have hmul : a * spacing s = h + spacing s / 2 := by
    dsimp [a]
    field_simp
  have hu := mul_le_mul_of_nonneg_right hlo hs.le
  have hl := mul_lt_mul_of_pos_right hhi hs
  rw [hmul] at hu hl
  change |h - (⌊a⌋₊ : ℝ) * spacing s| ≤ spacing s / 2
  rw [abs_le]
  constructor <;> linarith [add_mul (⌊a⌋₊ : ℝ) 1 (spacing s)]

private theorem frequency_nonneg (c : Constants) (p : Space3) : 0 ≤ frequency c p :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- On the original symmetric shell the frequency mismatch is bounded by
half the spacing times its occupation count. -/
theorem shell_grid_error (hs : 0 < spacing s) {n : ℕ} (k : Shell n) :
    |(freeTotal c.hbar k).1 / c.mass - ∑ j, IdleLaw.center s (frequency c (k j))| ≤
      n * (spacing s / 2) := by
  rw [QG.Scalar.Fields.freeTotal_div_mass]
  change |(∑ j, frequency c (k j)) - ∑ j, IdleLaw.center s (frequency c (k j))| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ =>
    center_sub_abs_le_half hs (frequency_nonneg c (k j))
  simpa using h

/-- A positive occupied rounded-band edge bounds the count directly from
the price atom, so the true energy error is proportional to that price. -/
theorem shell_grid_atom_error (hs : 0 < spacing s) {β p : ℝ} (hβ : 0 < β)
    {n : ℕ} (k : Shell n) (hatom : ∑ j, IdleLaw.center s (frequency c (k j)) = p)
    (hband : ∀ j, β ≤ IdleLaw.center s (frequency c (k j))) :
    |(freeTotal c.hbar k).1 / c.mass - p| ≤ (p / β) * (spacing s / 2) := by
  have hcount : (n : ℝ) * β ≤ p := by
    rw [← hatom]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hband j)
  have h := shell_grid_error (c := c) hs k
  rw [hatom] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hβ).mpr hcount) (by positivity))

/-- An exact rounded-energy atom gives the same sharp support on each
wave coefficient of the original realized Fock representation. -/
theorem gridFieldAtom_wave (x : Realized c) {p : ℝ} {v : x.H.E}
    (hv : (gridFieldEnergy x s).P {p} v = v) (n : ℕ) :
    ∀ᵐ k ∂volume, (∑ j, IdleLaw.center s (frequency c (k j))) ≠ p → x.F.wave n v k = 0 := by
  have h := (gridSumObservable c s 0).spectral_event (visitSectors x) {p}
    (measurableSet_singleton _) n v
  change ∀ᵐ k ∂volume, x.F.wave n ((gridFieldEnergy x s).P {p} v) k =
    (if (gridSumObservable c s 0).value n k ∈ ({p} : Set ℝ) then x.F.wave n v k else 0) at h
  rw [hv] at h
  filter_upwards [h] with k hk hne
  simpa [gridSumObservable, hne] using hk

private theorem energyCut_of_wave (x : Realized c) {S : Set ℝ} (hS : MeasurableSet S)
    {v : x.H.E} (hv : ∀ n, ∀ᵐ k ∂volume,
      (freeTotal c.hbar k).1 ∉ S → x.F.wave n v k = 0) :
    x.F.energy.P S v = v := by
  rw [x.F.totalEnergy S hS]
  apply (visitSectors x).ext
  intro n
  filter_upwards [x.F.particles (Prod.fst ⁻¹' S) (measurable_fst hS) n v, hv n]
    with k hk hvk
  change x.F.wave n (x.F.charge.P (Prod.fst ⁻¹' S) v) k = x.F.wave n v k
  rw [hk]
  by_cases he : (freeTotal c.hbar k).1 ∈ S <;> simp [he, hvk]

/-- The literal spectral cut for the true energy follows from the same
rounded atom and the floor on all occupied rounded legs. -/
theorem gridFieldAtom_trueBand (x : Realized c) (hs : 0 < spacing s) {β p : ℝ}
    (hβ : 0 < β) {v : x.H.E} (hv : (gridFieldEnergy x s).P {p} v = v)
    (hband : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      ∀ j, β ≤ IdleLaw.center s (frequency c (k j))) :
    let a := c.mass * p
    let δ := c.mass * (p / β * (spacing s / 2))
    x.F.energy.P (Icc (a - δ) (a + δ)) v = v := by
  apply energyCut_of_wave x measurableSet_Icc
  intro n
  filter_upwards [gridFieldAtom_wave x hv n, hband n] with k hprice hlegs he
  by_contra hne
  have hatom : ∑ j, IdleLaw.center s (frequency c (k j)) = p :=
    not_not.mp (fun hn => hne (hprice hn))
  have h := shell_grid_atom_error (c := c) hs hβ k hatom (hlegs hne)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hc : |c.mass * ((freeTotal c.hbar k).1 / c.mass - p)| ≤
      c.mass * (p / β * (spacing s / 2)) := by
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left h hm.le
  have hi : c.mass * ((freeTotal c.hbar k).1 / c.mass - p) =
      (freeTotal c.hbar k).1 - c.mass * p := by field_simp
  rw [hi, abs_le] at hc
  exact he ⟨by linarith only [hc.1], by linarith only [hc.2]⟩

/-- A true energy band controls the maximal generator image on the same
vector, with the applied error given by the half-width of the band. -/
theorem energyGraph_near_of_band (x : Realized c) {v : x.H.E} {a δ : ℝ}
    (hδ : 0 ≤ δ) (hv : x.F.energy.P (Icc (a - δ) (a + δ)) v = v) :
    ∃ z, Graph x.F.energy.operator v z ∧ ‖z - (a : ℂ) • v‖ ≤ δ * ‖v‖ := by
  let S := Icc (a - δ) (a + δ)
  let f (e : ℝ) : ℂ := (e - a : ℝ)
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp (measurable_id.sub_const a)
  have hS : MeasurableSet S := measurableSet_Icc
  have hnorm (e : ℝ) : ‖(f * ind S) e‖ ≤ δ := by
    by_cases he : e ∈ S
    · have hleft : a - δ ≤ e := he.1
      have hright : e ≤ a + δ := he.2
      have h : |e - a| ≤ δ := abs_le.mpr ⟨by linarith only [hleft], by linarith only [hright]⟩
      rw [Pi.mul_apply, show ind S e = 1 from by simp [ind, he], mul_one]
      change ‖((e - a : ℝ) : ℂ)‖ ≤ δ
      rwa [Complex.norm_real, Real.norm_eq_abs]
    · simpa [ind, he] using hδ
  have hb : IsBoundedBorel (f * ind S) := ⟨hf.mul (indBB hS).1, δ, hnorm⟩
  let y := x.F.energy.bounded (f * ind S) v
  have hy := multOnBounded x.F.energy hf (indBB hS) hb v
  rw [boundedInd _ hS, hv] at hy
  refine ⟨y + (a : ℂ) • v, ?_, ?_⟩
  · have h := QG.Spectral.graphAdd hf (bbConst (X := ℝ) (a : ℂ)).1 hy
      (QG.Spectral.graphConst x.F.energy v (a : ℂ))
    have he : f + (fun _ => (a : ℂ)) = freq := by
      funext e
      simp [f, freq]
    rw [he] at h
    exact h
  · rw [add_sub_cancel_right]
    exact ((x.F.energy.bounded (f * ind S)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (boundedNorm _ hb hδ hnorm) (norm_nonneg _))

namespace StationaryExterior

variable {x : Realized c} {H : Harmonics} {F : Barrier} {d : Mesh s}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

/-- The same comparison works on both installed radiation exits and the
same coherent input. The sole additional support input is the occupied
rounded-band floor on each exit image. -/
theorem exits_trueGraph_of_bandFloor (G : StationaryContactData d) (A : Allocation d)
    (K : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
    (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m)
    {β : ℝ} (hβ : 0 < β)
    (hband : let W := data G A K E hmargin decay
      ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∀ n, ∀ᵐ k ∂volume,
        x.F.wave n w k ≠ 0 → ∀ j, β ≤ IdleLaw.center s (frequency c (k j))) :
    let W := data G A K E hmargin decay
    let p := PartnerWalk.levelPrice d m
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∃ z,
      Graph x.F.energy.operator w z ∧
      ‖z - (c.mass * p : ℝ) • w‖ ≤ c.mass * (p / β * (spacing s / 2)) * ‖v‖ := by
  let W := data G A K E hmargin decay
  let p := PartnerWalk.levelPrice d m
  change ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∃ z,
    Graph x.F.energy.operator w z ∧
    ‖z - (c.mass * p : ℝ) • w‖ ≤ c.mass * (p / β * (spacing s / 2)) * ‖v‖
  intro w hw
  have ha := exits_gridAtom G A K E hmargin decay m hv
  have hstates : w = W.out v ∨ w = W.outPhys v := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hw
  have hatom : (gridFieldEnergy x s).P {p} w = w := by
    rcases hstates with rfl | rfl
    · exact ha.1
    · exact ha.2
  have hnorm : ‖w‖ = ‖v‖ := by
    rcases hstates with rfl | rfl
    · exact W.out.norm_map v
    · exact W.outPhys.norm_map v
  have hp : 0 ≤ p := by
    rcases d.allowed with ⟨_, _, _, _, _, _, _, _, hpos, _⟩
    have hmass : 0 ≤ IdleLaw.mass s m := mul_nonneg (Nat.cast_nonneg m) G.spacing_pos.le
    dsimp [p, PartnerWalk.levelPrice]
    split <;> linarith
  have hb := gridFieldAtom_trueBand x G.spacing_pos hβ hatom (hband w hw)
  rw [← hnorm, ← Complex.coe_smul]
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  exact energyGraph_near_of_band x
    (mul_nonneg hm (mul_nonneg (div_nonneg hp hβ.le) (div_nonneg G.spacing_pos.le (by norm_num)))) hb

end StationaryExterior

end QG.Scalar.Microscopic
