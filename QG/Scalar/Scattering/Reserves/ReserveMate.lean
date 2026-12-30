import QG.Scalar.Scattering.Reserves.CellProfile
import QG.Boson.Mate
import QG.Recognition.Total

/-! Spatial reversal of the canonical transport and reality of the reserve. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel CellProfiles Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private def reverseFour (P : Four) : Four := (P.1, -P.2)

private theorem reserve_total_neg (k : Shell n) : total (-k) = reverseFour (total k) := by
  apply Prod.ext <;> simp [total, reverseFour, nullVec, Prod.fst_sum, Prod.snd_sum]

private theorem reserve_mass_reverse (P : Four) : invariantMass (reverseFour P) = invariantMass P := by
  simp [reverseFour, invariantMass, minkowski]

private theorem reserve_boost_reverse (P q : Four) :
    boostTo (reverseFour P) (reverseFour q) = reverseFour (boostTo P q) := by
  unfold boostTo
  rw [reserve_mass_reverse P]
  apply Prod.ext
  · simp [reverseFour]
  · simp [reverseFour, smul_neg, add_comm]

private theorem reserve_restShape_neg (k : Shell n) : restShape (-k) = -restShape k := by
  funext i
  have hrest : rest (reverseFour (total k)) (reverseFour (nullVec (k i))) =
      reverseFour (rest (total k) (nullVec (k i))) := by
    simpa only [rest, reverseFour, neg_neg] using
      reserve_boost_reverse (reverseFour (total k)) (nullVec (k i))
  have hn : nullVec ((-k) i) = reverseFour (nullVec (k i)) := by
    simp [nullVec, reverseFour]
  unfold restShape
  rw [reserve_total_neg, reserve_mass_reverse, hn, hrest]
  change _ • -(rest (total k) (nullVec (k i))).2 = -(_ • (rest (total k) (nullVec (k i))).2)
  exact smul_neg _ _

private theorem reserve_screen_reverse (P : Four) (k : Space3) (a : Axis) :
    screenTransport (boostTo (reverseFour P)) (-k) a = screenTransport (boostTo P) k a := by
  let v := axis a - (k a / ‖k‖ ^ 2) • k
  have hv : axis a - ((-k) a / ‖-k‖ ^ 2) • (-k) = v := by
    simp [v, PiLp.neg_apply, neg_div, sub_eq_add_neg]
  have hspace :
      boostTo (reverseFour P) (0, v) = (-(boostTo P (0,v)).1, (boostTo P (0,v)).2) := by
    apply Prod.ext
    · change (P.1 * 0 + ⟪-P.2, v⟫_ℝ) / invariantMass (reverseFour P) = _
      simp [reserve_mass_reverse, boostTo, neg_div]
    · change v + ((0 + ⟪-P.2,v⟫_ℝ / (P.1 + invariantMass (reverseFour P))) /
        invariantMass (reverseFour P)) • (-P.2) = _
      simp [reserve_mass_reverse, boostTo, neg_div]
  have hn : nullVec (-k) = reverseFour (nullVec k) := by simp [nullVec, reverseFour]
  unfold screenTransport
  rw [hv]
  dsimp only
  rw [hspace, hn, reserve_boost_reverse]
  simp [reverseFour, v, neg_div]

private theorem reserve_component_reverse (P : Four) (k : Space3) (a b : Component) :
    componentTransport (boostTo (reverseFour P)) (-k) a b =
      conj (componentTransport (boostTo P) k a b) := by
  cases a with
  | inl a => cases b with
    | inl b => rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩
               simp [componentTransport, reserve_screen_reverse]
    | inr b => simp [componentTransport]
  | inr a => cases b <;> simp [componentTransport]

private theorem reserve_unitShapes_neg (q : Shell n) : -q ∈ unitShapes n ↔ q ∈ unitShapes n := by
  change ((∀ i, (-q) i ≠ 0) ∧ total (-q) = (1, 0)) ↔ ((∀ i, q i ≠ 0) ∧ total q = (1,0))
  rw [reserve_total_neg]
  simp [reverseFour, Prod.ext_iff]

private theorem reserve_wave_mate (x : Realized c) (v : x.H.E) (l : ℕ) :
    x.F.wave l (x.θ.boundary.symmetry.mate v) =ᵐ[volume] Boson.mateSector (x.F.wave l v) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let E : {f : Amp // Amplitude f} → x.H.E := fun f => x.F.expVec f
  let J := x.θ.boundary.symmetry
  have hE : Recognition.Total E := by
    apply (Recognition.totalSpan E).2
    have he : Set.range E = x.F.expVec '' {f | Amplitude f} := by
      ext z
      constructor
      · rintro ⟨⟨f,hf⟩, rfl⟩
        exact ⟨f, hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨⟨f,hf⟩, rfl⟩
    rw [he]
    exact x.F.total
  have he : J.mate v = S.mate v := by
    apply Recognition.eqByTotal hE
    intro ⟨f, hf⟩
    change ⟪x.F.expVec f, J.mate v⟫_ℂ = ⟪x.F.expVec f, S.mate v⟫_ℂ
    have hj := J.anti (J.mate (x.F.expVec f)) v
    have hs := S.anti (S.mate (x.F.expVec f)) v
    rw [J.involutive] at hj
    rw [S.mate_sq] at hs
    rw [hj, hs, J.onMate f hf]
    congr 2
    apply S.ext
    intro l
    refine (x.F.exponential _ (Boson.mate_valid hf) l).trans ?_
    refine EventuallyEq.trans ?_ ((S.wave_mate (x.F.expVec f) l).trans
      (Boson.mateSector_congr (x.F.exponential f hf l))).symm
    exact ae_of_all _ fun k => funext fun i => by
      simp [Boson.mateSector, exponentialSector, realMate, map_prod]
  rw [he]
  exact S.wave_mate v l

private theorem reserve_mate_cartesian (p : Profile c M ϑ j)
    (hp : ∀ P, p.value (-P) = p.value P) (s : ShapeField n) :
    Boson.mateSector (cartesian c (transportedProfile p s)) =
      cartesian c (transportedProfile p (fun P q i => conj (s (-P) (-q) i))) := by
  funext k i
  let g := c.hbar • k
  have hneg : c.hbar • (-k) = -g := by simp [g]
  have hms : massShell (-g) ↔ massShell g := by
    unfold massShell
    rw [reserve_total_neg, reserve_mass_reverse]
    simp
  have hj : jac c (-g) = jac c g := by simp [jac]
  change conj (transportedProfile p s (c.hbar • (-k)) i / jac c (c.hbar • (-k))) =
    transportedProfile p (fun P q i => conj (s (-P) (-q) i)) g i / jac c g
  rw [hneg, hj]
  by_cases hg : massShell g
  · simp only [transportedProfile, ite_eq_left (hms.mpr hg), ite_eq_left hg]
    simp only [reserve_total_neg, reserve_restShape_neg, logCoordinate, reserve_mass_reverse]
    change conj ((p.value (-(total g).2) (Real.log (invariantMass (total g) / ϑ.massUnit)) : ℂ) *
      transport (boostTo (reverseFour (total g))) (-restShape g) (s (-(total g).2) (-restShape g)) i /
      (halfDensity n (invariantMass (total g)) (total g).1 : ℂ) / (jac c g : ℂ)) = _
    simp only [hp, map_div₀, map_mul, Complex.conj_ofReal, transport, map_sum]
    congr 3
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (congrArg conj
      (reserve_component_reverse (total g) (restShape g l) (b l) (i l))).trans (by simp)
  · simp only [transportedProfile, ite_eq_right hg, ite_eq_right (mt hms.mp hg), zero_div, map_zero]

theorem reserveTensorRange_mate (x : Realized c) (p : Profile c M ϑ j)
    (hp : ∀ P, p.value (-P) = p.value P)
    {shapes : Space3 → Set (Shell n)}
    (hshapes : ∀ P q, -q ∈ shapes (-P) ↔ q ∈ shapes P)
    {v : x.H.E} (hv : tensorRange x p shapes v) :
    tensorRange x p shapes (x.θ.boundary.symmetry.mate v) := by
  obtain ⟨h₀, s, hs, hw⟩ := hv
  refine ⟨fun l hl => (reserve_wave_mate x v l).trans ((Boson.mateSector_congr (h₀ l hl)).trans
    (ae_of_all _ fun k => funext fun i => by simp [Boson.mateSector])),
    fun P q i => conj (s (-P) (-q) i), fun P q hq => ?_, ?_⟩
  · funext i
    have he := congrFun (hs (-P) (-q) (mt (hshapes P q).mp hq)) i
    change conj (s (-P) (-q) i) = 0
    simp only [he, Pi.zero_apply, map_zero]
  · rw [← reserve_mate_cartesian p hp s]
    exact (reserve_wave_mate x v n).trans (Boson.mateSector_congr hw)

theorem fourReserve_mate (x : Realized c) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    {v : x.H.E} (hv : tensorRange x (fourProfile c M ϑ j) (fun _ => unitShapes 4) v) :
    tensorRange x (fourProfile c M ϑ j) (fun _ => unitShapes 4)
      (x.θ.boundary.symmetry.mate v) :=
  reserveTensorRange_mate x _ (fun P => fourProfile_radial c M ϑ j (-P) P (norm_neg P))
    (fun _ => reserve_unitShapes_neg) hv

end QG.Scalar.Scattering
