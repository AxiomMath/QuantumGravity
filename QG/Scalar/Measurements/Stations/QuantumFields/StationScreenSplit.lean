import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
import QG.Scalar.Measurements.Area.Modular.AreaFrameAction
import QG.Scalar.Fields.Operators.PlaneAxes

/-! A finite nondegenerate screen plane generates one factor on the original Fock carrier. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)
open QG.Approximation (PhaseSpace)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private screenAmp screenAmp_pair screenAmp_valid fockWeyl_eq from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private ampLp_real_smul_eq from QG.Scalar.Measurements.Area.Modular.AreaFrameAction
open private ampLp_finite_sum planeTerm_valid from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false

private def screenForm : LinearMap.BilinForm ℝ RealFrameAmbient :=
  LinearMap.mk₂ ℝ (fun u v => (⟪u, v⟫_ℂ).im)
    (fun u v w => by rw [inner_add_left, Complex.add_im])
    (fun a u v => by
      change (⟪(a : ℂ) • u, v⟫_ℂ).im = _
      rw [inner_smul_left (𝕜 := ℂ) u v, Complex.conj_ofReal, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul])
    (fun u v w => by rw [inner_add_right, Complex.add_im])
    (fun a u v => by
      change (⟪u, (a : ℂ) • v⟫_ℂ).im = _
      rw [inner_smul_right (𝕜 := ℂ) u v, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul])

set_option maxHeartbeats 700000 in
/-- Darboux coordinates for the screen plane give an exact split for its
literal Weyl generators. -/
theorem stationScreenSplit {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (P : Submodule ℝ dialScreen) [Module.Finite ℝ P]
    (hnd : ∀ u ∈ P, (∀ v ∈ P, (⟪u, v⟫_ℂ).im = 0) → u = 0) :
    ∃ A B : Hilbert, ∃ K : Split A B H,
      Set.range K.left.pull = generated (screenWeylGenerators F P) := by
  let embed : P →ₗ[ℝ] RealFrameAmbient := (dialScreen.subtype.restrictScalars ℝ).comp P.subtype
  let σ : LinearMap.BilinForm ℝ P := screenForm.compl₁₂ embed embed
  have hAlt : σ.IsAlt := fun u => inner_self_im (𝕜 := ℂ) (u : dialScreen)
  have hLeft (u : P) (hu : ∀ v : P, σ u v = 0) : u = 0 := by
    apply Subtype.ext
    exact hnd u u.property fun v hv => hu ⟨v, hv⟩
  have hNondegenerate : σ.Nondegenerate := by
    refine ⟨hLeft, fun u hu => hLeft u fun v => ?_⟩
    have hv : (⟪embed v, embed u⟫_ℂ).im = 0 := hu v
    change (⟪embed u, embed v⟫_ℂ).im = 0
    rw [← inner_conj_symm (𝕜 := ℂ) (embed u) (embed v), Complex.conj_im, hv, neg_zero]
  obtain ⟨n, ⟨D⟩⟩ := exists_darbouxFamily (E := P) σ hAlt hNondegenerate
  let q (i : Fin n) := screenAmp (D.q i)
  let p (i : Fin n) := screenAmp (D.p i)
  have hPair (u v : P) : (pairAmp (screenAmp u) (screenAmp v)).im = σ u v :=
    congrArg Complex.im (screenAmp_pair u v)
  have hShift : Shift q p := by
    refine ⟨fun i => ⟨screenAmp_valid _, screenAmp_valid _⟩, fun i j => ?_⟩
    obtain ⟨hqq, hpp, hqp⟩ := D.skew i j
    refine ⟨(hPair _ _).trans hqq, (hPair _ _).trans hpp, ?_⟩
    rw [show (pairAmp (q i) (p j)).im = σ (D.q i) (D.p j) from hPair _ _]
    by_cases hij : i = j <;> simpa [hij] using hqp
  let A := ordinaryPlane (sectors F) hShift
  let synth (a : PhaseSpace n) : P := ∑ i, (a.fst i • D.q i + a.snd i • D.p i)
  have hAmpLp (u : P) : ampLp (screenAmp u) = embed u := dialScreen_rep u
  have hRead (a : PhaseSpace n) : unitaryOp (A.W a) = unitaryOp (screenWeyl F (synth a)) := by
    have hLp : ampLp (planeAmp q p a) = embed (synth a) := by
      rw [planeAmp, (ampLp_finite_sum Finset.univ _ (planeTerm_valid hShift a)).2]
      simp only [synth, map_sum, map_add, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ampLp (a.fst i • screenAmp (D.q i) + a.snd i • screenAmp (D.p i)) = _
      have hq := screenAmp_valid (D.q i)
      have hp := screenAmp_valid (D.p i)
      rw [ampLp_add (line_valid hq (a.fst i)) (line_valid hp (a.snd i)),
        ampLp_real_smul_eq hq, ampLp_real_smul_eq hp, hAmpLp (D.q i), hAmpLp (D.p i)]
    apply congrArg unitaryOp
    change (sectors F).displacement (planeAmp q p a) = F.D (screenAmp (synth a))
    rw [fockWeyl_eq F (screenAmp_valid _)]
    apply (sectors F).displacement_congr (planeAmp_valid hShift a) (screenAmp_valid _)
    have hRep := (frameRep_ampLp (planeAmp_valid hShift a)).symm
    rw [hLp] at hRep
    exact hRep
  have hRange : Set.range (fun a => unitaryOp (A.W a)) = screenWeylGenerators F P := by
    change Set.range (fun a => unitaryOp (A.W a)) =
      Set.range (fun u : P => unitaryOp (screenWeyl F u))
    ext T
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨synth a, (hRead a).symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨a, b, hab⟩ := D.spans u
      let pt : PhaseSpace n := WithLp.toLp 2 (WithLp.toLp 2 a, WithLp.toLp 2 b)
      exact ⟨pt, (hRead pt).trans (congrArg (fun v : P => unitaryOp (screenWeyl F v)) hab.symm)⟩
  obtain ⟨R, K, hK⟩ := regularPlane_split_range A (sectors F).vac (sectors F).vac_norm
  exact ⟨_, R, K, hK.trans (congrArg generated hRange)⟩

end QG.Scalar.Measurements.Stations
