import QG.Geometry.Hamiltonian.SolvedPlanes
import QG.Geometry.Hamiltonian.MatrixRay
import QG.Geometry.Hamiltonian.FreeEnergy

/-! The radial coefficients here are genuine derivatives divided by j!.
In particular U and Y₂ use different powers of κ. Curvature coefficients
are taken before removing any divergence. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

def tensorAt (q : TT) (x : Space3) : Mat3 :=
  Matrix.of fun i j => q.val i j x

theorem tensorAt_symm (q : TT) (x : Space3) : (tensorAt q x).IsSymm :=
  Matrix.IsSymm.ext fun i j => congrArg (fun f : Test => f x) ((tt_spec q).1 j i)

theorem tensorAt_trace (q : TT) (x : Space3) : (tensorAt q x).trace = 0 :=
  (tt_spec q).2.1 x

def pureMetric (q : TT) (t : ℝ) : Metric3 :=
  fun x => 1 + t • tensorAt q x

def curvCoeff (j : ℕ) (q : TT) (x : Space3) : ℝ :=
  rayCoeff j (fun t => curvatureVolume (pureMetric q t) x)

def rayLabel (z : Label) : ℝ →ₗ[ℝ] Label := (LinearMap.id (R := ℝ)).smulRight z

@[simp] theorem rayLabel_apply (z : Label) (t : ℝ) : rayLabel z t = t • z := rfl

def rayField (j : ℕ) (f : ℝ → Function3) : Function3 :=
  fun x => rayCoeff j (fun t => f t x)

def rayPot (C : Chart c) (z : Label) (j : ℕ) : Potentials where
  u := rayField j (fun t => (C.solve (t • z)).u)
  Y i := rayField j (fun t => (C.solve (t • z)).Y i)

def longitudinalAt (Y : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => longitudinal Y i j x

def lapPair (q : TT) (x : Space3) : ℝ :=
  ∑ i, ∑ j, q.val i j x * grad2 (q.val i j) x

def quadraticSource (z : Label) (x : Space3) : ℝ :=
  (tensorSquare z.2.1 x + z.2.2 x ^ 2 + gradientSquare z.1.2 x) / 8 -
    curvCoeff 2 z.1.1 x / 2

def quadraticVector (z : Label) (i : Axis) (x : Space3) : ℝ :=
  z.2.2 x * partialD z.1.2 i x / 2 -
    ∑ k, ∑ l, flatGamma (tensorAt z.1.1) i k l x * z.2.1.val k l x

def vertexU (C : Chart c) (z : Label) (x : Space3) : ℝ :=
  (rayPot C z 2).u x / c.kappa^2

def vertexT (z : Label) (x : Space3) : ℝ :=
  quadraticSource z x - z.2.2 x ^ 2 + lapPair z.1.1 x

def vertexW (C : Chart c) (z : Label) : Metric3 :=
  longitudinalAt (rayPot C z 2).Y

variable {d n : ℕ} {f : ℝ → Function3}

theorem rayField_eq (j : ℕ) (f : ℝ → Function3) :
    rayField j f = fun x => (j.factorial : ℝ)⁻¹ * variation f (fun _ : Fin j => 1) x := by
  funext x
  simp only [rayField, rayCoeff, variation, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Finset.prod_const_one, smul_eq_mul, one_mul, div_eq_inv_mul]

theorem Profile.ray_diff (h : Profile (n+1) d f) (j : ℕ) (i : Axis) :
    rayField j (Geometry.diff i f) = partialD (rayField j f) i := by
  rw [rayField_eq, rayField_eq, partialD_scale, (h.spatial_variation _).2]

theorem Profile.ray_end (h : Profile 2 3 f) (j : ℕ) :
    EndField (rayField j f) := by
  let a := (j.factorial : ℝ)⁻¹
  have he := h.endField (fun _ : Fin j => 1)
  rw [rayField_eq]
  exact ⟨contDiff_const.mul he.smooth, he.field.scale a, fun i => by
    rw [partialD_scale]; exact (he.gradient i).scale a⟩

theorem Decay.ray_integral (h : Decay d f) (hd : 12 < d) (j : ℕ) :
    Integrable (rayField j f) ∧
      rayCoeff j (fun t => ∫ x, f t x) = ∫ x, rayField j f x := by
  obtain ⟨hi, he⟩ := h.integral_variation hd (fun _ : Fin j => 1)
  rw [rayField_eq, integral_const_mul, ← he]
  simp only [rayCoeff, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Finset.prod_const_one, smul_eq_mul, one_mul, div_eq_inv_mul]
  exact ⟨hi.const_mul _, trivial⟩

theorem rayPot_end (C : Chart c) (z : Label) (j : ℕ) : PotentialEnd (rayPot C z j) :=
  ⟨((plane_bounds C (rayLabel z)).u 2).ray_end j,
    fun i => ((plane_bounds C (rayLabel z)).Y 2 i).ray_end j⟩

theorem rayPot_zero (C : Chart c) (z : Label) :
    (rayPot C z 0).u = 0 ∧ (rayPot C z 0).Y = 0 := by
  constructor
  · funext x
    simp [rayPot, rayField, rayCoeff_zero, C.origin.1]
  · funext i x
    simp [rayPot, rayField, rayCoeff_zero, C.origin.2]

theorem rayPot_one (C : Chart c) (z : Label) :
    (rayPot C z 1).u = 0 ∧ (rayPot C z 1).Y = 0 := by
  have H := plane_bounds C (rayLabel z)
  have he (f : ℝ → Function3) : rayField 1 f = first (1 : ℝ) f := by
    simp [rayField_eq, first]
  simp only [rayPot, he]
  exact ⟨H.scalar_first_zero 1, H.vector_first_zero 1⟩

end QG.Geometry
