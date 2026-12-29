import SynchronousBinary.Tsirelson.WordShiftCorner
import SynchronousBinary.Tsirelson.RigidMoving
import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.PhysicalFrame

/-! Splitting a unital family of physical matrix units in the matrix
ultraproduct. The coefficient algebra is the actual normalized corner. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter Rigid
open Six.Front.DoubleLimit (U)
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {C : MatrixState U} {E : Site n → Site n → C.A}

theorem units_corner (h : MatrixUnits E) :
    IsStarProjection (E 0 0) ∧ (Fintype.card (Site n) : ℝ) * C.real (E 0 0) = 1 := by
  refine ⟨⟨show _ * _ = _ by rw [h.mul,if_pos rfl],h.adj _ _⟩,?_⟩
  have he (i : Site n) : C.real (E i i) = C.real (E 0 0) := by
    simpa only [h.mul,if_true] using C.cyclic (E i 0) (E 0 i)
  have e : C.real (∑ i, E i i) = 1 := (congrArg C.real h.sum).trans (congrArg Complex.re C.unit)
  simpa only [map_sum,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using e

section
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem coordinates_aux {E : Site n → Site n → A} (h : MatrixUnits E)
    (f : B →⋆ₙₐ[ℂ] A) (u : f 1 = E 0 0) (inj : Function.Injective f)
    (onto : ∀ x, E 0 0 * x * E 0 0 = x → ∃ y, f y = x) :
    ∃ φ : A →⋆ₐ[ℂ] Matrix (Site n) (Site n) B,
      (∀ x i j, f (φ x i j) = E 0 i * x * E j 0) ∧
      ∀ m : Rigid.Mat n, ∀ i j, φ (Rigid.amplify E m) i j = m i j • (1:B) := by
  have hs (x : A) (i j : Site n) :
      E 0 0 * (E 0 i * x * E j 0) * E 0 0 = E 0 i * x * E j 0 := by
    rw [← mul_assoc,← mul_assoc,h.mul,if_pos rfl,mul_assoc,h.mul,if_pos rfl]
  choose q hq using fun x i j => onto _ (hs x i j)
  let Q (x : A) : Matrix (Site n) (Site n) B := q x
  have he (x i j) : f (Q x i j) = E 0 i * x * E j 0 := hq x i j
  have h1 : Q 1 = 1 := by
    apply Matrix.ext
    intro i j
    apply inj
    rw [he,mul_one,h.mul,Matrix.one_apply]
    split <;> simp [u]

  have hs' (z : ℂ) (x) : Q (z • x) = z • Q x := by
    apply Matrix.ext
    intro i j
    apply inj
    rw [Matrix.smul_apply,map_smul,he,he,mul_smul_comm,smul_mul_assoc]
  let φ : A →⋆ₐ[ℂ] Matrix (Site n) (Site n) B :=
    { toFun := Q
      map_zero' := by
        apply Matrix.ext
        intro i j
        apply inj
        rw [he,mul_zero,zero_mul,Matrix.zero_apply,map_zero]
      map_one' := h1
      map_add' := by
        intro x y
        apply Matrix.ext
        intro i j
        apply inj
        rw [Matrix.add_apply,map_add,he,he,he,mul_add,add_mul]
      map_star' := by
        intro x
        apply Matrix.ext
        intro i j
        apply inj
        rw [Matrix.star_apply,map_star,he,he,star_mul,star_mul,h.adj,h.adj,mul_assoc]
      map_mul' := by
        intro x y
        apply Matrix.ext
        intro i j
        apply inj
        rw [Matrix.mul_apply,map_sum,he]
        have aux (k : Site n) :
            f (Q x i k * Q y k j) = E 0 i * x * E k k * y * E j 0 := by
          rw [map_mul,he,he,← mul_assoc,← mul_assoc,mul_assoc _ (E k 0),h.mul,if_pos rfl]
        simp only [aux,← Finset.sum_mul,← Finset.mul_sum,h.sum,one_mul,mul_assoc]
      commutes' := by
        intro z
        rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,hs',h1] }
  refine ⟨φ,he,?_⟩
  · intro m i j
    apply inj
    change f (Q _ i j) = _
    rw [he,← Complex.coe_smul,map_smul, u,Complex.coe_smul]
    simp only [Rigid.amplify,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
      smul_mul_assoc,h.mul,ite_mul,zero_mul,smul_ite,smul_zero]
    simp

end

lemma multiply_mass {J : Type*} [Fintype J] {r d : ℝ} (hd : d * r = 1)
    (f g : J → ℝ) (h : ∀ i, r * f i = g i) : ∑ i, f i = d * ∑ i, g i := by
  simp only [← h,← Finset.mul_sum,← mul_assoc,hd,one_mul]

theorem units_coordinates (h : MatrixUnits E) :
    ∃ (D : MatrixState U) (φ : C.A →⋆ₐ[ℂ] Matrix (Site n) (Site n) D.A),
      (∀ x, ∑ i, D.real (φ x i i) = (Fintype.card (Site n) : ℝ) * C.real x) ∧
      ∀ m : Rigid.Mat n, ∀ i j, φ (Rigid.amplify E m) i j = m i j • (1:D.A) := by
  obtain ⟨hp,hp'⟩ := units_corner h
  have hp0 : 0 < C.real (E 0 0) := pos_of_mul_pos_right
    (show 0 < _ by rw [hp']; norm_num) (by positivity)
  obtain ⟨V⟩ := C.corner Nat.hyperfilter_le_atTop (E 0 0) hp hp0
  obtain ⟨Q,he,hm⟩ := coordinates_aux h V.incl V.unit V.inj V.onto
  refine ⟨V.D,Q,?_,hm⟩
  · intro x
    have htr (i : Site n) :
        C.real (E 0 0) * V.D.real (Q x i i) = C.real (E i i * x) := by
      rw [← V.real hp,he,C.cyclic _ (E i 0),← mul_assoc,h.mul,if_pos rfl]
    refine (multiply_mass hp' _ _ htr).trans ?_
    rw [← map_sum,← Finset.sum_mul,h.sum,one_mul]
end SynchronousBinary.Tsirelson.Word.Shift

