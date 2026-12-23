import SynchronousBinary.Six.Analysis.SixTridiagonalScore

/-! Physical matrix units of the explicit five-row source. These identify the
orientation of its *actual* companion blocks, including the missing edge. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Front.SitePair
open Matrix Finset
open scoped Classical
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [StarRing A] [Algebra ℝ A]

lemma placed_lower (π : Option I ≃ Option I) : place π (lower I A)=∑ i : I,Matrix.single (Sum.inr i : Site I) (.inl (π (some i))) 1 := by
  apply Matrix.ext; intro p q
  obtain ⟨x,rfl⟩ := (layout π).surjective p; obtain ⟨y,rfl⟩ := (layout π).surjective q
  rw [place_entry,Matrix.sum_apply]
  change Matrix.fromBlocks (Matrix.scalar Unit (0:A)) 0 0 (Matrix.blockDiagonal (fun _ : I=>!![0,0;1,0])) x y=_
  rcases x with a|⟨n,i⟩ <;> rcases y with b|⟨m,j⟩
  · cases a; cases b; simp [layout,Matrix.single]
  · cases a; fin_cases m <;> simp [layout,Matrix.single]
  · cases b; fin_cases n <;> simp [layout,Matrix.single]
  · fin_cases n <;> fin_cases m <;> simp [layout,Matrix.single,Matrix.blockDiagonal_apply]
    by_cases eq : i=j
    · subst j; simp; rw [show univ.filter (fun t : I=>t=i)={i} by ext; simp]; simp
    · have z : univ.filter (fun t=>t=i ∧ t=j)=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro t ht; obtain ⟨l,r⟩ := (mem_filter.mp ht).2; exact eq (l.symm.trans r)
      rw [if_neg eq,z,card_empty,Nat.cast_zero]

lemma lower_column (π : Option I ≃ Option I) (i : I) (j : Site I) (x : A) : place π (lower I A)*single (.inl (π (some i))) j x=single (.inr i) j x := by
  rw [placed_lower,sum_mul,sum_eq_single i]
  · rw [single_mul_single_same,one_mul]
  · intro t _ ne; exact single_mul_single_of_ne (1:A) _ _ _ (by simpa using ne) x
  · simp
lemma lower_root (π : Option I ≃ Option I) (j : Site I) (x : A) : place π (lower I A)*single (.inl (π none)) j x=0 := by
  rw [placed_lower,sum_mul]; exact sum_eq_zero (fun t _=>single_mul_single_of_ne (1:A) _ _ _ (by simp) x)
lemma upper_column (π : Option I ≃ Option I) (i : I) (j : Site I) (x : A) : star (place π (lower I A))*single (.inr i) j x=single (.inl (π (some i))) j x := by
  rw [placed_lower,star_sum,sum_mul,sum_eq_single i]
  · simp [Matrix.star_eq_conjTranspose,conjTranspose_single,single_mul_single_same]
  · intro t _ ne; rw [Matrix.star_eq_conjTranspose,conjTranspose_single,star_one]; exact single_mul_single_of_ne (1:A) _ _ _ (by simpa using ne) x
  · simp
end SynchronousBinary.Six.Front.SitePair

namespace SynchronousBinary.Six.Front
open Matrix Finset
open scoped ComplexOrder CStarAlgebra Classical
variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel}
variable (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M)
def cell (i j : Site I) (x : Coeff N) := φ (single i j x)
lemma cell_add (i j : Site I) (x y : Coeff N) : cell φ i j (x+y)=cell φ i j x+cell φ i j y := by simp [cell,Matrix.single_add]
lemma cell_smul (i j : Site I) (s : ℝ) (x : Coeff N) : cell φ i j (s • x)=s • cell φ i j x := by simp only [cell,←Matrix.smul_single,←Complex.coe_smul,map_smul]
lemma cell_zero (i j : Site I) : cell φ i j 0=0 := by simp [cell]
lemma cell_mul (i j k : Site I) (x y : Coeff N) : cell φ i j x*cell φ j k y=cell φ i k (x*y) := by rw [cell,cell,←map_mul,single_mul_single_same]; rfl
lemma cell_star (i j : Site I) (x : Coeff N) : star (cell φ i j x)=cell φ j i (star x) := by simp only [cell,←map_star,Matrix.star_eq_conjTranspose,conjTranspose_single]
private lemma diag_single (x : Site I → Coeff N) (i j : Site I) (a : Coeff N) : Matrix.diagonal x*single i j a=single i j (x i*a) := by
  apply Matrix.ext; intro l k; rw [diagonal_mul]; by_cases u : i=l <;> by_cases v : j=k <;> simp [single,u,v]
lemma hcol (x : Option I → Coeff N) (i : Option I) (j : Site I) (a : Coeff N) : φ (horizontal x)*cell φ (.inl i) j a=cell φ (.inl i) j (x i*a) := by simp only [cell,←map_mul,horizontal,diag_single,Sum.elim_inl]
lemma vcol (x : I → Coeff N) (i : I) (j : Site I) (a : Coeff N) : φ (vertical x)*cell φ (.inr i) j a=cell φ (.inr i) j (x i*a) := by simp only [cell,←map_mul,vertical,diag_single,Sum.elim_inr]
end SynchronousBinary.Six.Front
