import SynchronousBinary.Tsirelson.DualUnits
import SynchronousBinary.Tsirelson.PhysicalFrame

/-! Physical coordinates over the commutant of a unital matrix system.
Each coefficient is the corresponding corner copied along all diagonal
matrix units. This makes the coefficient inclusion unital. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type} [CStarAlgebra V] (E : Ix → Ix → V)
variable (hE : Rigid.MatrixUnits (n:=2) E)
include hE

private theorem coeff_commute (X : V) (i j k l : Ix) :
    E k l * units E X i j = units E X i j * E k l := by
  simp only [units_apply,Finset.mul_sum,Finset.sum_mul]
  have h (a : Ix) : E k l * (E a i * X * E j a) =
      (if l=a then E k i * X * E j a else 0) := by
    rw [← mul_assoc,← mul_assoc,hE.mul]
    split <;> simp
  have g (a : Ix) : E a i * X * E j a * E k l =
      (if a=k then E a i * X * E j l else 0) := by
    rw [mul_assoc,hE.mul]
    split <;> simp
  simp only [h,g,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

private theorem coeff_reconstruct (X : V) :
    (∑ i, ∑ j, E i j * units E X i j) = X := by
  have h (i j : Ix) : E i j * units E X i j = E i i * X * E j j := by
    rw [units_apply,Finset.mul_sum,Finset.sum_eq_single j]
    · rw [← mul_assoc,← mul_assoc,hE.mul,if_pos rfl]
    · intro a _ ha
      rw [← mul_assoc,← mul_assoc,hE.mul,if_neg (Ne.symm ha),zero_mul,zero_mul]
    · simp
  simp only [h,← Finset.mul_sum,hE.sum,mul_one,← Finset.sum_mul,one_mul]

private theorem coeff_extract (Y : Ix → Ix → V)
    (hY : ∀ i j a b, E a b * Y i j = Y i j * E a b) (i j : Ix) :
    units E (∑ a, ∑ b, E a b * Y a b) i j = Y i j := by
  have h (c a b : Ix) : E c i * (E a b * Y a b) * E j c =
      if i = a then if b = j then E c c * Y a b else 0 else 0 := by
    rw [← mul_assoc,mul_assoc,← hY,← mul_assoc,hE.mul]
    split
    · rw [hE.mul]; split <;> simp
    · simp
  simp only [units_apply,Finset.mul_sum,Finset.sum_mul,h,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte,Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [← Finset.sum_mul,hE.sum,one_mul]

theorem units_equiv [PartialOrder V] [StarOrderedRing V] [Nontrivial V] :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : Nontrivial A) (q : V ≃⋆ₐ[ℂ] Physical.Big (Fin 5) A) (ι : A →⋆ₐ[ℂ] V),
      Function.Injective ι ∧ ∀ X i j, ι (q X i j) = units E X i j := by
  let S := Set.range (fun p : Ix × Ix => E p.1 p.2)
  let C := StarSubalgebra.centralizer ℂ S
  let : IsClosed (C : Set V) := Set.isClosed_centralizer _
  let : PartialOrder C := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C := CStarAlgebra.spectralOrderedRing _
  have mem (X : V) (i j : Ix) : units E X i j ∈ C := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨⟨k,l⟩,rfl⟩
    change E k l * _ = _ * E k l ∧ star (E k l) * _ = _ * star (E k l)
    rw [hE.adj]
    exact ⟨coeff_commute E hE X i j k l,coeff_commute E hE X i j l k⟩
  let φ : V ≃⋆ₐ[ℂ] Matrix Ix Ix C :=
    { toFun := fun X => Matrix.of (fun i j => ⟨units E X i j,mem X i j⟩)
      invFun := fun Y => ∑ i, ∑ j, E i j * (Y i j : V)
      left_inv := coeff_reconstruct E hE
      right_inv := by
        intro Y
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        exact coeff_extract E hE (fun a b => (Y a b : V))
          (fun a b k l => ((StarSubalgebra.mem_centralizer_iff ℂ).mp (Y a b).property _
            ⟨(k,l),rfl⟩).1) i j
      map_mul' := by
        intro X Y
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        simp only [Matrix.of_apply,units_mul E hE,Matrix.mul_apply]
        exact (map_sum C.subtype (fun x =>
          (⟨units E X i x,mem X i x⟩ : C) * ⟨units E Y x j,mem Y x j⟩) Finset.univ).symm
      map_add' := by
        intro X Y
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        change units E (X+Y) i j = units E X i j + units E Y i j
        simp only [units_apply,mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        change units E (c • X) i j = c • units E X i j
        simp only [units_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
      map_star' := by
        intro X
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        change units E (star X) i j = star (units E X j i)
        simp only [units_apply,star_sum,star_mul,hE.adj,mul_assoc] }
  exact ⟨C,inferInstance,inferInstance,inferInstance,inferInstance,
    φ.trans CStarMatrix.ofMatrixStarAlgEquiv,C.subtype,Subtype.val_injective,fun _ _ _ => rfl⟩

end SynchronousBinary.Tsirelson.Dual.Clusters
