import SynchronousBinary.Six.Geometry.SixDeterminantProduct

/-! Jacobi compression identity for the tracial logarithmic determinant.
A corner is filled with the identity on its complement, so no change of
trace normalization or assumption that the projection is nonzero is needed. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Filter
open scoped Real Topology CStarAlgebra ComplexOrder Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

def fill {A : Type*} [Ring A] (p x : A) := p*x*p+(1-p)

/-- The block factorization uses only a right shear and a left shear. The
compressed inverse on the right is for the full pencil, not the inverse
of a compression. -/
theorem jacobi (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a)
    {X p : A} (pP : IsStarProjection p) (u : IsUnit X) (pivot : IsUnit (fill (1-p) X)) :
    determinant τ (fill (1-p) X)-determinant τ X=determinant τ (fill p X⁻¹ʳ) := by
  let q := 1-p; let B := fill q X; let R := X⁻¹ʳ
  have pp := pP.isIdempotentElem.eq
  have qq : q*q=q := pP.one_sub.isIdempotentElem.eq
  have pq : p*q=0 := by dsimp [q]; rw [mul_sub,mul_one,pp,sub_self]
  have qp : q*p=0 := by dsimp [q]; rw [sub_mul,one_mul,pp,sub_self]
  have Bform : B=q*X*q+p := by dsimp [B,fill,q]; abel
  have pB : p*B=p := by rw [Bform,mul_add,←mul_assoc,←mul_assoc,pq,zero_mul,zero_mul,pp,zero_add]
  have bi : IsUnit B := pivot
  let N := q*X*p
  have NN : N*N=0 := by dsimp [N]; simp only [mul_assoc,show p*(q*(X*p))=0 by rw [←mul_assoc,pq,zero_mul],mul_zero]
  have trN : τ N=0 := by change τ ((q*X)*p)=0; rw [cyc,←mul_assoc,pq,zero_mul,map_zero]
  let K := q+p*R
  have E : K*X=(1+N)*B := by
    have id : q*X*q+N=q*X := by dsimp [N,q]; noncomm_ring
    have NB : N*B=N := by change (q*X*p)*B=_; rw [mul_assoc _ p,pB]
    rw [show K*X=q*X+p by dsimp [K,R]; rw [add_mul,mul_assoc,Ring.inverse_mul_cancel _ u,mul_one],add_mul,one_mul,NB,Bform]; exact (congrArg (·+p) id.symm).trans (by abel)
  have ku : IsUnit K := by
    have nU : IsUnit (1+N) := isUnit_iff_exists_and_exists.mpr ⟨⟨1-N,by noncomm_ring [NN]⟩,⟨1-N,by noncomm_ring [NN]⟩⟩
    have kx : IsUnit (K*X) := E ▸ nU.mul bi
    have kr := kx.mul u.unit⁻¹.isUnit; simpa only [IsUnit.unit_spec,←Ring.inverse_unit,mul_assoc,Ring.mul_inverse_cancel _ u,mul_one] using kr
  let L := -(p*R*q)
  have LL : L*L=0 := by dsimp [L]; rw [neg_mul_neg]; simp only [mul_assoc,show q*(p*(R*q))=0 by rw [←mul_assoc,qp,zero_mul],mul_zero]
  have trL : τ L=0 := by dsimp [L]; rw [map_neg,cyc (p*R) q,←mul_assoc,qp,zero_mul,map_zero,neg_zero]
  have LK : (1+L)*K=fill p R := by
    have prod : (p*R*q)*(p*R)=0 := by simp only [mul_assoc,show q*(p*R)=0 by rw [←mul_assoc,qp,zero_mul],mul_zero]
    rw [add_mul,one_mul,show L*K= -(p*R*q) by dsimp [K,L]; rw [neg_mul,mul_add,mul_assoc _ q,qq,prod,add_zero]]
    dsimp [K,fill,q]; noncomm_ring
  have s := (shear τ cyc herm NN trN bi).1; have t := (shear τ cyc herm LL trL ku).1
  rw [←E,determinant_mul τ cyc ku u] at s; rw [LK] at t
  change determinant τ B-determinant τ X=determinant τ (fill p R); linarith only [s,t]

end SynchronousBinary.Six.Path.LogTrace
