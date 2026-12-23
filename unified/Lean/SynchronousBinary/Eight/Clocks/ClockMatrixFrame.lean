import SynchronousBinary.Eight.Clocks.MatchedClockResolution
import SynchronousBinary.Eight.Compression.OrthogonalFrame

/-! The actual cyclic spectral resolution supplies all columns of a matrix
frame on the full identity. No frame or coordinate existence is assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem cyclic_matrix_frame (k : ℕ) (E F U V L : A) (hE : IsStarProjection E)
    (hL : IsStarProjection L) (hUi : star U*U=1) (hUf : U*star U=1)
    (hVi : star V*V=E) (hVf : V*star V=F) (hEFone : E+F=1)
    (hQ : ∀ i : Fin k, IsStarProjection (U^(i:ℕ)*L*star (U^(i:ℕ))) ∧
      U^(i:ℕ)*L*star (U^(i:ℕ))≤E)
    (horth : ∀ i j : Fin k, i≠j →
      (U^(i:ℕ)*L*star (U^(i:ℕ)))*(U^(j:ℕ)*L*star (U^(j:ℕ)))=0)
    (hsum : (∑ i : Fin k, U^(i:ℕ)*L*star (U^(i:ℕ)))=E) :
    let W : Fin k ⊕ Fin k → A := Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V*(U^(i:ℕ)*L))
    (∀ i, W i*L=W i) ∧
    (∀ i j, star (W i)*W j=if i=j then L else 0) ∧
    (∑ i, W i*star (W i))=1 := by
  let H : Fin k → A := fun i => U^(i:ℕ)*L
  have hHL (i : Fin k) : H i*L=H i := by dsimp [H]; rw [mul_assoc,hL.isIdempotentElem.eq]
  have hi (i : Fin k) : star (H i)*H i=L := by
    have hpow : star (U^(i:ℕ))*U^(i:ℕ)=1 := Unitary.star_mul_self_of_mem
      ((unitary A).pow_mem (Unitary.mem_iff.mpr ⟨hUi,hUf⟩) (i:ℕ))
    calc
      _=L*(star (U^(i:ℕ))*U^(i:ℕ))*L := by simp only [H,star_mul,hL.isSelfAdjoint.star_eq,mul_assoc]
      _=L := by rw [hpow,mul_one,hL.isIdempotentElem.eq]
  have hrange (i : Fin k) : H i*star (H i)=U^(i:ℕ)*L*star (U^(i:ℕ)) := by
    dsimp [H]
    rw [star_mul,hL.isSelfAdjoint.star_eq,←mul_assoc, mul_assoc (U^(i:ℕ)) L,hL.isIdempotentElem.eq]
  have hEH (i : Fin k) : E*H i=H i := by
    have hQH : (H i*star (H i))*H i=H i := by rw [mul_assoc,hi,hHL]
    have hEQ : E*(H i*star (H i))=H i*star (H i) := by
      rw [hrange]; exact ((hQ i).1.le_iff_mul_eq_right hE).mp (hQ i).2
    calc
      _=E*((H i*star (H i))*H i) := by rw [hQH]
      _=H i := by rw [←mul_assoc,hEQ,hQH]
  have hg := MatrixFrame.gram_of_orthogonal_ranges L H hHL hi
    (fun i j hij => by rw [hrange,hrange]; exact horth i j hij)
  have hsumH : (∑ i, H i*star (H i))=E := by simp only [hrange]; exact hsum
  have hVE : V*E=V := by rw [←hVi]; exact ProjectionDifference.triple_of_initial_projection V (hVi.symm ▸ hE)
  have hFsub : F=1-E := eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hEFone)
  have hEF : E*F=0 := by rw [hFsub,mul_sub,mul_one,hE.isIdempotentElem.eq,sub_self]
  exact MatrixFrame.double_frame L E F V hE hEF hEFone hVi hVf hVE H hHL hEH hg hsumH

end SynchronousBinary.ClockDynamics
