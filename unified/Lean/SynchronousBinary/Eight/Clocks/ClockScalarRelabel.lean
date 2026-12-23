import SynchronousBinary.Eight.Clocks.ClockSixMomentDefinitions
import SynchronousBinary.Eight.Clocks.ClockScalarPlanes

/-! Covariance of the actual six scalar matrices under a label equivalence
intertwining the predecessor permutations. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem plane_relabel (β : I ≃ J) (π : I ≃ I) (σ : J ≃ J)
    (hπ : ∀ i, β (π i)=σ (β i)) (a b c d : J → ℂ) (i j : I ⊕ I) :
    plane π (a ∘ β) (b ∘ β) (c ∘ β) (d ∘ β) i j=
      plane σ a b c d (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
  have hs (i) : β (π.symm i)=σ.symm (β i) := by
    apply σ.injective
    rw [←hπ,π.apply_symm_apply,σ.apply_symm_apply]
  cases i <;> cases j <;>
    simp only [plane,Function.comp_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
      hs,←hπ,β.injective.eq_iff]

theorem allSix_relabel (β : I ≃ J) (π : I ≃ I) (σ : J ≃ J)
    (hπ : ∀ i, β (π i)=σ (β i)) (x : J → ℝ) (e : J → Bool) (i₀ : I)
    (a : Fin 6) (i j : I ⊕ I) :
    allSix (x ∘ β) π (e ∘ β) i₀ a i j=
      allSix x σ e (β i₀) a (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
  have hp (π' : I ≃ I) (σ' : J ≃ J) (h : ∀ i, β (π' i)=σ' (β i)) :
      p (x ∘ β) π' i j=p x σ' (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
    simpa only [p,Function.comp_def] using plane_relabel β π' σ' h
      (fun j => c (x j)^2) (fun j => c (x j)*s (x j))
      (fun j => c (x j)*s (x j)) (fun j => s (x j)^2) i j
  have hq (π' : I ≃ I) (σ' : J ≃ J) (h : ∀ i, β (π' i)=σ' (β i)) :
      q (x ∘ β) π' i j=q x σ' (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
    simpa only [q,Function.comp_def] using plane_relabel β π' σ' h
      (fun j => s (x j)^2) (fun j => c (x j)*s (x j))
      (fun j => c (x j)*s (x j)) (fun j => c (x j)^2) i j
  have hB : B (e ∘ β) i j=B e (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
    cases i <;> cases j <;> simp [B,Matrix.diagonal,β.injective.eq_iff]
  have hendpoint : endpoint i₀ i j=endpoint (β i₀) (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
    cases i <;> cases j <;> simp [endpoint,Matrix.diagonal,β.injective.eq_iff]
  have hZ : Z (x ∘ β) π (e ∘ β) i₀ i j=
      Z x σ e (β i₀) (Equiv.sumCongr β β i) (Equiv.sumCongr β β j) := by
    simp only [Z,J_diagonal,Matrix.add_apply,hendpoint]
    congr 1
    simpa only [Function.comp_def,hπ] using plane_relabel β π σ hπ
      (fun j => digit (e (σ j))*s (x j)^2)
      (fun j => digit (e (σ j))*c (x j)*s (x j))
      (fun j => digit (e (σ j))*c (x j)*s (x j))
      (fun j => digit (e (σ j))*c (x j)^2) i j
  fin_cases a
  · exact hp (Equiv.refl I) (Equiv.refl J) (fun _ => rfl)
  · exact hq (Equiv.refl I) (Equiv.refl J) (fun _ => rfl)
  · exact hp π σ hπ
  · exact hq π σ hπ
  · exact hB
  · exact hZ

end SynchronousBinary.ClockScalar
