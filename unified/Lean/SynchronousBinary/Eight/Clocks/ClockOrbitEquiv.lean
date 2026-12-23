import SynchronousBinary.Eight.Clocks.ClockCycleClosure

/-! The actual scalar orbit enumerates the original label set and intertwines
its cyclic predecessor with the original permutation. -/
noncomputable section
namespace SynchronousBinary.ClockDynamics
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_orbit_equiv (π : I ≃ I) (i₀ : I)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀)) :
    ∃ β : Fin (Fintype.card I) ≃ I,
      (∀ n, β n=(π.symm^(n:ℕ)) i₀) ∧
      β ⟨0,Fintype.card_pos_iff.mpr ⟨i₀⟩⟩=i₀ ∧
      ∀ n, β ((finRotate (Fintype.card I)).symm n)=π (β n) := by
  let β : Fin (Fintype.card I) ≃ I := Equiv.ofBijective
    (fun n => (π.symm^(n:ℕ)) i₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hcycle,by simp⟩)
  have hβ (n) : β n=(π.symm^(n:ℕ)) i₀ := rfl
  refine ⟨β,hβ,?_,?_⟩
  · simp only [hβ,Fin.val_zero,pow_zero,Equiv.Perm.one_apply]
  · intro n
    have hs (m) : β (finRotate (Fintype.card I) m)=π.symm (β m) := by
      rw [hβ,hβ,orbit_rotate (Fintype.card I) π.symm i₀ (full_orbit_period π.symm i₀ hcycle),
        pow_succ',Equiv.Perm.mul_apply]
    have h := congrArg π (hs ((finRotate (Fintype.card I)).symm n))
    simpa only [Equiv.apply_symm_apply] using h.symm

end SynchronousBinary.ClockDynamics
