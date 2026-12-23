import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A full injective enumeration by permutation powers closes after card I. -/
noncomputable section
namespace SynchronousBinary.ClockDynamics
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem full_orbit_period (π : I ≃ I) (i₀ : I)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π^(n:ℕ)) i₀)) :
    (π^Fintype.card I) i₀=i₀ := by
  have hs : Function.Surjective (fun n : Fin (Fintype.card I) => (π^(n:ℕ)) i₀) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hcycle,by simp⟩).2
  have hc : Equiv.Perm.IsCycleOn π (Finset.univ : Finset I) := by
    refine ⟨?_,?_⟩
    · simpa using π.bijective.bijOn_univ
    · intro a _ b _
      obtain ⟨n,rfl⟩ := hs a
      obtain ⟨m,rfl⟩ := hs b
      exact (Equiv.Perm.sameCycle_pow_left).mpr
        ((Equiv.Perm.sameCycle_pow_right).mpr (Equiv.Perm.SameCycle.refl π i₀))
  simpa using hc.pow_card_apply (Finset.mem_univ i₀)

theorem orbit_rotate (k : ℕ) (π : I ≃ I) (i₀ : I)
    (hperiod : (π^k) i₀=i₀) (i : Fin k) :
    (π^((finRotate k i:Fin k):ℕ)) i₀=(π^((i:ℕ)+1)) i₀ := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    by_cases he : i=Fin.last k
    · subst i
      simp only [finRotate_last,Fin.val_zero,Fin.val_last,pow_zero,Equiv.Perm.one_apply]
      exact hperiod.symm
    · rw [coe_finRotate_of_ne_last he]

end SynchronousBinary.ClockDynamics
