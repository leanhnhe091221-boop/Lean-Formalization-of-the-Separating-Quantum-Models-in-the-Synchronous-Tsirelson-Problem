import SynchronousBinary.Six.Analysis.SixDyadicPeriod
import SynchronousBinary.Six.Analysis.SixShortWords
import SynchronousBinary.Six.Analysis.SixRecoveredTest

/-! Interface between the scalar eight-lane arithmetic and five-row phase
recovery. The residue-separation input of the operator theorem is discharged
for a packed origin (possibly rotated to the distinguished root). -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset Function
open scoped Classical
namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)

/-- The noncollision inequality required by `recovered_clock_test`, with
r the reciprocal of a positive rotated reference level M. -/
theorem residue_separation (j q : ℕ) {a : ℕ → ℝ} {y M : ℝ} (nonzero : M≠0) (code : ∀ i<8,a i∈W.order)
    (origin : (W.α^(W.rounds j)-1)*y=lanes 8 W.gamma a) (hit : ∃ i : Fin 8,W.reduction ⟨a i.val,code _ i.isLt⟩≠0)
    (rot : M-W.gamma^q*y∈valueRing W.gamma) :
    ∀ i k : Fin (8*W.rounds j),i≠k → ∀ z∈valueRing W.gamma,W.gamma^i.val-W.gamma^k.val≠M⁻¹*z := by
  let F := advance W.gamma; let c := siteClass W.gamma y; let c' := siteClass W.gamma M
  have K := W.period_exact j code origin hit
  have exactK : minimalPeriod F c=8*W.rounds j := K
  have KP : 0<8*W.rounds j := mul_pos (by decide) (mul_pos W.redOrder_pos (pow_pos (by decide) _))
  have cyc : c∈periodicPts F := ⟨8*W.rounds j,KP,(isPeriodicPt_iff_minimalPeriod_dvd).mpr (exactK ▸ dvd_refl _)⟩
  have rotate : c'=F^[q] c := by rw [show F=advance W.gamma from rfl,show c=siteClass W.gamma y from rfl,advance_n]; exact Quotient.sound rot
  have period : minimalPeriod F c'=8*W.rounds j := by rw [rotate,minimalPeriod_apply_iterate cyc,exactK]
  intro i k ne z mem eq
  have rel : W.gamma^i.val*M-W.gamma^k.val*M∈valueRing W.gamma := by rw [←sub_mul,eq,mul_comm M⁻¹,mul_assoc,inv_mul_cancel₀ nonzero,mul_one]; exact mem
  have equal : F^[i.val] c'=F^[k.val] c' := by change (advance W.gamma)^[i.val] (siteClass W.gamma M)=(advance W.gamma)^[k.val] (siteClass W.gamma M); rw [advance_n,advance_n]; exact Quotient.sound rel
  exact ne (Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [period]; exact i.isLt) (by rw [period]; exact k.isLt)).mp equal))

/-- A consecutive pulse in any round offset, including an offset depending
on k, satisfies the surviving-lane test. -/
lemma pulse_hit (u H : ℕ) (hp : 0<H) (hd : H≤2*W.n) (w : W.order)
    (eq : w.val=W.α^u*packet (range H) W.α) : W.reduction w≠0 := by
  have e : w=W.root^u*W.ofPoly (binary (range H)) := Subtype.ext (eq.trans (congrArg (W.α^u*·) (binary_value _ _).symm))
  rw [e,map_mul,map_pow]; exact mul_ne_zero (pow_ne_zero _ ((W.root_unit.map W.reduction).ne_zero)) (W.pulse_nonzero hp hd)

/-- Packing two independent label sets on a common algebraic clock. The
choice of degree is cofinal; the binary Laurent classifications are exact. -/
theorem two_selectors (S T : Finset ℕ) (J P N : ℕ) (s0 : S.Nonempty) (t0 : T.Nonempty) (s1 : ∀ i∈S,i≤J) (t1 : ∀ i∈T,i≤P)
    (m : ℕ) (hm : 2≤m) (room : max J P<m^120) (size : 2*max S.card T.card+2≤m) :
    ∃ W : AlgebraicWord m N,∀ (A : Finset ℕ) (K : ℕ), (A=S ∧ K=J ∨ A=T ∧ K=P) →
      let h := m^120; let D := 2*W.n; let code := allowed W.s A h K D
      (∀ b : Finset ℤ,laurent b W.α=realValue (marker W.s A h K) W.α ↔ ∃ s∈A,b=integral (code s)) ∧
      ∀ s∈A,(∀ k≤K,(k∈code s ↔ k=s) ∧ (D+k∈code s ↔ k=s)) ∧ ∀ t∈A,(D-160*h+t∈code s ↔ s≠t) := by
  obtain ⟨W⟩ := exists_algebraic_word m N hm; refine ⟨W,?_⟩; rintro A K (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact W.selectable hm s0 s1 (by omega) (by omega)
  · exact W.selectable hm t0 t1 (by omega) (by omega)
end AlgebraicWord
end SynchronousBinary.Six.Word
