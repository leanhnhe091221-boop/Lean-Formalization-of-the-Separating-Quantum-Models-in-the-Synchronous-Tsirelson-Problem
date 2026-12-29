import SynchronousBinary.Tsirelson.GapIndependentAlgebraic
import SynchronousBinary.Tsirelson.GapIndependentSelection
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Along a parameter line through an independent point, every local
root of the characteristic polynomial is algebraic over the parameter
germs. Matrices over the function ring are evaluated both pointwise and
in the field of germs. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.Branch
open Filter Topology Matrix
set_option maxHeartbeats 900000
variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def vars (γ : ℝ → Fin m → ℝ) (i : Fin m) : G := (fun t => γ t i : ℝ → ℝ)

theorem germ_aeval (γ : ℝ → Fin m → ℝ) (p : MvPolynomial (Fin m) ℚ) :
    ((fun t => MvPolynomial.aeval (γ t) p : ℝ → ℝ) : G) =
      MvPolynomial.aeval (vars γ) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C,eq_ratCast]
    exact map_ratCast scalar c
  | add p q hp hq => simp only [map_add,← hp,← hq]; rfl
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X,← hp]; rfl

theorem rational_mem (γ : ℝ → Fin m → ℝ) (hg : ContinuousAt γ 0)
    (hi : AlgebraicIndependent ℚ (γ 0)) {a : Fin m → ℝ} {f : (Fin m → ℝ) → ℝ}
    (hf : RationalAt a f) :
    ((fun t => f (γ t) : ℝ → ℝ) : G) ∈ IntermediateField.adjoin ℚ (Set.range (vars γ)) := by
  obtain ⟨p,q,hq,he⟩ := hf.quotient
  refine (IntermediateField.mem_adjoin_range_iff ℚ (vars γ) _).mpr ⟨p,q,?_⟩
  rw [← germ_aeval,← germ_aeval]
  apply Germ.coe_eq.mpr
  have h0 : MvPolynomial.aeval (γ 0) q ≠ 0 := by
    intro h
    exact hq (by rw [algebraicIndependent_iff.mp hi _ h,map_zero])
  have ht := hg.tendsto.mono_left ultra_le
  filter_upwards [ht.eventually ((FourGraded.rational_polynomial_nonzero_open q).mem_nhds h0)]
    with t h
  exact he (γ t) h

theorem root_algebraic (K : IntermediateField ℚ G)
    (M : ℝ → Matrix ι ι ℝ) (v : ℝ → ℝ)
    (hm : ∀ i j, ((fun t => M t i j : ℝ → ℝ) : G) ∈ K)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), (M t).charpoly.eval (v t) = 0) :
    IsAlgebraic K (v : G) := by
  let A : Matrix ι ι (ℝ → ℝ) := Matrix.of fun i j t => M t i j
  let φ : (ℝ → ℝ) →+* G := Germ.coeRingHom _
  let B : Matrix ι ι K := Matrix.of fun i j => ⟨φ (A i j),hm i j⟩
  have hB : B.map (algebraMap K G) = A.map φ := rfl
  have he : φ (A.charpoly.eval v) = 0 := by
    change ((A.charpoly.eval v : ℝ → ℝ) : G) = ((fun _ : ℝ => (0 : ℝ)) : G)
    apply Germ.coe_eq.mpr
    filter_upwards [hv.filter_mono ultra_le] with t ht
    let ψ : (ℝ → ℝ) →+* ℝ := Pi.evalRingHom _ t
    change ψ (A.charpoly.eval v) = 0
    rw [← Polynomial.eval_map_apply, ← Matrix.charpoly_map]
    exact ht
  refine ⟨B.charpoly,B.charpoly_monic.ne_zero,?_⟩
  change Polynomial.aeval (φ v) B.charpoly = 0
  rw [← Polynomial.eval_map_algebraMap,← Matrix.charpoly_map,hB,Matrix.charpoly_map,
    Polynomial.eval_map_apply,he]

theorem field_rational {d : ℕ} (hd : d ≠ 0) (idx : ι → ℕ) :
    ∃ a : Fin 8 → ℝ, ∀ i j, RationalAt a (fun z => fieldK idx d (pad8 z) i j) := by
  let a : Fin 8 → ℝ := fun i => test d 0 ⟨i.val,by omega⟩
  have he : pad8 a = test d 0 := by
    funext i
    by_cases hi : i.val < 8
    · rw [pad8,dif_pos hi]
    have : i = 8 ∨ i = 9 := by omega
    rcases this with rfl|rfl <;> simp [pad8,test]
  have hq (i) : RationalAt a (fun z => pad8 z i) := by
    unfold pad8
    split
    · exact RationalAt.coord _
    · exact RationalAt.zero
  have hd' := Nat.cast_ne_zero (R := ℝ) |>.mpr hd
  exact ⟨a,RationalAt.field idx hq hd' (by rw [he]; exact test_regular hd' _)⟩

theorem along_field {d : ℕ} (hd : d ≠ 0) (idx : ι → ℕ)
    (γ : ℝ → Fin 8 → ℝ) (hg : ContinuousAt γ 0) (hi : AlgebraicIndependent ℚ (γ 0))
    (v : ℝ → ℝ)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), (fieldK idx d (pad8 (γ t))).charpoly.eval (v t) = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (vars γ))) (v : G) := by
  obtain ⟨a,ha⟩ := field_rational hd idx
  exact root_algebraic _ (fun t => fieldK idx d (pad8 (γ t))) v
    (fun i j => rational_mem γ hg hi (ha i j)) hv

end SynchronousBinary.Tsirelson.AppendixA.Branch
