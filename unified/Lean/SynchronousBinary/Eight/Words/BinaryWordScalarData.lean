import SynchronousBinary.Eight.Words.BinaryWordBounds
import SynchronousBinary.Eight.Clocks.ClockCycleClosure
import Mathlib.Data.Real.Basic

/-! Constructing the normalized scalar clock from a primitive mixed cyclic
binary word, rather than assuming its levels, recurrence or distinctness. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.BinaryWord
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem primitive_scalar_data (δ : I ≃ I) (e : I → Bool)
    (hcycle : ∀ i, Function.Injective (fun n : Fin (Fintype.card I) => (δ^(n:ℕ)) i))
    (hp : Primitive (Fintype.card I) δ e)
    (hzero : ∃ i, e i=false) (hone : ∃ i, e i=true) :
    ∃ (r : ℝ) (x : I → ℝ) (i₀ : I),
      r=((2^Fintype.card I-1:ℕ):ℝ)/(numeral (orbitWord (Fintype.card I) δ e i₀):ℝ) ∧
      (∀ i, x i=(numeral (orbitWord (Fintype.card I) δ e i):ℝ)/
        (numeral (orbitWord (Fintype.card I) δ e i₀):ℝ)) ∧
      1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (δ i)=2*x i-r*(if e i then 1 else 0)) ∧ x i₀=1 := by
  obtain ⟨it,hit⟩ := hone
  letI : Nonempty I := ⟨it⟩
  let C : I → ℕ := fun i => numeral (orbitWord (Fintype.card I) δ e i)
  let D : ℕ := 2^Fintype.card I-1
  have hfull (i) : Function.Surjective (fun n : Fin (Fintype.card I) => (δ^(n:ℕ)) i) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hcycle i,by simp⟩).2
  have hmem (b : Bool) (hb : ∃ j, e j=b) (i : I) : b ∈ orbitWord (Fintype.card I) δ e i := by
    obtain ⟨j,hj⟩ := hb
    obtain ⟨n,hn⟩ := hfull i j
    change (δ^(n:ℕ)) i=j at hn
    apply List.mem_ofFn.mpr
    exact ⟨n,by rw [hn,hj]⟩
  have hpos (i) : 0<C i := numeral_pos _ (hmem true ⟨it,hit⟩ i)
  have hlt (i) : C i<D := by
    simpa only [C,D,orbitWord,List.length_ofFn] using
      numeral_lt_period_denominator (orbitWord (Fintype.card I) δ e i) (hmem false hzero i)
  have hrec (i) : 2*C i=C (δ i)+(e i).toNat*D := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := I)))
    change Fintype.card I=k+1 at hk
    have hper : (δ^(k+1)) i=i := by rw [←hk]; exact ClockDynamics.full_orbit_period δ i (hcycle i)
    simpa only [C,D,hk] using orbit_numeral_recurrence k δ e i hper
  obtain ⟨i₀,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) C Finset.univ_nonempty
  have hmax' (i) : C i≤C i₀ := hmax i (Finset.mem_univ _)
  have hm : (0:ℝ)<C i₀ := by exact_mod_cast hpos i₀
  have hD : (C i₀:ℝ)<D := by exact_mod_cast hlt i₀
  have htwice : (D:ℝ)<2*(C i₀:ℝ) := by
    have hr := hrec it
    rw [hit] at hr
    simp only [Bool.toNat_true,one_mul] at hr
    have hd : D<2*C i₀ := by have := hpos (δ it); have := hmax' it; omega
    exact_mod_cast hd
  let r : ℝ := (D:ℝ)/C i₀
  let x : I → ℝ := fun i => (C i:ℝ)/C i₀
  refine ⟨r,x,i₀,rfl,(fun _ => rfl),?_,?_,?_,?_,?_,?_,?_⟩
  · exact (one_lt_div hm).mpr hD
  · exact (div_lt_iff₀ hm).mpr htwice
  · intro i
    exact div_pos (by exact_mod_cast hpos i) hm
  · intro i
    exact (div_le_one hm).mpr (by exact_mod_cast hmax' i)
  · intro i j hij
    apply primitive_numeral_injective (Fintype.card I) δ e hp
    have hc : (C i:ℝ)=(C j:ℝ) := (div_left_inj' hm.ne').mp hij
    exact_mod_cast hc
  · intro i
    have hr : 2*(C i:ℝ)=(C (δ i):ℝ)+(e i).toNat*(D:ℝ) := by exact_mod_cast hrec i
    change (C (δ i):ℝ)/C i₀=2*((C i:ℝ)/C i₀)-((D:ℝ)/C i₀)*(if e i then 1 else 0)
    field_simp [hm.ne']
    cases he : e i <;> simp [he] at hr ⊢ <;> nlinarith
  · exact div_self hm.ne'

end SynchronousBinary.BinaryWord
