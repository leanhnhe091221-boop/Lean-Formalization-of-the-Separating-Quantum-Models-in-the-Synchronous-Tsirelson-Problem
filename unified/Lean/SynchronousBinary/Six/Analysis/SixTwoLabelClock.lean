import SynchronousBinary.Six.Analysis.SixArithmeticTester

/-! One fixed clock for a pair of independent label sets. The clock, the
period and four deletion readings are chosen before the coefficient model and
PVMs. All competitors of the finite real word test are classified. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Word
open Front Finset
open scoped ComplexOrder CStarAlgebra Classical

/-- The finite scalar clock code and the actual source-to-matrix six-row test.
This does not identify the operator-valued transition labels in the recovered
root corner, nor does it assume a path-to-integral comparison. -/
theorem two_pvm_clock_test (eq : qa (Fin 6)=qc (Fin 6)) (S T : Finset ℕ) (J P m N : ℕ) (i₀ : S) (j₀ : T)
    (js : ∀ i∈S,i≤J) (jt : ∀ j∈T,j≤P) (hm : 2≤m) (room : max J P<m^120) (size : 2*max S.card T.card+2≤m) :
    ∃ W : AlgebraicWord m (max N ((32*m^120)^2)),∀ (gap : ℕ) (omitted : Finset ℕ), (∃ b : ℕ,∀ v∈omitted,b ≤ v ∧ v ≤ b+W.n) →
    let D := 2*W.n; let h := m^120; let c := D+P+1; let axis := D+J+c+gap; let u := axis+D+5; let H := W.n/2+1
    let R := allowed W.s T h P D; let L := fun i=>backwardsWord axis (allowed W.s S h J D i)
    ∀ runBound : ℕ, ∃ n : ℕ, runBound<W.rounds n ∧
      let k := W.rounds n; let mask := range k\omitted; let pulse := slide (range H) u; let sched := fun i j=>eightRows (R j) (L i) pulse mask
      (∀ b : Finset ℕ,b⊆range (8*k) → (packet b W.gamma=packet (pack (sched i₀.val j₀.val)) W.gamma ↔ ∃ i∈S,∃ j∈T,b=pack (sched i j))) ∧
      (∀ i∈S,∀ j∈T,let word := pack (sched i j)
        (∀ t∈T,(8*(D+t)+7∈word ↔ j=t) ∧ (8*(D-160*h+t)+7∈word ↔ j≠t)) ∧
        ∀ s∈S,(8*(axis-(D+s))+6∈word ↔ i=s) ∧ (8*(axis-(D-160*h+s))+6∈word ↔ i≠s)) ∧
      ∀ (A : FiniteModel) (F : Resolution S (Coeff A)) (E : Resolution T (Coeff A)) (δ : ℝ),0<δ →
        W.Realized F E i₀ j₀ (fun j=>R j.val) (fun i=>L i.val) mask c u H n δ := by
  obtain ⟨W⟩ := exists_algebraic_word m (max N ((32*m^120)^2)) hm; refine ⟨W,?_⟩
  intro gap omitted short; let D := 2*W.n; let h := m^120; let c := D+P+1; let axis := D+J+c+gap; let u := axis+D+5; let H := W.n/2+1
  let R := allowed W.s T h P D; let A := allowed W.s S h J D; let L (i) := backwardsWord axis (A i)
  have LL := W.layout hm (show S.Nonempty from ⟨_,i₀.property⟩) js (Nat.lt_of_le_of_lt (le_max_left ..) room)
  have RR := W.layout hm (show T.Nonempty from ⟨_,j₀.property⟩) jt (Nat.lt_of_le_of_lt (le_max_right ..) room)
  have db : (32*h)^2≤W.n := ((le_max_right N ((32*h)^2)).trans (le_max_left ..)).trans W.degree_large.le
  have hu : 0<u := by dsimp only [u]; omega
  have ax : D+J≤axis := by dsimp only [axis]; omega
  have early (j : T) : R j.val⊆range c := fun i hi=>mem_range.mpr (Nat.lt_succ_of_le (RR.word_cap j.property hi))
  have late (i : S) : ∀ a∈L i.val,c≤a ∧ a<u := by intro a hi; obtain ⟨k,hk,rfl⟩ := mem_image.mp hi; have cap := LL.word_cap i.property hk; change c≤axis-k ∧ axis-k<u; dsimp only [axis,c,u,D] at *; omega
  have leftval (i : S) : laurent (integral (A i.val)) W.α=realValue (marker W.s S h J) W.α := (W.classify hm LL (by omega) _).mpr ⟨i.val,i.property,rfl⟩
  have lv (i : S) : packet (L i.val) W.α=packet (L i₀.val) W.α := by
    have shape (i : S) := reverse_integral axis (A i.val) (fun _ hd=>(LL.word_cap i.property hd).trans ax)
    rw [←laurent_integral,←laurent_integral,show integral (L i.val)=_ from shape i,show integral (L i₀.val)=_ from shape i₀,W.reflection_eq]
    exact (leftval i).trans (leftval i₀).symm
  have rv (j : T) : packet (R j.val) W.α=packet (R j₀.val) W.α := by
    have e (t : T) : laurent (integral (R t.val)) W.α=realValue (marker W.s T h P) W.α := (W.classify hm RR (by omega) _).mpr ⟨_,t.property,rfl⟩
    rw [←laurent_integral,←laurent_integral,e,e]
  have hb : 2*h≤H := by have hi := LL.large; dsimp only [H]; omega
  have len : H≤W.n := by have hi := LL.large; have hp := LL.pos; dsimp only [H]; omega
  have ps : ∀ i∈slide (range H) u,u≤ i ∧ i≤u+W.n := by intro i hi; obtain ⟨t,ht,rfl⟩ := mem_slide.mp hi; have := mem_range.mp ht; omega
  dsimp only; intro runBound; obtain ⟨n,nk⟩ := W.rounds_unbounded (max runBound (max (omitted.sup id) (u+H+4*h)))
  let k := W.rounds n; have enough : u+H+4*h≤k := ((le_max_right ..).trans (le_max_right ..)).trans nk.le
  have maskBound : omitted⊆range k := fun t ht=>mem_range.mpr (lt_of_le_of_lt (((le_sup (f := id) ht).trans (le_max_left ..)).trans (le_max_right ..)) nk)
  refine ⟨n,(le_max_left ..).trans_lt nk,?_,?_,?_⟩
  · intro b sub; apply W.clock_decoding hm db LL.nonempty RR.nonempty js jt room size i₀.property j₀.property axis k ax _ omitted _ maskBound b sub
    intro Z mem; rw [mem_insert,mem_singleton] at mem; rcases mem with rfl|rfl; exact ⟨u,ps⟩; exact short
  · intro i hi j hj; exact W.four_markings LL RR axis ax hi hj _ _
  · intro M F E δ δ0; exact W.packed_pvm_test eq hm M F E i₀ j₀ (fun j : T=>R j.val) (fun i : S=>L i.val) _ c u H n hu early (by dsimp only [u,axis]; omega) late (sdiff_subset) hb (by omega) enough rv lv δ δ0
end SynchronousBinary.Six.Word
