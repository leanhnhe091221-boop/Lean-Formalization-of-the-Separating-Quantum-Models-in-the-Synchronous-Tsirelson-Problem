import SynchronousBinary.Tsirelson.ArithmeticChart
import SynchronousBinary.Tsirelson.WordLine
/-! Passing from selected arithmetic lines to the second scores of Section 10. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open ScalarTrace
variable {κ : Type*} [Fintype κ]

/-- Conclusion of the first two reductions, before either ratio estimate is used.
The pure-power condition includes the unused gaps. -/
def SecondRule (T : GapChart κ) : Prop :=
  ∀ y ∈ T.U, ∀ (p : LengthVector) (H : ℝ), 0 < H → (∀ i, 3 ≤ p i) →
    Pairwise (fun i j => Nat.Coprime (p i) (p j)) → Function.Injective p →
    (∀ i, y i = H / p i) →
    (∀ w : List (Fin 8 ⊕ κ), Word.cost (Sum.elim y (T.unused y)) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i)) →
      ∃ (a : Fin 7 → ℝ) (E : Option (Fin 5) → Option (Fin 5) → ℝ),
        (∀ i, E i i = 0) ∧ SecondTransfer FaceModel
          (fun i : Fin 7 => squareCoefficients p (T.M y) (T.R y) i.castSucc)
          a (d (T.R y)) (z (T.R y)) E

omit [Fintype κ] in
theorem SecondRule.data {T : GapChart κ} (hr : SecondRule T)
    (hs : ∀ y ∈ T.U, ∀ i j, T.R y i j = T.R y j i)
    {y : GapVector} (hy : y ∈ T.U) {n k : ℕ} (hn : 3 ≤ n)
    {p : LengthVector} {H K : ℝ} (he : ∀ i, y i = H / p i)
    (hc : Selected k n K H p (T.unused y) (squareCoefficients p (T.M y) (T.R y))) :
    Word.Force.SecondData k n K (T.R y) := by
  have hw : ∀ w : List (Fin 8 ⊕ κ), Word.cost (Sum.elim y (T.unused y)) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i) := by
    have hf : y = (fun i => H / p i) := funext he
    simpa only [hf] using hc.powers
  obtain ⟨a,E,hE,hT⟩ := hr y hy p H hc.threshold
    (fun i => hn.trans (hc.long i)) hc.coprime hc.distinct he hw
  refine ⟨fun i => squareCoefficients p (T.M y) (T.R y) i.castSucc,
    a, E, hs y hy, hc.signs.1, ?_, hc.second, hc.first, hE, hT⟩
  intro i hi
  apply hc.signs.2
  · exact fun h => hi (Fin.ext (congrArg (@Fin.val 8) h))
  · exact Fin.castSucc_ne_last i

/-- Proposition 9.2 supplies the same arithmetic subsequence for both ratios.
The chart is used only through continuity at the target and the two reductions. -/
theorem lines_of_chart {T : GapChart κ} (hr : SecondRule T)
    (hs : ∀ y ∈ T.U, ∀ i j, T.R y i j = T.R y j i)
    (a : LengthVector) (ha : ∀ i, a i ≡ 1 [MOD 210])
    (P : MvPolynomial (Fin 8) ℤ) (hP : P ≠ 0) (hp : T.Specializes a P)
    {x : GapVector} (hx : x ∈ T.U) : Word.Force.Lines (T.R x) := by
  refine ⟨hs x hx, ?_⟩
  intro ε hε
  let V : Set GapVector := {y | ∀ i j, |T.R y i j - T.R x i j| ≤ ε}
  have hV : V ∈ 𝓝 x := by
    have hc := (T.rcont.continuousAt (T.isOpen.mem_nhds hx)).tendsto
    change ∀ᶠ y in 𝓝 x, ∀ i j, |T.R y i j - T.R x i j| ≤ ε
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc i) j
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with y hy
    exact (Real.dist_eq _ _ ▸ hy : |T.R y i j - T.R x i j| < ε).le
  obtain ⟨d,c,k,K,_,_,_,_,hf⟩ := T.dense_selection a ha P hP hp hx V hV
  refine ⟨k,K,?_⟩
  apply (hf.and_eventually (eventually_ge_atTop 3)).mono
  rintro n ⟨⟨⟨hy,hv⟩,hc⟩,hn⟩
  refine ⟨T.R (lineGaps a d c n), hv, ?_⟩
  exact hr.data (p := lengths a d n) (H := n * c) hs hy hn (fun _ => rfl) hc

/-- Arbitrary approximation by charts suffices at a nongeneric parameter. -/
lemma lines_of_frequent {α : Type*} {l : Filter α} {R : α → Table} {S : Table}
    (hh : ∃ᶠ x in l, Word.Force.Lines (R x)) (ht : Tendsto R l (𝓝 S)) :
    Word.Force.Lines S := by
  have h (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j
  constructor
  · intro i j
    exact tendsto_nhds_unique_of_frequently_eq (h i j) (h j i) (hh.mono fun _ hx => hx.1 i j)
  intro ε hε
  have he : ∀ᶠ x in l, ∀ i j, |R x i j - S i j| < ε/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h i j) (ε/2) (by positivity)
  obtain ⟨x,hx,hy⟩ := (hh.and_eventually he).exists
  obtain ⟨k,K,hk⟩ := hx.2 (ε/2) (by positivity)
  refine ⟨k,K,hk.mono ?_⟩
  rintro n ⟨T,hT,hd⟩
  refine ⟨T,fun i j => ?_,hd⟩
  exact (abs_sub_le _ (R x i j) _).trans (by linarith only [hy i j, hT i j])

end Physical
end SynchronousBinary.Tsirelson.Threshold
