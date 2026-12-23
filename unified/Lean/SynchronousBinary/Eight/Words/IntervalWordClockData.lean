import SynchronousBinary.Eight.Words.IntervalWordClockDefinitions
import SynchronousBinary.Eight.Words.IntervalWordCycleWeights
import SynchronousBinary.Eight.Words.BinaryWordNormalizedClock

/-! The actual normalized cyclic readings satisfy every scalar hypothesis
of clock rigidity, with the distinguished endpoint at the word's origin. -/
namespace SynchronousBinary.IntervalWord

theorem cycle_clock_data {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    let r := 1/BinaryWord.periodicFraction (word m S p R)
    let x := cycleLevel S p R
    let k := (word m S p R).length-1+1
    1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate k i)=2*x i-r*(if cycleDigit S p R i then 1 else 0)) ∧
      x (cycleOrigin S p R)=1 ∧
      Function.Injective (fun n : Fin k => (finRotate k^(n:ℕ)) (cycleOrigin S p R)) := by
  have hw : 0<(word m S p R).length :=
    lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  obtain ⟨ht,hf⟩ := word_mixed m hm S p R
  obtain ⟨hr,hr2,hx,hx1,hinj,hrec,h₀,_⟩ := BinaryWord.normalized_cyclic_scalar_data (word m S p R) hw ht hf
    (word_unique_maximum m hm S p R hS)
  let β := finCongr (cycle_length hm S p R)
  refine ⟨hr,hr2,(fun i => hx (β i)),(fun i => hx1 (β i)),?_,?_,h₀,?_⟩
  · intro i j hij
    exact β.injective (hinj hij)
  · intro i
    have hrot {a b : ℕ} (he : a=b) (j : Fin a) :
        Fin.cast he (finRotate a j)=finRotate b (Fin.cast he j) := by
      subst b
      rfl
    have h := hrec (β i)
    have hdigit : cycleDigit S p R i=(word m S p R).get (β i) :=
      List.getD_eq_get (word m S p R) false (β i)
    change BinaryWord.periodicFraction ((word m S p R).rotate
      (finRotate (word m S p R).length (Fin.cast (cycle_length hm S p R) i)).val)/_= _ at h
    rw [←hrot (cycle_length hm S p R) i] at h
    simpa only [hdigit,cycleLevel,normalizedRead,β,finCongr_apply,Fin.val_cast] using h
  · have hk : 2≤(word m S p R).length := BinaryWord.mixed_word_length _ _
      (List.mem_iff_get.mp hf) (List.mem_iff_get.mp ht)
    exact BinaryWord.rotate_orbit_injective _ (by rwa [cycle_length hm S p R]) _

end SynchronousBinary.IntervalWord
