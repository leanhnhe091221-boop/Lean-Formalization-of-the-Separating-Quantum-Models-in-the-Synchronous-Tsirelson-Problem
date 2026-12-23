import SynchronousBinary.Eight.Words.IntervalWordLength
import SynchronousBinary.Eight.Compression.BoundedBinaryBlocks

/-! A bounded-block decomposition of the actual word. Appending the marker
suffix to its preceding block gives a block of length at most seven. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

def markerChunks : ℕ → Bool → List (List Bool)
  | 0, first => [[true,true,false]++suffix first]
  | n+1, first => [true,true,false]::
      (List.replicate n [true,false,false]++[[true,false,false]++suffix first])

def bodyChunks (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) : List (List Bool) :=
  (S.sort (· ≤ ·)).flatMap fun l => List.replicate (repetitions (p l) l R) (period l)

def intervalChunks (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool) : List (List Bool) :=
  markerChunks R first++bodyChunks S p R

def wordChunks (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) : List (List Bool) :=
  (List.ofFn fun j : Fin m => intervalChunks S (p j) R (j.val == 0)).flatten

lemma markerChunks_flatten (R : ℕ) (first : Bool) :
    (markerChunks R first).flatten=markerPrefix R++suffix first := by
  cases R with
  | zero => simp [markerChunks,markerPrefix]
  | succ n =>
    simp [markerChunks,markerPrefix,List.replicate_succ',List.flatten_append,List.append_assoc]

lemma bodyChunks_flatten (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) :
    (bodyChunks S p R).flatten=body S p R := by
  simp [bodyChunks,body,List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def]

lemma intervalChunks_flatten (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool) :
    (intervalChunks S p R first).flatten=interval S p R first := by
  simp [intervalChunks,interval,List.flatten_append,markerChunks_flatten,bodyChunks_flatten]

lemma wordChunks_flatten (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    (wordChunks m S p R).flatten=word m S p R := by
  simp [wordChunks,word,List.flatten_flatten,List.map_ofFn,Function.comp_def,intervalChunks_flatten]

lemma markerChunks_good (R : ℕ) (first : Bool) (w : List Bool) (hw : w∈markerChunks R first) :
    (∃ a, w=true::a) ∧ w.length≤7 := by
  cases R <;> cases first <;> simp [markerChunks,suffix] at hw <;> aesop

lemma bodyChunks_good (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) (w : List Bool) (hw : w∈bodyChunks S p R) :
    (∃ a, w=true::a) ∧ w.length≤7+S.sup id := by
  obtain ⟨l,hl,hw⟩ := List.mem_flatMap.mp hw
  have hls : l∈S := by simpa using hl
  have he : w=period l := List.eq_of_mem_replicate hw
  subst w
  refine ⟨⟨List.replicate (l-1) false,rfl⟩,?_⟩
  rw [period_length l (hS l hls)]
  have hh : l≤S.sup id := Finset.le_sup (f:=id) hls
  omega

lemma intervalChunks_good (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool)
    (hS : ∀ l∈S, 0<l) (w : List Bool) (hw : w∈intervalChunks S p R first) :
    (∃ a, w=true::a) ∧ w.length≤7+S.sup id := by
  rcases List.mem_append.mp hw with hm|hb
  · obtain ⟨hhead,hlen⟩ := markerChunks_good R first w hm
    exact ⟨hhead,by omega⟩
  · exact bodyChunks_good S p R hS w hb

theorem wordChunks_good (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) (w : List Bool) (hw : w∈wordChunks m S p R) :
    (∃ a, w=true::a) ∧ w.length≤7+S.sup id := by
  obtain ⟨L,hL,hw⟩ := List.mem_flatten.mp hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hL
  exact intervalChunks_good S (p j) R _ hS w hw

end SynchronousBinary.IntervalWord
