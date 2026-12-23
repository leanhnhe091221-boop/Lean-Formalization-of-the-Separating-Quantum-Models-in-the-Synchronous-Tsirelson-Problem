import SynchronousBinary.Eight.Compression.BinaryFractionBounds

/-! Finite strings built from 0 and 10 have no adjacent ones and never end
in one. Every reading starting inside such a string begins with 0 or 10,
even after an arbitrary continuation is attached. -/
namespace SynchronousBinary.BinaryWord

inductive Isolated : List Bool → Prop
  | nil : Isolated []
  | zero {w : List Bool} : Isolated w → Isolated (false::w)
  | oneZero {w : List Bool} : Isolated w → Isolated (true::false::w)

def NonmarkerHead (w : List Bool) : Prop :=
  (∃ t, w=false::t) ∨ (∃ t, w=true::false::t)

lemma Isolated.append {v w : List Bool} (hv : Isolated v) (hw : Isolated w) :
    Isolated (v++w) := by
  induction hv with
  | nil => exact hw
  | zero _ ih => exact .zero ih
  | oneZero _ ih => exact .oneZero ih

lemma Isolated.replicate_false (n : ℕ) : Isolated (List.replicate n false) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .zero ih

lemma Isolated.replicate_flatten {w : List Bool} (hw : Isolated w) (n : ℕ) :
    Isolated (List.replicate n w).flatten := by
  induction n with
  | zero => exact .nil
  | succ n ih => simpa only [List.replicate_succ,List.flatten_cons] using hw.append ih

lemma Isolated.flatMap {ι : Type*} (L : List ι) (f : ι → List Bool)
    (hf : ∀ i∈L, Isolated (f i)) : Isolated (L.flatMap f) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    exact (hf a (by simp)).append (ih (fun i hi => hf i (by simp [hi])))

lemma NonmarkerHead.append {v : List Bool} (hv : NonmarkerHead v) (w : List Bool) :
    NonmarkerHead (v++w) := by
  rcases hv with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact Or.inl ⟨t++w,rfl⟩
  · exact Or.inr ⟨t++w,rfl⟩

theorem Isolated.drop_append {w : List Bool} (hw : Isolated w) (i : ℕ)
    (hi : i<w.length) (t : List Bool) : NonmarkerHead (w.drop i++t) := by
  induction hw generalizing i with
  | nil => simp at hi
  | zero hw ih =>
    cases i with
    | zero => exact Or.inl ⟨_,rfl⟩
    | succ i => exact ih i (by simpa using hi)
  | oneZero hw ih =>
    cases i with
    | zero => exact Or.inr ⟨_,rfl⟩
    | succ i =>
      cases i with
      | zero => exact Or.inl ⟨_,rfl⟩
      | succ i => exact ih i (by simpa using hi)

theorem NonmarkerHead.fraction_bound {w : List Bool} (hw : NonmarkerHead w) :
    periodicFraction w≤3/4 := by
  rcases hw with ⟨t,rfl⟩|⟨t,rfl⟩
  · have hh := (periodicFraction_prefix_bounds [false] t (by simp)).2
    norm_num [prefixValue,numeral,Nat.ofDigits] at hh
    linarith
  · have hh := (periodicFraction_prefix_bounds [true,false] t (by simp)).2
    norm_num [prefixValue,numeral,Nat.ofDigits] at hh
    exact hh

end SynchronousBinary.BinaryWord
