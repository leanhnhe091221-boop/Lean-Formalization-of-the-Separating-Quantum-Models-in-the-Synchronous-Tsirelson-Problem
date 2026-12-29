import SynchronousBinary.Tsirelson.ArithmeticLift

/-! Ring operations preserve a common polynomial specialization of a real
number and its sampled values. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart.Lifts
open MvPolynomial
set_option maxHeartbeats 500000

variable {κ : Type*} {T : GapChart κ} {z : GapVector} {x y : ℝ}
  {f g : SampleFunction ℝ}

theorem one (T : GapChart κ) (z : GapVector) : T.Lifts z 1 (fun _ _ => 1) :=
  ⟨1,1,by simp,by simp,fun _ _ _ => by simp⟩

theorem zero (T : GapChart κ) (z : GapVector) : T.Lifts z 0 (fun _ _ => 0) :=
  ⟨1,0,by simp,by simp,fun _ _ _ => by simp⟩

private theorem at_param (T : GapChart κ) (p : LengthVector) (H : ℝ)
    (Q : GapPolynomial) :
    T.jointEval p H (rename Sum.inl Q) = (evalAt p Q : ℝ) := by
  suffices (T.jointEval p H).toRingHom.comp (rename Sum.inl).toRingHom =
      (algebraMap ℚ ℝ).comp (evalAt p) by
    exact DFunLike.congr_fun this Q
  apply MvPolynomial.ringHom_ext <;> simp [evalAt,jointEval]

theorem param (T : GapChart κ) (z : GapVector) (Q : GapPolynomial) :
    T.Lifts z (evReal (invGaps z) Q) (fun p _ => (evalAt p Q : ℝ)) := by
  refine ⟨1,rename Sum.inl Q,by simp,?_,fun p H _ => ?_⟩
  · rw [map_one,mul_one,aeval_rename]
    rfl
  · simp only [at_param,map_one,Rat.cast_one,mul_one]

private theorem both {p : LengthVector} {H : ℝ} {E F : GapPolynomial}
    (h : T.sample (E*F) p H) : T.sample E p H ∧ T.sample F p H := by
  obtain ⟨hp,hH,he,hs⟩ := h
  rw [map_mul,mul_ne_zero_iff] at he
  exact ⟨⟨hp,hH,he.1,hs⟩,⟨hp,hH,he.2,hs⟩⟩

theorem add (h : T.Lifts z x f) (k : T.Lifts z y g) :
    T.Lifts z (x+y) (fun p H => f p H + g p H) := by
  obtain ⟨Q,P,hQ,hP,h⟩ := h
  obtain ⟨W,V,hW,hV,k⟩ := k
  refine ⟨Q*W,P*rename Sum.inl W + V*rename Sum.inl Q,
    by rw [map_mul]; exact mul_ne_zero hQ hW,?_,fun p H hs => ?_⟩
  · rw [map_add,map_mul,map_mul,hP,hV,aeval_rename,aeval_rename,map_mul]
    change x * evReal (invGaps z) Q * evReal (invGaps z) W +
      y * evReal (invGaps z) W * evReal (invGaps z) Q = _
    ring
  · obtain ⟨hq,hw⟩ := both hs
    rw [map_add,map_mul,map_mul,at_param,at_param,h p H hq,k p H hw,map_mul,Rat.cast_mul]
    ring

theorem neg (h : T.Lifts z x f) : T.Lifts z (-x) (fun p H => -f p H) := by
  obtain ⟨Q,P,hQ,hP,h⟩ := h
  exact ⟨Q,-P,hQ,by rw [map_neg,hP,neg_mul],fun p H hp => by rw [map_neg,h p H hp,neg_mul]⟩

theorem sub (h : T.Lifts z x f) (k : T.Lifts z y g) :
    T.Lifts z (x-y) (fun p H => f p H - g p H) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : T.Lifts z x f) (k : T.Lifts z y g) :
    T.Lifts z (x*y) (fun p H => f p H * g p H) := by
  obtain ⟨Q,P,hQ,hP,h⟩ := h
  obtain ⟨W,V,hW,hV,k⟩ := k
  refine ⟨Q*W,P*V,by rw [map_mul]; exact mul_ne_zero hQ hW,?_,fun p H hs => ?_⟩
  · rw [map_mul,hP,hV,map_mul]
    ring
  · obtain ⟨hq,hw⟩ := both hs
    rw [map_mul,h p H hq,k p H hw,map_mul,Rat.cast_mul]
    ring

theorem pow (h : T.Lifts z x f) (n : ℕ) : T.Lifts z (x^n) (fun p H => (f p H)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one T z
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum {J : Type*} [Fintype J] {v : J → ℝ} {r : J → SampleFunction ℝ}
    (h : ∀ j, T.Lifts z (v j) (r j)) :
    T.Lifts z (∑ j, v j) (fun p H => ∑ j, r j p H) := by
  classical
  induction Finset.univ (α := J) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero T z
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

end SynchronousBinary.Tsirelson.Word.GapChart.Lifts
