import SynchronousBinary.Shared.Correlations.QuantumClosureWordDefinitions
import SynchronousBinary.Shared.Traces.TracialWordCompactness

/-! Compactness keeps word witnesses when nonsynchronous tables approach synchrony. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open TracialWords
variable {ι : Type*}

lemma compatibleWordTable_iff (f : List ι → ℂ) (p : Table ι) : CompatibleWordTable f p ↔
    f []=1 ∧ (∀ w, f w.reverse=star (f w)) ∧
    (∀ u v i, f (u++[i,i]++v)=f (u++[i]++v)) ∧
    (∀ q : WordPolynomial ι, 0 ≤ (pairing f q q).re) ∧ (∀ w, ‖f w‖ ≤ 1) ∧
    (∀ i w, ‖f (i::w)-f (w++[i])‖ ≤ 2*Real.sqrt (p i i true false+p i i false true)) ∧
    (∀ i j a b, |p i j a b-binaryTable (fun i j => (f [i,j]).re) i j a b| ≤
      Real.sqrt (p j j true false+p j j false true)) ∧ (∀ i j a b, |p i j a b| ≤ 1) := by
  constructor
  · intro h; exact ⟨h.normalized,h.reverse,h.projection,h.positive,h.bounded,h.rotation,h.table_error,h.table_bounded⟩
  · rintro ⟨hn,hr,hp,hpos,hb,hrot,ht,htb⟩; exact ⟨hn,hr,hp,hpos,hb,hrot,ht,htb⟩

lemma compatibleWordTable_isClosed :
    IsClosed {z : (List ι → ℂ) × Table ι | CompatibleWordTable z.1 z.2} := by
  simp only [compatibleWordTable_iff,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
  apply IsClosed.inter (isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter fun q => isClosed_le continuous_const
    (Complex.continuous_re.comp ((pairing_continuous q q).comp continuous_fst)))
  apply IsClosed.inter (isClosed_iInter fun w => isClosed_le (by fun_prop) continuous_const)
  apply IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun w =>
    isClosed_le (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le
      (by cases a <;> cases b <;> simp only [binaryTable] <;> fun_prop) (by fun_prop))
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const

lemma compatibleWordTable_isCompact :
    IsCompact {z : (List ι → ℂ) × Table ι | CompatibleWordTable z.1 z.2} := by
  have hf := isCompact_pi_infinite (fun _ : List ι => isCompact_closedBall (0 : ℂ) 1)
  have hp := isCompact_pi_infinite (fun _ : ι => isCompact_pi_infinite (fun _ : ι =>
    isCompact_pi_infinite (fun _ : Bool => isCompact_pi_infinite (fun _ : Bool =>
      isCompact_closedBall (0 : ℝ) 1))))
  apply (hf.prod hp).of_isClosed_subset compatibleWordTable_isClosed
  intro z hz
  constructor
  · intro w
    simpa using hz.bounded w
  · intro i j a b
    simpa [Real.norm_eq_abs] using hz.table_bounded i j a b

lemma compatibleWordTable_exists_isClosed :
    IsClosed {p : Table ι | ∃ f, CompatibleWordTable f p} := by
  have h := (compatibleWordTable_isCompact (ι := ι)).image continuous_snd
  have he : Prod.snd '' {z : (List ι → ℂ) × Table ι | CompatibleWordTable z.1 z.2}=
      {p : Table ι | ∃ f, CompatibleWordTable f p} := by
    ext p
    constructor
    · rintro ⟨⟨f,q⟩,hf,rfl⟩; exact ⟨f,hf⟩
    · rintro ⟨f,hf⟩; exact ⟨(f,p),hf,rfl⟩
  rw [he] at h
  exact h.isClosed

theorem CompatibleWordTable.synchronous {f : List ι → ℂ} {p : Table ι}
    (h : CompatibleWordTable f p) (hs : ∀ i a b, a≠b → p i i a b=0) :
    IsTracialWordState f ∧ p=binaryTable (fun i j => (f [i,j]).re) := by
  have hr (i : ι) (w : List ι) : f (i::w)=f (w++[i]) := by
    have he := h.rotation i w
    rw [hs i true false (by decide),hs i false true (by decide)] at he
    simpa [sub_eq_zero] using he
  have hc (u v : List ι) : f (u++v)=f (v++u) := by
    induction u generalizing v with
    | nil => simp
    | cons i u ih =>
      calc
        _=f ((u++v)++[i]) := hr i (u++v)
        _=f ((v++[i])++u) := by simpa only [List.append_assoc] using ih (v++[i])
        _=_ := by simp only [List.append_assoc,List.singleton_append]
  refine ⟨⟨h.normalized,h.reverse,hc,h.projection,h.positive,h.bounded⟩,?_⟩
  funext i j a b
  have he := h.table_error i j a b
  rw [hs j true false (by decide),hs j false true (by decide)] at he
  simpa [sub_eq_zero] using he

end SynchronousBinary.QuantumCorrelations
