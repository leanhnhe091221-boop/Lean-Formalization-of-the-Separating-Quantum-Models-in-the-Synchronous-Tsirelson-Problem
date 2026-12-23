import SynchronousBinary.Shared.Traces.TracialWordPairing

/-! Prefixing a letter acts as a symmetric contraction on the pre-Hilbert
space. Idempotence holds modulo zero-norm vectors, as required for GNS. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

@[simp] theorem pairing_zero_left (f : List ι → ℂ) (p : WordPolynomial ι) :
    pairing f 0 p=0 := by simp [pairing]
@[simp] theorem pairing_zero_right (f : List ι → ℂ) (p : WordPolynomial ι) :
    pairing f p 0=0 := by simp [pairing]

theorem pairing_add_right (f : List ι → ℂ) (p q r : WordPolynomial ι) :
    pairing f p (q+r)=pairing f p q+pairing f p r := by
  unfold pairing
  have h (u : List ι) (a : ℂ) :
      (q+r).sum (fun v b => star a*b*f (u.reverse++v)) =
      q.sum (fun v b => star a*b*f (u.reverse++v)) +
      r.sum (fun v b => star a*b*f (u.reverse++v)) := by
    apply Finsupp.sum_add_index'
    · intro v; simp
    · intro v b c; simp [mul_add,add_mul]
  simp only [h,Finsupp.sum_add]

theorem pairing_single_single (f : List ι → ℂ) (u v : List ι) (a b : ℂ) :
    pairing f (Finsupp.single u a) (Finsupp.single v b)=star a*b*f (u.reverse++v) := by
  simp [pairing,Finsupp.sum_single_index]

def prefixLinear (i : ι) : WordPolynomial ι →ₗ[ℂ] WordPolynomial ι :=
  Finsupp.lmapDomain ℂ ℂ (List.cons i)

@[simp] theorem prefix_single (i : ι) (u : List ι) (a : ℂ) :
    prefixLinear i (Finsupp.single u a)=Finsupp.single (i::u) a := by
  simp [prefixLinear]

theorem pairing_prefix (f : List ι → ℂ) (i : ι) (p q : WordPolynomial ι) :
    pairing f (prefixLinear i p) q=pairing f p (prefixLinear i q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => simp only [map_add,pairing_add_left,hp,hr]
  | single u a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q r hq hr => simp only [map_add,pairing_add_right,hq,hr]
    | single v b =>
      simp [pairing_single_single,List.reverse_cons,List.append_assoc]

theorem pairing_prefix_twice (f : List ι → ℂ) (hf : IsTracialWordState f)
    (i : ι) (p q : WordPolynomial ι) :
    pairing f (prefixLinear i (prefixLinear i p)) q=pairing f (prefixLinear i p) q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => simp only [map_add,pairing_add_left,hp,hr]
  | single u a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q r hq hr => simp only [pairing_add_right,hq,hr]
    | single v b =>
      simp only [prefix_single,pairing_single_single,List.reverse_cons]
      have h := hf.projection u.reverse v i
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun z => star a*b*z) h

def prefixPre (f : List ι → ℂ) (hf : IsTracialWordState f) (i : ι) :
    PreHilbert f hf →ₗ[ℂ] PreHilbert f hf := prefixLinear i

theorem prefixPre_norm_le (f : List ι → ℂ) (hf : IsTracialWordState f)
    (i : ι) (p : PreHilbert f hf) : ‖prefixPre f hf i p‖ ≤ ‖p‖ := by
  have he : pairing f (prefixLinear i p) (prefixLinear i p)=pairing f p (prefixLinear i p) := by
    rw [← pairing_prefix, pairing_prefix_twice f hf, pairing_prefix]
  have h := re_inner_le_norm (𝕜 := ℂ) p (prefixPre f hf i p)
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (prefixPre f hf i p)
  change ‖prefixPre f hf i p‖^2=(pairing f (prefixLinear i p) (prefixLinear i p)).re at hn
  change (pairing f p (prefixLinear i p)).re ≤ ‖p‖*‖prefixPre f hf i p‖ at h
  rw [he] at hn
  nlinarith [norm_nonneg p,norm_nonneg (prefixPre f hf i p)]

def prefixContinuous (f : List ι → ℂ) (hf : IsTracialWordState f) (i : ι) :
    PreHilbert f hf →L[ℂ] PreHilbert f hf :=
  (prefixPre f hf i).mkContinuous 1 (by intro p; simpa using prefixPre_norm_le f hf i p)

end SynchronousBinary.TracialWords
