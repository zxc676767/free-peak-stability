import QLMixed

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

private def ExpVal (f : ℝ → ℝ) (v : ℝ) :=
  Integrable f CX.noise ∧ (∫ e, f e ∂CX.noise) = v

private theorem ExpVal.add {f g : ℝ → ℝ} {u v : ℝ} (hf : ExpVal f u) (hg : ExpVal g v) :
    ExpVal (fun e => f e + g e) (u+v) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

private theorem ev (c : ℝ) (m p : ℕ) :
    ExpVal (fun e => c*term m p e) (c*((1/(1+(p:ℝ)/2))^(m+1)*(Nat.factorial m:ℝ))) :=
  ⟨(term_int m p).const_mul _,by rw [integral_const_mul,term_val]⟩

private theorem A_one (x : ℝ) : ExpVal (A x) 0 := by
  let b := -(1/2+2*x/3)
  have h := ((ev b 0 0).add (ev (1/2) 1 0)).add (ev x 0 1)
  convert h using 1
  · funext e
    unfold A latent term b
    ring
  norm_num [Nat.factorial,b]
  ring

private theorem A_two (x : ℝ) : ExpVal (fun e => A x e^2) (QB.V x) := by
  let b := -(1/2+2*x/3)
  have h := ((ev (b^2) 0 0).add (ev b 1 0)).add
    (((ev (2*b*x) 0 1).add (ev (1/4) 2 0)).add ((ev x 1 1).add (ev (x^2) 0 2)))
  convert h using 1
  · funext e
    unfold A latent term b
    ring
  norm_num [Nat.factorial,b,QB.V]
  ring

private theorem A_three (x : ℝ) : ExpVal (fun e => A x e^3) (third x) := by
  let b := -(1/2+2*x/3)
  have h := (((ev (b^3) 0 0).add (ev (3*b^2/2) 1 0)).add
    ((ev (3*b^2*x) 0 1).add (ev (3*b/4) 2 0))).add
    (((ev (3*b*x) 1 1).add (ev (3*b*x^2) 0 2)).add
      (((ev (1/8) 3 0).add (ev (3*x/4) 2 1)).add ((ev (3*x^2/2) 1 2).add (ev (x^3) 0 3))))
  convert h using 1
  · funext e
    unfold A latent term b
    ring
  norm_num [Nat.factorial,b,third]
  ring

theorem A_int (x : ℝ) {m : ℕ} (hm : m ≤ 3) : Integrable (fun e => (A x e)^m) CX.noise := by
  interval_cases m
  · simp
  · simpa only [pow_one] using (A_one x).1
  · exact (A_two x).1
  · exact (A_three x).1

theorem A_mean (x : ℝ) : (∫ e, A x e ∂CX.noise) = 0 := (A_one x).2
theorem A_second (x : ℝ) : (∫ e, A x e ^ 2 ∂CX.noise) = QB.V x := (A_two x).2
theorem A_third (x : ℝ) : (∫ e, A x e ^ 3 ∂CX.noise) = third x := (A_three x).2

end Planar.QL
