import LJOscillation
import LJCover
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
variable {J K U V : Space n → ℝ} {δ : ℝ}

structure Pair (S : Base n) (F J G K U V : Space n → ℝ) : Prop where
  top : Covers S F G U
  bot : Covers S J K V
  cup : ConcaveOn ℝ S.carrier U
  clo : ConcaveOn ℝ S.carrier V
  width : ∀ x ∈ S.carrier, 0 ≤ U x+V x
  f : IntegrableOn F S.carrier
  j : IntegrableOn J S.carrier
  g : IntegrableOn G S.carrier
  k : IntegrableOn K S.carrier
  u : IntegrableOn U S.carrier
  v : IntegrableOn V S.carrier
  a : (∫ x in S.carrier, F x+J x) = 1
  b : (∫ x in S.carrier, G x+K x) = 1

variable (h : Pair S F J G K U V)
include h

theorem Pair.rev : Pair S J F K G V U :=
  ⟨h.bot,h.top,h.clo,h.cup,fun x hx => (h.width x hx).trans_eq (add_comm _ _),
    h.j,h.f,h.k,h.g,h.v,h.u,by simp_rw [add_comm (J _)]; exact h.a,
    by simp_rw [add_comm (K _)]; exact h.b⟩

theorem Pair.integral_loss :
    IntegrableOn (loss F J G K U V) S.carrier ∧
    (∫ x in S.carrier, loss F J G K U V x) = (∫ x in S.carrier, U x+V x)-1 := by
  have ha : IntegrableOn (fun x => F x+J x) S.carrier := h.f.add h.j
  have hb : IntegrableOn (fun x => G x+K x) S.carrier := h.g.add h.k
  have hc : IntegrableOn (fun x => U x+V x) S.carrier := h.u.add h.v
  have hd : IntegrableOn (fun x => 1/2*(F x+J x)+1/2*(G x+K x)) S.carrier := (ha.integrable.const_mul (1/2)).add (hb.integrable.const_mul (1/2))
  refine ⟨hc.integrable.sub hd,?_⟩
  unfold loss
  rw [integral_sub hc hd,integral_add (ha.integrable.const_mul _) (hb.integrable.const_mul _),
    integral_const_mul,integral_const_mul,h.a,h.b]
  ring

theorem Pair.center :
    mean S (fun x => J x-K x) = -mean S (fun x => F x-G x) := by
  have ha := h.a
  have hb := h.b
  rw [integral_add h.f h.j] at ha
  rw [integral_add h.g h.k] at hb
  apply mul_left_cancel₀ S.pos.ne'
  unfold mean
  rw [mul_neg,normalized,normalized,integral_sub h.j h.k,integral_sub h.f h.g]
  linarith only [ha,hb]

theorem Pair.one (hδ : 0 < δ) (hs : δ ≤ 1/16)
    (hv : (∫ x in S.carrier, U x+V x) ≤ 1+δ) :
    (∫ x in S.carrier, |F x-G x - mean S (fun y => F y-G y)|) ≤ 800*2^n * Real.sqrt δ := by
  refine (h.top.control h.bot h.cup h.clo).oscillation
    (h.f.sub h.g) h.integral_loss.1 (h.u.add h.v) h.width hδ hs (by linarith) ?_
  rw [h.integral_loss.2]
  linarith only [hv,hδ]

end Planar.LJ
