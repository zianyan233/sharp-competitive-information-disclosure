import Disclosure.Lower

/-!
A one-parameter sharpness test. The lower sequence takes L=1/n.
This file concerns only scalar parameters, not existence of signaling kernels.
It does not postulate an asymptotic expansion, convergence rate or limit.
-/
noncomputable section
namespace Disclosure

theorem append_trial {s x p : ℝ} (hx : s-s^2/2 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (s+p)-(s+p)^2/2 ≤ 1-(1-x)*(1-p) := by
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp1),
    sq_nonneg p, mul_nonneg hp (sq_nonneg s)]

theorem repeated_trial {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (n:ℝ)*p-((n:ℝ)*p)^2/2 ≤ 1-(1-p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (1-p) n]
    linarith only [append_trial ih hp hp1]

theorem power_tangent {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) :
    ((j:ℝ)+1)*(t^j-t^(j+1)) ≤ 1-t^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_left ih ht
    have hn : t^(j+1) ≤ 1 := by simpa using pow_compare ht ht1 (j+1)
    have h' := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hn)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h h' ⊢
    linarith only [h,h']

/-- Parameters of the market with n regular senders, a base and a floor.
The conditions are finite identities and ranges of probabilities, not
area, welfare-ratio or equilibrium inequalities. -/
structure Family (n : ℕ) (r : ℝ) where
  t : ℝ
  A : ℝ
  L : ℝ
  ell : ℝ
  b : ℝ
  p : ℝ
  f : ℝ
  W : ℝ
  root : ∃ j : ℕ, n = j+1 ∧ r = t^j ∧ A = t^(j+1)
  t0 : 0 ≤ t
  t1 : t ≤ 1
  A1 : A < 1
  L0 : 0 < L
  unitL : (n:ℝ)*L = 1
  ell0 : 0 ≤ ell
  shift : (1-A)*ell = L*(r-A)
  b0 : 0 ≤ b
  b1 : b ≤ 1
  base : b*(1-ell) = L*r-ell
  p0 : 0 ≤ p
  p1 : p ≤ 1
  regular : (n:ℝ)*p = L*(1-A)
  f0 : 0 ≤ f
  f1 : f ≤ 1
  floorMean : 2*f = 2*L*r-L*(L*r-ell)
  welfare : (2*(n:ℝ)-1)*W = L*((n:ℝ)+((n:ℝ)-1)*r*A)

namespace Family
variable {n : ℕ} {r : ℝ} (X : Family n r)

def total := (n:ℝ)*X.p+X.b+X.f
def best := 1-(1-X.b)*(1-X.p)^n*(1-X.f)

theorem ranges : 0 ≤ X.A ∧ X.A ≤ r ∧ r ≤ 1 := by
  obtain ⟨j,_,hr,ha⟩ := X.root
  have ht : X.t^(j+1) ≤ X.t^j := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left X.t1 (pow_nonneg X.t0 j)
  have hu : X.t^j ≤ 1 := by simpa using pow_compare X.t0 X.t1 j
  exact ⟨(pow_nonneg X.t0 (j+1)).trans_eq ha.symm,
    ha.le.trans (ht.trans_eq hr.symm),hr.le.trans hu⟩

theorem small_shift : X.ell ≤ X.L^2 := by
  have ht : (n:ℝ)*(r-X.A) ≤ 1-X.A := by
    obtain ⟨j,hn,hr,ha⟩ := X.root
    have hp := power_tangent X.t0 X.t1 j
    rw [← hr,← ha] at hp
    have hnc : (n:ℝ) = (j:ℝ)+1 := by exact_mod_cast hn
    rw [hnc]
    exact hp
  have h : (n:ℝ)*X.ell ≤ X.L := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr X.A1)
    have he := congrArg (fun a : ℝ => (n:ℝ)*a) X.shift
    change (n:ℝ)*((1-X.A)*X.ell) = (n:ℝ)*(X.L*(r-X.A)) at he
    linarith only [he,mul_le_mul_of_nonneg_left ht X.L0.le]
  calc
    X.ell = X.L*((n:ℝ)*X.ell) := by
      rw [← mul_assoc,mul_comm X.L (n:ℝ),X.unitL,one_mul]
    _ ≤ X.L*X.L := mul_le_mul_of_nonneg_left h X.L0.le
    _ = X.L^2 := by ring

theorem low_mass :
    X.L*(1+r)-3*X.L^2/2 ≤ X.total := by
  have hA := X.A1.le
  have hc := mul_le_mul_of_nonneg_left X.ranges.2.2 X.L0.le
  have hs : X.L*r-X.ell ≤ X.L := by linarith only [hc,X.ell0]
  unfold total
  linarith only [X.regular,X.base,X.floorMean,X.shift,X.small_shift,
    mul_nonneg X.b0 X.ell0,mul_le_mul_of_nonneg_right hA X.ell0,
    mul_le_mul_of_nonneg_left hs X.L0.le]

theorem high_mass (hn : 1 ≤ (n:ℝ)) : X.total ≤ 3*X.L := by
  have hl : X.L ≤ 1 := by
    linarith only [X.unitL,mul_le_mul_of_nonneg_right hn X.L0.le]
  have he : X.ell ≤ 1 := by
    linarith only [X.small_shift,mul_le_mul_of_nonneg_left hl X.L0.le,hl]
  have hc : 0 ≤ X.L*r-X.ell := by
    rw [← X.base]
    exact mul_nonneg X.b0 (sub_nonneg.mpr he)
  unfold total
  linarith only [X.regular,X.base,X.floorMean,
    mul_le_mul_of_nonneg_right X.b1 X.ell0,
    mul_le_mul_of_nonneg_left X.ranges.2.2 X.L0.le,
    mul_nonneg X.L0.le X.ranges.1,mul_nonneg X.L0.le hc]

theorem lower (hn : 1 ≤ (n:ℝ)) : X.L*(1+r-6*X.L) ≤ X.best := by
  have h : X.total-X.total^2/2 ≤ X.best := by
    have hh := append_trial (append_trial (repeated_trial X.p0 X.p1 n)
      X.b0 X.b1) X.f0 X.f1
    unfold total best
    linarith only [hh]
  have hm : 0 ≤ X.total := by
    unfold total
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n) X.p0) X.b0) X.f0
  have hs := mul_self_le_mul_self hm (X.high_mass hn)
  linarith only [X.low_mass,h,hs]

theorem upper (hn : 1 ≤ (n:ℝ)) : 2*X.W ≤ X.L*(1+r^2+X.L) := by
  have hr := X.ranges.1.trans X.ranges.2.1
  have hd : 0 < 2*(n:ℝ)-1 := by linarith
  have hl : X.L ≤ 1 := by
    linarith only [X.unitL,mul_le_mul_of_nonneg_right hn X.L0.le]
  have h0 : 0 ≤ (2*(n:ℝ)-1)*X.L-1+r^2 := by
    linarith only [hl,X.unitL,sq_nonneg r]
  have h1 := mul_le_mul_of_nonneg_left X.ranges.2.1
    (mul_nonneg (mul_nonneg X.L0.le (sub_nonneg.mpr hn)) hr)
  apply le_of_mul_le_mul_left _ hd
  linarith only [X.welfare,h1,mul_nonneg X.L0.le h0]

end Family

/-- No assumption of an attained worst case. A single scalar certificate
below factor C for each requested size floor already forces the limiting inequality. -/
theorem necessary_ratio {C r : ℝ} (hC : 0 ≤ C)
    (supply : ∀ z : ℝ, ∃ n : ℕ, 1 < (n:ℝ) ∧ z < (n:ℝ) ∧
      ∃ X : Family n r, X.best ≤ C*X.W) :
    2*(1+r)/(1+r^2) ≤ C := by
  apply (div_le_iff₀ (show 0 < 1+r^2 by linarith only [sq_nonneg r])).2
  by_contra hneg
  let D := 2*(1+r)-C*(1+r^2)
  have hd : 0 < D := sub_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨n,hn1,hn,X,hX⟩ := supply ((12+C)/D)
  have hnD := (div_lt_iff₀ hd).mp hn
  have h1 : 2*(1+r-6*X.L) ≤ C*(1+r^2+X.L) := by
    apply le_of_mul_le_mul_left _ X.L0
    linarith only [X.lower hn1.le,hX,mul_le_mul_of_nonneg_left (X.upper hn1.le) hC]
  have h2 : D ≤ X.L*(12+C) := by
    dsimp [D]
    linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)
  rw [← mul_assoc,X.unitL,one_mul] at h3
  exact (not_le_of_gt hnD) h3

theorem necessary_sharp {C : ℝ} (hC : 0 ≤ C)
    (supply : ∀ z : ℝ, ∃ n : ℕ, 1 < (n:ℝ) ∧ z < (n:ℝ) ∧
      ∃ X : Family n (Real.sqrt 2-1), X.best ≤ C*X.W) :
    1+Real.sqrt 2 ≤ C :=
  optimal_ratio.symm.le.trans (necessary_ratio hC supply)

end Disclosure
