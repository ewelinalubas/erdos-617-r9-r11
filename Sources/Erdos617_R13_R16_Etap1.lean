import Lean

namespace EG617

/-- Finite symmetric formulation of the balanced-coloring conjecture. -/
def P (r : Nat) : Prop :=
  ∀ c : Fin (r*r+1) → Fin (r*r+1) → Fin r,
  (∀ x y, c x y = c y x) →
  ∃ (s : Fin (r+1) → Fin (r*r+1)) (i : Fin r),
    (∀ x y, s x = s y → x = y) ∧
    ∀ x y, x ≠ y → c (s x) (s y) ≠ i

/-- Every injective (r+1)-tuple sees every color. -/
def Balanced (r : Nat) (c : Fin (r*r+1) → Fin (r*r+1) → Fin r) : Prop :=
  ∀ s : Fin (r+1) → Fin (r*r+1),
    (∀ x y, s x = s y → x = y) →
    ∀ i : Fin r, ∃ x y, x ≠ y ∧ c (s x) (s y) = i

theorem iff_no_balanced (r : Nat) :
    P r ↔ ∀ c : Fin (r*r+1) → Fin (r*r+1) → Fin r,
      (∀ x y, c x y = c y x) → ¬ Balanced r c := by
  constructor
  · intro h c hs hb
    obtain ⟨s, i, hinj, hmiss⟩ := h c hs
    obtain ⟨x, y, hxy, hc⟩ := hb s hinj i
    exact hmiss x y hxy hc
  · intro h c hs
    by_cases hw : ∃ (s : Fin (r+1) → Fin (r*r+1)) (i : Fin r),
      (∀ x y, s x = s y → x = y) ∧
      ∀ x y, x ≠ y → c (s x) (s y) ≠ i
    · exact hw
    · exact False.elim (h c hs (by
        intro s hinj i
        by_cases he : ∃ x y, x ≠ y ∧ c (s x) (s y) = i
        · exact he
        · exact False.elim (hw ⟨s, i, hinj, fun x y hxy hc =>
            he ⟨x, y, hxy, hc⟩⟩)))

def potential (r n b e : Int) : Int := 2*e - (2*r-1)*n + r*r*b

/-- Algebraic part of the closed-neighborhood deletion identity. -/
theorem potential_delete (r n b e e' t A : Int)
    (h : 2*(e-e') = (r+t)*(r+t-1) + 2*A) :
    potential r n b e =
      t*t + 2*A + potential r (n-(r+t)) (b-1) e' := by
  simp only [potential]
  grind

/-- Algebraic part of the degree bound, given the handshaking identity. -/
theorem potential_degree (r b d e t E : Int)
    (h : 2*e = (r*b-d)*(r-1+t)+E) :
    potential r (r*b-d) b e = r*d + (r*b-d)*t + E := by
  simp only [potential]
  grind

namespace R13

def cost (d t : Int) : Int :=
  if t < 0 then t*t else if t = 0 then 24-2*d else 41-4*d

def degreeBound (b : Nat) (d t : Int) : Int := 13*d+(13*Int.ofNat b-d)*t

/-- Arithmetic consequences of manuscript 37 §3. These are not a graph
    definition. The graph-to-arithmetic transfer still needs a Lean proof. -/
inductive Residual : Nat → Int → Int → Prop
  | base {b : Nat} {d p : Int} :
      (b ≤ 1 ∨ 3 ≤ d) → ¬(b = 1 ∧ d = 0) →
      0 ≤ p → p % 2 = d % 2 → Residual b d p
  | high {b : Nat} {d p : Int} :
      2 ≤ b → d ≤ 2 → ¬(b = 2 ∧ d = 0) →
      degreeBound b d 2 ≤ p → p % 2 = d % 2 → Residual b d p
  | low {b : Nat} {d p t q : Int} :
      1 ≤ b → d ≤ 2 → ¬(b+1 = 2 ∧ d = 0) →
      -d ≤ t → t ≤ 1 → degreeBound (b+1) d t ≤ p →
      cost d t + q ≤ p → p % 2 = d % 2 →
      Residual b (d+t) q → Residual (b+1) d p

def cap (d P : Int) : Int := P-(P-d)%2

theorem le_cap {p d P : Int} (h : p ≤ P) (hp : p % 2 = d % 2) :
    p ≤ cap d P := by unfold cap; omega

def fits : Nat → Int → Int → Bool
  | b, d, P =>
    if (b = 1 ∨ b = 2) ∧ d = 0 then false
    else if b ≤ 1 ∨ 3 ≤ d then decide (0 ≤ cap d P)
    else match b with
    | 0 => false
    | b+1 =>
      let C := cap d P
      decide (degreeBound (b+1) d 2 ≤ C) ||
        ([-2,-1,0,1] : List Int).any (fun t =>
          decide (-d ≤ t ∧ degreeBound (b+1) d t ≤ C) &&
            fits b (d+t) (C-cost d t))

theorem sound {b : Nat} {d p : Int} (h : Residual b d p) :
    ∀ {P : Int}, p ≤ P → fits b d P = true := by
  induction h with
  | @base b d p hb hi hn hm =>
    intro P hP
    have hc := le_cap hP hm
    have hex : ¬((b = 1 ∨ b = 2) ∧ d = 0) := by omega
    rw [fits.eq_def]
    simp [hex, hb, show 0 ≤ cap d P by omega]
  | @high b d p hb hd hi hl hm =>
    intro P hP
    have hc := le_cap hP hm
    have hex : ¬((b = 1 ∨ b = 2) ∧ d = 0) := by omega
    have hbase : ¬(b ≤ 1 ∨ 3 ≤ d) := by omega
    have hC : degreeBound b d 2 ≤ cap d P := by omega
    cases b with
    | zero => omega
    | succ b =>
      rw [fits.eq_def]
      simp only [hex, hbase, ite_false, hC, decide_true, Bool.true_or]
  | @low b d p t q hb hd hi ht ht' hdeg hcost hmod _ ih =>
    intro P hP
    have hc := le_cap hP hmod
    have hex : ¬((b+1 = 1 ∨ b+1 = 2) ∧ d = 0) := by omega
    have hbase : ¬(b+1 ≤ 1 ∨ 3 ≤ d) := by omega
    have hl : degreeBound (b+1) d t ≤ cap d P := by omega
    have hq : q ≤ cap d P - cost d t := by omega
    have hchild := ih hq
    have hts : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rw [fits.eq_def]
    simp only [hex, hbase, ite_false, Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨t, ?_, by simp [ht, hl, hchild]⟩
    simpa using hts

theorem large_cores_excluded (b : Nat) (p : Int)
    (hb : 7 ≤ b) (hb' : b ≤ 12) (hp : p ≤ 157) : ¬ Residual b (-1) p := by
  intro h
  have hc := sound h hp
  have cases : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
  rcases cases with h7|h8|h9|h10|h11|h12 <;> subst b <;> contradiction

theorem core66_lower (p : Int) (h : Residual 5 (-1) p) : 119 ≤ p := by
  by_cases hp : 119 ≤ p
  · exact hp
  · have hc := sound h (show p ≤ 118 by omega)
    contradiction

theorem core79_lower (p : Int) (h : Residual 6 (-1) p) : 145 ≤ p := by
  by_cases hp : 145 ≤ p
  · exact hp
  · have hc := sound h (show p ≤ 144 by omega)
    contradiction

/-- Arithmetic transfer from an arbitrary residual system. Its two local
    rules are precisely the missing combinatorial inputs of manuscript 37 §3. -/
theorem of_residual_system (G : Nat → Int → Int → Prop)
    (base : ∀ b d p, G b d p → (b ≤ 1 ∨ 3 ≤ d) →
      ¬(b = 1 ∧ d = 0) ∧ 0 ≤ p ∧ p % 2 = d % 2)
    (step : ∀ b d p, G (b+1) d p → 1 ≤ b → d ≤ 2 →
      ¬(b+1 = 2 ∧ d = 0) ∧ p % 2 = d % 2 ∧
        (degreeBound (b+1) d 2 ≤ p ∨
          ∃ t q, -d ≤ t ∧ t ≤ 1 ∧ degreeBound (b+1) d t ≤ p ∧
            cost d t + q ≤ p ∧ G b (d+t) q)) :
    ∀ b d p, G b d p → Residual b d p := by
  intro b
  induction b with
  | zero =>
    intro d p h
    obtain ⟨he, hn, hm⟩ := base 0 d p h (Or.inl (by decide))
    exact Residual.base (Or.inl (by decide)) he hn hm
  | succ b ih =>
    intro d p h
    by_cases hbase : b+1 ≤ 1 ∨ 3 ≤ d
    · obtain ⟨he, hn, hm⟩ := base (b+1) d p h hbase
      exact Residual.base hbase he hn hm
    · have h1 : 1 ≤ b := by omega
      have h2 : d ≤ 2 := by omega
      obtain ⟨he, hm, hh | ⟨t, q, ht, ht', hd, hcost, hg⟩⟩ := step b d p h h1 h2
      · exact Residual.high (by omega) h2 he hh hm
      · exact Residual.low h1 h2 he ht ht' hd hcost hm (ih _ _ hg)

/-- Replay the entire numerical column of §3.1, not just its three uses. -/
theorem replay_table :
    ([(2,1,23),(2,2,2),(3,0,64),(3,1,45),(3,2,24),
      (4,0,86),(4,1,65),(4,2,44),(5,0,106),(5,1,81),(6,0,122),
      (5,-1,119),(6,-1,145),(7,-1,167)] : List (Nat × Int × Int)).all
    (fun (b,d,L) => !fits b d (L-1) && fits b d L) = true := by decide

end R13

namespace R14

theorem no_terminal_centres (k A : Int) (hk : 6 ≤ k ∧ k ≤ 16)
    (hu : A ≤ 35)
    (small : k ≤ 12 → 40 ≤ A)
    (large : 15 ≤ k → 37 ≤ A)
    (refined : (k = 13 ∨ k = 14) → 36 ≤ A) : False := by
  by_cases h : k ≤ 12
  · have := small h; omega
  by_cases h' : 15 ≤ k
  · have := large h'; omega
  have := refined (by omega)
  omega

end R14

namespace R15

theorem no_terminal_centres (k A : Int) (hk : 6 ≤ k ∧ k ≤ 17)
    (hu : A ≤ 38)
    (small : k ≤ 13 → 44 ≤ A)
    (large : 16 ≤ k → 40 ≤ A)
    (refined : (k = 14 ∨ k = 15) → 39 ≤ A) : False := by
  by_cases h : k ≤ 13
  · have := small h; omega
  by_cases h' : 16 ≤ k
  · have := large h'; omega
  have := refined (by omega)
  omega

theorem no_degree15 (phi cost child : Int)
    (h : phi = cost+child) (hu : phi ≤ 211) (hc : 53 ≤ cost)
    (hl : 160 ≤ child) : False := by omega

end R15

namespace R16

/-- The arithmetic in 73 (1). All variables are integers: no rational rounding. -/
theorem ledger (phi e delta S D : Int)
    (hphi : phi = 2*e-1471)
    (hD : D = 771-e+105+15*(delta-14)+S) :
    2*D = 2*(50+15*(delta-16)+S)+241-phi := by omega

theorem no_degree16 (phi S f D : Int)
    (hphi : 229 ≤ phi) (hS : S ≤ 10) (hf : f ≤ 8)
    (hl : 105-3*f-f/2 ≤ D)
    (he : 2*D = 2*(50+S)+241-phi) : False := by omega

/-- §3: the reciprocal estimate, proved with integer linear certificates.
    Seven ranges for the smaller missing-neighbor count suffice. -/
theorem reciprocal_ordered (lx ly kx ky S : Int)
    (hx : 3 ≤ lx) (hy : lx ≤ ly) (hs : 14 ≤ lx+ly)
    (hkx : 0 ≤ kx) (hky : 0 ≤ ky)
    (hp : lx*kx ≤ S) (hq : ly*ky ≤ S) :
    33*(kx+ky) ≤ 14*S := by
  have monotone (a b k : Int) (hab : a ≤ b) (hk : 0 ≤ k) :
      a*k ≤ b*k := Int.mul_le_mul_of_nonneg_right hab hk
  by_cases h : 7 ≤ lx
  · have u := monotone 7 lx kx h hkx
    have v := monotone 7 ly ky (by omega) hky
    omega
  have cases : lx = 3 ∨ lx = 4 ∨ lx = 5 ∨ lx = 6 := by omega
  rcases cases with h3|h4|h5|h6
  · have u := monotone 3 lx kx (by omega) hkx
    have v := monotone 11 ly ky (by omega) hky
    omega
  · have u := monotone 4 lx kx (by omega) hkx
    have v := monotone 10 ly ky (by omega) hky
    omega
  · have u := monotone 5 lx kx (by omega) hkx
    have v := monotone 9 ly ky (by omega) hky
    omega
  · have u := monotone 6 lx kx (by omega) hkx
    have v := monotone 8 ly ky (by omega) hky
    omega

theorem degree16_from_missing_neighbors
    (lx ly kx ky S A f phi D : Int)
    (hx : 3 ≤ lx) (hy : 3 ≤ ly) (hs : 14 ≤ lx+ly)
    (hkx : 0 ≤ kx) (hky : 0 ≤ ky)
    (hp : lx*kx ≤ S) (hq : ly*ky ≤ S)
    (hAlo : 28+S-kx-ky ≤ A) (hAhi : A ≤ 34)
    (hf : f ≤ 4+kx+ky) (hphi : 229 ≤ phi)
    (hl : 105-3*f-f/2 ≤ D)
    (he : 2*D = 2*(50+S)+241-phi) : False := by
  have hsum : 33*(kx+ky) ≤ 14*S := by
    by_cases h : lx ≤ ly
    · exact reciprocal_ordered lx ly kx ky S hx h hs hkx hky hp hq
    · have hs' := reciprocal_ordered ly lx ky kx S hy (by omega)
        (by omega) hky hkx hq hp
      omega
  exact no_degree16 phi S f D hphi (by omega) (by omega) hl he

theorem no_degree17_clique (phi S f D : Int)
    (hphi : 229+2*S ≤ phi) (hf : f ≤ 9)
    (hl : 105-3*f-f/2 ≤ D)
    (he : 2*D = 2*(65+S)+241-phi) : False := by omega

theorem no_degree17_star (d phi S f D : Int)
    (hd : 3 ≤ d ∧ d ≤ 5) (hphi : 231+2*d ≤ phi)
    (hS : S ≤ if d = 3 then 6 else 5)
    (hf : f ≤ 4+3+S/d)
    (hl : 105-3*f-f/2 ≤ D)
    (he : 2*D = 2*(65+S)+241-phi) : False := by
  have hd' : d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hd' with h|h|h <;> subst d <;> simp at hS <;> omega

end R16

#print axioms iff_no_balanced
#print axioms potential_delete
#print axioms potential_degree
#print axioms R13.replay_table
#print axioms R13.sound
#print axioms R13.of_residual_system
#print axioms R13.large_cores_excluded
#print axioms R13.core66_lower
#print axioms R13.core79_lower
#print axioms R14.no_terminal_centres
#print axioms R15.no_terminal_centres
#print axioms R15.no_degree15
#print axioms R16.ledger
#print axioms R16.no_degree16
#print axioms R16.degree16_from_missing_neighbors
#print axioms R16.no_degree17_clique
#print axioms R16.no_degree17_star

end EG617
