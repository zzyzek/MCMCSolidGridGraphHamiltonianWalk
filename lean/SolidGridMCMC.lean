/-
SPDX-License-Identifier: CC0-1.0
Formal verification of the unified MCMC algorithm for sampling
Hamiltonian cycles and fixed-(s, t) Hamiltonian paths on solid grid graphs.

Zero external dependencies (pure Lean 4 core).
Proved without `sorry`, using only standard Lean axioms.
-/

namespace SolidGridMCMC

/-! ## Section 0: Grid graphs, factors, arcs, and solidity -/

/-- A lattice point in Z^2. -/
abbrev Pt := Int × Int

/-- Edge orientation: horizontal (`h`) or vertical (`v`). -/
inductive Dir
  | h
  | v
  deriving DecidableEq, Repr

/-- A unit lattice edge from `p` one step right (`h`) or up (`v`). -/
structure Edge where
  d : Dir
  p : Pt
  deriving DecidableEq, Repr

namespace Edge

/-- Far endpoint of `e`. -/
def q (e : Edge) : Pt :=
  match e.d with
  | .h => (e.p.1 + 1, e.p.2)
  | .v => (e.p.1, e.p.2 + 1)

/-- Cell on the low side of `e` (below an `h` edge, left of a `v` edge). -/
def lo (e : Edge) : Pt :=
  match e.d with
  | .h => (e.p.1, e.p.2 - 1)
  | .v => (e.p.1 - 1, e.p.2)

/-- Cell on the high side of `e` (above an `h` edge, right of a `v` edge). -/
def hi (e : Edge) : Pt := e.p

end Edge

/-- The four sides of cell `c` (named by lower-left corner). -/
def bot (c : Pt) : Edge := ⟨.h, c⟩
def top (c : Pt) : Edge := ⟨.h, (c.1, c.2 + 1)⟩
def lft (c : Pt) : Edge := ⟨.v, c⟩
def rgt (c : Pt) : Edge := ⟨.v, (c.1 + 1, c.2)⟩

/-- The four edges incident to lattice point `p`. -/
def eR (p : Pt) : Edge := ⟨.h, p⟩
def eL (p : Pt) : Edge := ⟨.h, (p.1 - 1, p.2)⟩
def eU (p : Pt) : Edge := ⟨.v, p⟩
def eD (p : Pt) : Edge := ⟨.v, (p.1, p.2 - 1)⟩

/-- Cardinal side of a cell. -/
inductive Side
  | b
  | t
  | l
  | r
  deriving DecidableEq, Repr

def Side.opp : Side → Side
  | .b => .t
  | .t => .b
  | .l => .r
  | .r => .l

def sideEdge (c : Pt) : Side → Edge
  | .b => bot c
  | .t => top c
  | .l => lft c
  | .r => rgt c

def nb (c : Pt) : Side → Pt
  | .b => (c.1, c.2 - 1)
  | .t => (c.1, c.2 + 1)
  | .l => (c.1 - 1, c.2)
  | .r => (c.1 + 1, c.2)

/-- A finite subset `V ⊂ Z^2` represented by a decidable membership predicate
    supported inside the square `[-bound, bound]^2`. -/
structure GridSet where
  mem : Pt → Bool
  bound : Nat
  bounded : ∀ p : Pt, mem p = true →
    -(bound : Int) ≤ p.1 ∧ p.1 ≤ (bound : Int) ∧
    -(bound : Int) ≤ p.2 ∧ p.2 ≤ (bound : Int)

/-- An edge set represented by its Boolean indicator. -/
abbrev EdgeSet := Edge → Bool

def ind (F : EdgeSet) (e : Edge) : Nat := if F e = true then 1 else 0

def deg (F : EdgeSet) (p : Pt) : Nat :=
  ind F (eR p) + ind F (eL p) + ind F (eU p) + ind F (eD p)

def IsEdge (V : GridSet) (e : Edge) : Prop :=
  V.mem e.p = true ∧ V.mem e.q = true

def IsCell (V : GridSet) (c : Pt) : Prop :=
  V.mem c = true ∧
  V.mem (c.1 + 1, c.2) = true ∧
  V.mem (c.1, c.2 + 1) = true ∧
  V.mem (c.1 + 1, c.2 + 1) = true

def Interior (V : GridSet) (e : Edge) : Prop :=
  IsCell V e.hi ∧ IsCell V e.lo

def Inner (V : GridSet) (p : Pt) : Prop :=
  IsCell V (p.1 - 1, p.2 - 1) ∧
  IsCell V (p.1, p.2 - 1) ∧
  IsCell V (p.1 - 1, p.2) ∧
  IsCell V p

/-- A `d`-factor of `V`: every edge in `F` lies in `V`, and every `p ∈ V` has degree `d p`. -/
def IsFactor (V : GridSet) (d : Pt → Nat) (F : EdgeSet) : Prop :=
  (∀ e, F e = true → IsEdge V e) ∧ (∀ p, V.mem p = true → deg F p = d p)

/-- Degree function for 2-factors / Hamiltonian cycles. -/
def dCycle : Pt → Nat := fun _ => 2

/-- Degree function for fixed `(s, t)` path-factors / Hamiltonian `s`–`t` paths. -/
def dST (s t : Pt) (p : Pt) : Nat := if p = s ∨ p = t then 1 else 2

/-- Reflexive-transitive closure of a relation. -/
inductive RTC {α : Type} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : RTC r a a
  | tail {a b c : α} : RTC r a b → r b c → RTC r a c

theorem RTC.single {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) : RTC r a b :=
  .tail (.refl a) h

theorem RTC.trans {α : Type} {r : α → α → Prop} {a b c : α}
    (h1 : RTC r a b) (h2 : RTC r b c) : RTC r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact .tail ih hstep

theorem RTC.head {α : Type} {r : α → α → Prop} {a b c : α}
    (h1 : r a b) (h2 : RTC r b c) : RTC r a c :=
  RTC.trans (RTC.single h1) h2

/-- King-move adjacency between missing points outside `V`. -/
def MissAdj (V : GridSet) (a b : Pt) : Prop :=
  V.mem a = false ∧ V.mem b = false ∧
  -1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 1 ∧
  -1 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 1

/-- `V` is solid: every missing point escapes strictly left of `V` by king moves
    through missing points. -/
def Solid (V : GridSet) : Prop :=
  ∀ a : Pt, V.mem a = false →
    ∃ b : Pt, RTC (MissAdj V) a b ∧ ∀ p : Pt, V.mem p = true → b.1 < p.1

/-- Checkerboard parity of a cell `c = (x, y)`: true when `(x + y) % 2 = 1`. -/
def par (c : Pt) : Bool := decide ((c.1 + c.2) % 2 = 1)

def inE1 (F : EdgeSet) (e : Edge) : Bool :=
  match e.d with
  | .h => F e
  | .v => !F e

/-- Arc across `e` points from `e.lo` to `e.hi`. -/
def up (F : EdgeSet) (e : Edge) : Bool := (par e.lo == inE1 F e)

/-- Arc across side `s` of `c` points out of `c`. -/
def outArc (F : EdgeSet) (c : Pt) (s : Side) : Bool :=
  match s with
  | .b => !up F (bot c)
  | .t => up F (top c)
  | .l => !up F (lft c)
  | .r => up F (rgt c)

/-- Cell `c` is alternating in `F`: two opposite sides are in `F` and the other two are not. -/
def Alt (F : EdgeSet) (c : Pt) : Prop :=
  (F (bot c) = true ∧ F (top c) = true ∧ F (lft c) = false ∧ F (rgt c) = false) ∨
  (F (bot c) = false ∧ F (top c) = false ∧ F (lft c) = true ∧ F (rgt c) = true)

/-- Membership in the four sides of cell `c`. -/
def inCellE (c : Pt) (e : Edge) : Bool :=
  decide (e = bot c ∨ e = top c ∨ e = lft c ∨ e = rgt c)

/-- Flip cell `c`: toggle the four sides of `c`. -/
def flip (F : EdgeSet) (c : Pt) : EdgeSet :=
  fun e => if inCellE c e then !F e else F e

/-! ## Section 1: Single cell flip & reversible alternating strip involutions -/

theorem par_sub_fst (p : Pt) : par (p.1 - 1, p.2) = !par p := by
  unfold par
  cases h : decide ((p.1 + p.2) % 2 = 1)
  · simp only [Bool.not_false, decide_eq_true_eq]
    have h0 : (p.1 + p.2) % 2 ≠ 1 := of_decide_eq_false h
    omega
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    have h1 : (p.1 + p.2) % 2 = 1 := of_decide_eq_true h
    omega

theorem par_sub_snd (p : Pt) : par (p.1, p.2 - 1) = !par p := by
  unfold par
  cases h : decide ((p.1 + p.2) % 2 = 1)
  · simp only [Bool.not_false, decide_eq_true_eq]
    have h0 : (p.1 + p.2) % 2 ≠ 1 := of_decide_eq_false h
    omega
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    have h1 : (p.1 + p.2) % 2 = 1 := of_decide_eq_true h
    omega

theorem par_sub_sub (p : Pt) : par (p.1 - 1, p.2 - 1) = par p := by
  unfold par
  cases h : decide ((p.1 + p.2) % 2 = 1)
  · simp only [decide_eq_false_iff_not]
    have h0 : (p.1 + p.2) % 2 ≠ 1 := of_decide_eq_false h
    omega
  · simp only [decide_eq_true_eq]
    have h1 : (p.1 + p.2) % 2 = 1 := of_decide_eq_true h
    omega

theorem par_add_fst (p : Pt) : par (p.1 + 1, p.2) = !par p := by
  unfold par
  cases h : decide ((p.1 + p.2) % 2 = 1)
  · simp only [Bool.not_false, decide_eq_true_eq]
    have h0 : (p.1 + p.2) % 2 ≠ 1 := of_decide_eq_false h
    omega
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    have h1 : (p.1 + p.2) % 2 = 1 := of_decide_eq_true h
    omega

theorem par_add_snd (p : Pt) : par (p.1, p.2 + 1) = !par p := by
  unfold par
  cases h : decide ((p.1 + p.2) % 2 = 1)
  · simp only [Bool.not_false, decide_eq_true_eq]
    have h0 : (p.1 + p.2) % 2 ≠ 1 := of_decide_eq_false h
    omega
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    have h1 : (p.1 + p.2) % 2 = 1 := of_decide_eq_true h
    omega

theorem flip_invol (F : EdgeSet) (c : Pt) : flip (flip F c) c = F := by
  funext e
  unfold flip
  cases h : inCellE c e <;> simp

theorem flip_bot (F : EdgeSet) (c : Pt) : flip F c (bot c) = !F (bot c) := by
  simp [flip, inCellE]

theorem flip_top (F : EdgeSet) (c : Pt) : flip F c (top c) = !F (top c) := by
  simp [flip, inCellE]

theorem flip_lft (F : EdgeSet) (c : Pt) : flip F c (lft c) = !F (lft c) := by
  simp [flip, inCellE]

theorem flip_rgt (F : EdgeSet) (c : Pt) : flip F c (rgt c) = !F (rgt c) := by
  simp [flip, inCellE]

theorem alt_flip_iff (F : EdgeSet) (c : Pt) : Alt (flip F c) c ↔ Alt F c := by
  unfold Alt
  rw [flip_bot, flip_top, flip_lft, flip_rgt]
  cases F (bot c) <;> cases F (top c) <;> cases F (lft c) <;> cases F (rgt c) <;> simp

theorem alt_iff_uniform (F : EdgeSet) (c : Pt) :
    Alt F c ↔ (∀ s : Side, outArc F c s = true) ∨ (∀ s : Side, outArc F c s = false) := by
  obtain ⟨x, y⟩ := c
  have h1 := par_sub_snd (x, y)
  have h2 := par_sub_fst (x, y)
  have h3 : (top (x, y)).lo = (x, y) := by simp [top, Edge.lo]
  have h4 : (rgt (x, y)).lo = (x, y) := by simp [rgt, Edge.lo]
  have h5 : (bot (x, y)).lo = (x, y - 1) := rfl
  have h6 : (lft (x, y)).lo = (x - 1, y) := rfl
  have db : (bot (x, y)).d = .h := rfl
  have dt : (top (x, y)).d = .h := rfl
  have dl : (lft (x, y)).d = .v := rfl
  have dr : (rgt (x, y)).d = .v := rfl
  constructor
  · intro h
    cases hp : par (x, y)
    · rcases h with ⟨hb, ht, hl, hr⟩ | ⟨hb, ht, hl, hr⟩
      · right; intro s; cases s <;>
          simp [outArc, up, inE1, h3, h4, h5, h6, db, dt, dl, dr, h1, h2, hp, hb, ht, hl, hr]
      · left; intro s; cases s <;>
          simp [outArc, up, inE1, h3, h4, h5, h6, db, dt, dl, dr, h1, h2, hp, hb, ht, hl, hr]
    · rcases h with ⟨hb, ht, hl, hr⟩ | ⟨hb, ht, hl, hr⟩
      · left; intro s; cases s <;>
          simp [outArc, up, inE1, h3, h4, h5, h6, db, dt, dl, dr, h1, h2, hp, hb, ht, hl, hr]
      · right; intro s; cases s <;>
          simp [outArc, up, inE1, h3, h4, h5, h6, db, dt, dl, dr, h1, h2, hp, hb, ht, hl, hr]
  · intro h
    rcases h with hall | hall
    · have sb := hall .b; have st := hall .t; have sl := hall .l; have sr := hall .r
      simp only [outArc, up, inE1, h3, h4, h5, h6, db, dt, dl, dr, h1, h2] at sb st sl sr
      unfold Alt
      cases hp : par (x, y) <;>
      cases hb : F (bot (x, y)) <;> cases ht : F (top (x, y)) <;>
      cases hl : F (lft (x, y)) <;> cases hr : F (rgt (x, y)) <;>
      simp_all
    · have sb := hall .b; have st := hall .t; have sl := hall .l; have sr := hall .r
      simp only [outArc, up, inE1, h3, h4, h5, h6, db, dt, dl, dr, h1, h2] at sb st sl sr
      unfold Alt
      cases hp : par (x, y) <;>
      cases hb : F (bot (x, y)) <;> cases ht : F (top (x, y)) <;>
      cases hl : F (lft (x, y)) <;> cases hr : F (rgt (x, y)) <;>
      simp_all

theorem inCellE_iff (c : Pt) (e : Edge) :
    inCellE c e = true ↔ e = bot c ∨ e = top c ∨ e = lft c ∨ e = rgt c := by
  unfold inCellE; simp

theorem ind_flip_eq (F : EdgeSet) (c : Pt) (e : Edge) :
    ind (flip F c) e = if inCellE c e = true then 1 - ind F e else ind F e := by
  unfold ind flip
  cases inCellE c e <;> cases F e <;> rfl

theorem deg_flip (F : EdgeSet) (c p : Pt) (hAlt : Alt F c) :
    deg (flip F c) p = deg F p := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨px, py⟩ := p
  unfold deg
  rw [ind_flip_eq, ind_flip_eq, ind_flip_eq, ind_flip_eq]
  have hr : inCellE (cx, cy) (eR (px, py)) = decide (px = cx ∧ (py = cy ∨ py = cy + 1)) := by
    apply Bool.eq_iff_iff.2; rw [inCellE_iff]; simp [bot, top, lft, rgt, eR]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro ⟨rfl, rfl | rfl⟩ <;> simp
  have hl : inCellE (cx, cy) (eL (px, py)) = decide (px = cx + 1 ∧ (py = cy ∨ py = cy + 1)) := by
    apply Bool.eq_iff_iff.2; rw [inCellE_iff]; simp [bot, top, lft, rgt, eL]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1, h2 | h2⟩
      · left; omega
      · right; omega
  have hu : inCellE (cx, cy) (eU (px, py)) = decide ((px = cx ∨ px = cx + 1) ∧ py = cy) := by
    apply Bool.eq_iff_iff.2; rw [inCellE_iff]; simp [bot, top, lft, rgt, eU]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro ⟨rfl | rfl, rfl⟩ <;> simp
  have hd : inCellE (cx, cy) (eD (px, py)) = decide ((px = cx ∨ px = cx + 1) ∧ py = cy + 1) := by
    apply Bool.eq_iff_iff.2; rw [inCellE_iff]; simp [bot, top, lft, rgt, eD]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1 | h1, h2⟩
      · left; omega
      · right; omega
  rw [hr, hl, hu, hd]
  have h1 : eL (cx + 1, cy) = bot (cx, cy) := by simp [eL, bot]
  have h2 : eL (cx + 1, cy + 1) = top (cx, cy) := by simp [eL, top]
  have h3 : eD (cx, cy + 1) = lft (cx, cy) := by simp [eD, lft]
  have h4 : eD (cx + 1, cy + 1) = rgt (cx, cy) := by simp [eD, rgt]
  have h5 : eR (cx, cy) = bot (cx, cy) := rfl
  have h6 : eR (cx, cy + 1) = top (cx, cy) := rfl
  have h7 : eU (cx, cy) = lft (cx, cy) := rfl
  have h8 : eU (cx + 1, cy) = rgt (cx, cy) := rfl
  by_cases hx0 : px = cx
  · subst hx0
    by_cases hy0 : py = cy
    · subst hy0
      have n1 : ¬ (px = px + 1) := by omega
      have n2 : ¬ (py = py + 1) := by omega
      simp only [n1, n2, or_false, and_self, false_and, and_false, decide_true,
        decide_false, Bool.false_eq_true, ite_true, ite_false]
      rw [h5, h7]; rcases hAlt with ⟨hb, _, hl', _⟩ | ⟨hb, _, hl', _⟩ <;> simp [ind, hb, hl'] <;> omega
    · by_cases hy1 : py = cy + 1
      · subst hy1
        have n1 : ¬ (px = px + 1) := by omega
        have n2 : ¬ (cy + 1 = cy) := by omega
        simp only [n1, n2, true_or, or_true, and_self, false_and, and_false, decide_true,
          decide_false, Bool.false_eq_true, ite_true, ite_false]
        rw [h6, h3]; rcases hAlt with ⟨_, ht, hl', _⟩ | ⟨_, ht, hl', _⟩ <;> simp [ind, ht, hl'] <;> omega
      · have n1 : ¬ (px = px + 1) := by omega
        simp only [n1, hy0, hy1, and_false, or_self, decide_false, Bool.false_eq_true, ite_false]
  · by_cases hx1 : px = cx + 1
    · subst hx1
      by_cases hy0 : py = cy
      · subst hy0
        have n1 : ¬ (cx + 1 = cx) := by omega
        have n2 : ¬ (py = py + 1) := by omega
        simp only [n1, n2, or_true, or_false, and_self, false_and, and_false,
          decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
        rw [h1, h8]; rcases hAlt with ⟨hb, _, _, hr'⟩ | ⟨hb, _, _, hr'⟩ <;> simp [ind, hb, hr'] <;> omega
      · by_cases hy1 : py = cy + 1
        · subst hy1
          have n1 : ¬ (cx + 1 = cx) := by omega
          have n2 : ¬ (cy + 1 = cy) := by omega
          simp only [n1, n2, or_true, and_self, false_and, and_false, decide_true,
            decide_false, Bool.false_eq_true, ite_true, ite_false]
          rw [h2, h4]; rcases hAlt with ⟨_, ht, _, hr'⟩ | ⟨_, ht, _, hr'⟩ <;> simp [ind, ht, hr'] <;> omega
        · have n1 : ¬ (cx + 1 = cx) := by omega
          simp only [n1, hy0, hy1, and_false, or_self, decide_false, Bool.false_eq_true, ite_false]
    · simp only [hx0, hx1, false_and, or_self, decide_false, Bool.false_eq_true, ite_false]

/-- Flipping an alternating cell of `V` preserves `IsFactor V d`. -/
theorem isFactor_flip {V : GridSet} {d : Pt → Nat} {F : EdgeSet} {c : Pt}
    (hF : IsFactor V d F) (hc : IsCell V c) (hAlt : Alt F c) :
    IsFactor V d (flip F c) := by
  constructor
  · intro e he
    unfold flip at he
    cases hin : inCellE c e
    · simp [hin] at he; exact hF.1 e he
    · unfold inCellE at hin
      simp only [decide_eq_true_eq] at hin
      rcases hc with ⟨h00, h10, h01, h11⟩
      rcases hin with rfl | rfl | rfl | rfl <;>
        simp [IsEdge, bot, top, lft, rgt, Edge.q, h00, h10, h01, h11]
  · intro p hp
    rw [deg_flip F c p hAlt]
    exact hF.2 p hp

/-- Sequentially apply a list of cell flips. -/
def applyFlips (F : EdgeSet) : List Pt → EdgeSet
  | [] => F
  | c :: cs => applyFlips (flip F c) cs

/-- Every cell in the list is alternating at the moment it is flipped. -/
def ValidFlipSeq (F : EdgeSet) : List Pt → Prop
  | [] => True
  | c :: cs => Alt F c ∧ ValidFlipSeq (flip F c) cs

theorem applyFlips_append (F : EdgeSet) (xs ys : List Pt) :
    applyFlips F (xs ++ ys) = applyFlips (applyFlips F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons c cs ih => exact ih (flip F c)

theorem applyFlips_reverse_invol (F : EdgeSet) (cs : List Pt) :
    applyFlips (applyFlips F cs) cs.reverse = F := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyFlips, List.reverse_cons, applyFlips_append]
    rw [ih (flip F c)]
    exact flip_invol F c

theorem validFlipSeq_append {F : EdgeSet} {xs ys : List Pt}
    (hx : ValidFlipSeq F xs) (hy : ValidFlipSeq (applyFlips F xs) ys) :
    ValidFlipSeq F (xs ++ ys) := by
  induction xs generalizing F with
  | nil => exact hy
  | cons c cs ih =>
    exact ⟨hx.1, ih hx.2 hy⟩

/-- Exact reversibility of any sequential flip list (including alternating strips):
    if `cs` is a valid alternating flip sequence from `F` to `F' = applyFlips F cs`,
    then `cs.reverse` is a valid alternating flip sequence from `F'` back to `F`. -/
theorem validFlipSeq_reverse {F : EdgeSet} {cs : List Pt}
    (hv : ValidFlipSeq F cs) :
    ValidFlipSeq (applyFlips F cs) cs.reverse := by
  induction cs generalizing F with
  | nil => trivial
  | cons c cs ih =>
    simp only [applyFlips, List.reverse_cons]
    apply validFlipSeq_append (ih hv.2)
    rw [applyFlips_reverse_invol (flip F c) cs]
    refine ⟨(alt_flip_iff F c).2 hv.1, trivial⟩

/-- Cells of a straight strip of length `n` starting at `c` in direction `s`. -/
def stripCells (c : Pt) (s : Side) : Nat → List Pt
  | 0 => []
  | n + 1 => c :: stripCells (nb c s) s n

/-- End cell of a non-empty strip of length `n + 1`. -/
def stripEnd (c : Pt) (s : Side) : Nat → Pt
  | 0 => c
  | n + 1 => stripEnd (nb c s) s n

theorem nb_opp (c : Pt) (s : Side) : nb (nb c s) s.opp = c := by
  obtain ⟨x, y⟩ := c
  cases s <;> simp [nb, Side.opp] <;> omega

theorem stripCells_snoc (x : Pt) (d : Side) (m : Nat) :
    stripCells x d (m + 1) ++ [nb (stripEnd x d m) d] = stripCells x d (m + 2) := by
  induction m generalizing x with
  | zero => rfl
  | succ j ih =>
    change x :: (stripCells (nb x d) d (j + 1) ++ [nb (stripEnd (nb x d) d j) d]) =
      x :: stripCells (nb x d) d (j + 2)
    rw [ih (nb x d)]

theorem stripEnd_opp_end (c : Pt) (s : Side) (k : Nat) :
    stripEnd (stripEnd c s k) s.opp k = c := by
  induction k generalizing c with
  | zero => rfl
  | succ j ih =>
    change stripEnd (stripEnd (nb c s) s j) s.opp (j + 1) = c
    have hstep : ∀ (z : Pt) (d : Side) (m : Nat),
        stripEnd z d (m + 1) = nb (stripEnd z d m) d := by
      intro z d m
      induction m generalizing z with
      | zero => rfl
      | succ t iht => exact iht (nb z d)
    rw [hstep, ih (nb c s), nb_opp c s]

theorem stripCells_reverse (c : Pt) (s : Side) (n : Nat) :
    (stripCells c s (n + 1)).reverse = stripCells (stripEnd c s n) s.opp (n + 1) := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih =>
    change (c :: stripCells (nb c s) s (k + 1)).reverse =
      stripCells (stripEnd (nb c s) s k) s.opp (k + 2)
    rw [List.reverse_cons, ih (nb c s)]
    have hlast : nb (stripEnd (stripEnd (nb c s) s k) s.opp k) s.opp = c := by
      rw [stripEnd_opp_end (nb c s) s k, nb_opp c s]
    have h := stripCells_snoc (stripEnd (nb c s) s k) s.opp k
    rw [hlast] at h
    exact h

/-- **Reversible Strip Theorem:**
    If `(c, s, n+1)` is a valid alternating strip in `F`, then:
    1. Its reverse `(stripEnd c s n, s.opp, n+1)` is a valid alternating strip in `F'`, and
    2. Applying the reverse strip to `F'` recovers `F` identically. -/
theorem strip_reversible (F : EdgeSet) (c : Pt) (s : Side) (n : Nat)
    (hv : ValidFlipSeq F (stripCells c s (n + 1))) :
    let F' := applyFlips F (stripCells c s (n + 1))
    ValidFlipSeq F' (stripCells (stripEnd c s n) s.opp (n + 1)) ∧
    applyFlips F' (stripCells (stripEnd c s n) s.opp (n + 1)) = F := by
  intro F'
  rw [← stripCells_reverse c s n]
  exact ⟨validFlipSeq_reverse hv, applyFlips_reverse_invol F (stripCells c s (n + 1))⟩

/-! ## Section 2: Exact Detailed Balance (Metropolis-Hastings & Parallel Tempering) -/

/-- Minimal linearly ordered field axioms (satisfied by `ℝ` and `ℚ`). -/
class LinOrdField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  le_total : ∀ a b, le a b ∨ le b a
  le_antisymm : ∀ a b, le a b → le b a → a = b
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  inv_pos : ∀ a, lt zero a → lt zero (inv a)
  mul_le_mul_of_pos_right : ∀ a b c, le a b → lt zero c → le (mul a c) (mul b c)
  ne_of_gt : ∀ a b, lt a b → b ≠ a

section DetailedBalance

variable {R : Type} [F : LinOrdField R]

noncomputable def minR (a b : R) : R :=
  haveI := Classical.propDecidable (F.le a b)
  if F.le a b then a else b

/-- Core algebraic identity: `a * min(1, b / a) = b * min(1, a / b)` for `a, b > 0`. -/
theorem mul_min_ratio_symm (a b : R) (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.mul a (minR F.one (F.mul b (F.inv a))) =
    F.mul b (minR F.one (F.mul a (F.inv b))) := by
  have ha0 : a ≠ F.zero := F.ne_of_gt F.zero a ha
  have hb0 : b ≠ F.zero := F.ne_of_gt F.zero b hb
  have h1 : F.mul a (F.mul b (F.inv a)) = b := by
    rw [F.mul_comm b (F.inv a), ← F.mul_assoc, F.mul_inv_cancel a ha0, F.one_mul]
  have h2 : F.mul b (F.mul a (F.inv b)) = a := by
    rw [F.mul_comm a (F.inv b), ← F.mul_assoc, F.mul_inv_cancel b hb0, F.one_mul]
  have hmul1 : ∀ x : R, F.mul x F.one = x := fun x => by rw [F.mul_comm, F.one_mul]
  unfold minR
  rcases F.le_total a b with hab | hba
  · have hle1 : F.le F.one (F.mul b (F.inv a)) := by
      have := F.mul_le_mul_of_pos_right a b (F.inv a) hab (F.inv_pos a ha)
      rw [F.mul_inv_cancel a ha0] at this; exact this
    by_cases hle2 : F.le F.one (F.mul a (F.inv b))
    · have hba' : F.le b a := by
        have := F.mul_le_mul_of_pos_right F.one (F.mul a (F.inv b)) b hle2 hb
        rw [F.one_mul, F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb0, hmul1] at this
        exact this
      have heq : a = b := F.le_antisymm a b hab hba'
      subst heq; rfl
    · simp only [hle1, hle2, ite_true, ite_false, hmul1, h2]
  · have hle2 : F.le F.one (F.mul a (F.inv b)) := by
      have := F.mul_le_mul_of_pos_right b a (F.inv b) hba (F.inv_pos b hb)
      rw [F.mul_inv_cancel b hb0] at this; exact this
    by_cases hle1 : F.le F.one (F.mul b (F.inv a))
    · have hab' : F.le a b := by
        have := F.mul_le_mul_of_pos_right F.one (F.mul b (F.inv a)) a hle1 ha
        rw [F.one_mul, F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha0, hmul1] at this
        exact this
      have heq : a = b := F.le_antisymm a b hab' hba
      subst heq; rfl
    · simp only [hle1, hle2, ite_true, ite_false, hmul1, h1]

/-- Exact Metropolis-Hastings detailed balance for any symmetric proposal kernel `q`
    and strictly positive target distribution `π`. -/
theorem metropolis_detailed_balance {α : Type}
    (π : α → R) (q : α → α → R)
    (hpos : ∀ x, F.lt F.zero (π x))
    (hsym : ∀ x y, q x y = q y x)
    (x y : α) :
    F.mul (π x) (F.mul (q x y) (minR F.one (F.mul (π y) (F.inv (π x))))) =
    F.mul (π y) (F.mul (q y x) (minR F.one (F.mul (π x) (F.inv (π y))))) := by
  have rearrange : ∀ a b c : R, F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
    intro a b c; rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]
  rw [rearrange (π x) (q x y), rearrange (π y) (q y x), hsym x y]
  exact congrArg (F.mul (q y x)) (mul_min_ratio_symm (π x) (π y) (hpos x) (hpos y))

/-- Exact detailed balance for Parallel Tempering (replica exchange) swaps
    between two replicas with positive target densities `π₁` and `π₂`. -/
theorem pt_swap_detailed_balance {α : Type}
    (π₁ π₂ : α → R)
    (hpos₁ : ∀ x, F.lt F.zero (π₁ x))
    (hpos₂ : ∀ x, F.lt F.zero (π₂ x))
    (x y : α) :
    let wxy := F.mul (π₁ x) (π₂ y)
    let wyx := F.mul (π₁ y) (π₂ x)
    F.mul wxy (minR F.one (F.mul wyx (F.inv wxy))) =
    F.mul wyx (minR F.one (F.mul wxy (F.inv wyx))) :=
  mul_min_ratio_symm (F.mul (π₁ x) (π₂ y)) (F.mul (π₁ y) (π₂ x))
    (F.mul_pos (π₁ x) (π₂ y) (hpos₁ x) (hpos₂ y))
    (F.mul_pos (π₁ y) (π₂ x) (hpos₁ y) (hpos₂ x))

/-- Exact conditional uniformity on the `ncomp = 1` Hamiltonian subspace:
    any target weight depending only on `ncomp` assigns equal probability
    to all Hamiltonian cycles / Hamiltonian `s`–`t` paths. -/
theorem conditional_uniformity {α : Type}
    (ncomp : α → Nat) (w : Nat → R) (Z : R)
    {H₁ H₂ : α} (h₁ : ncomp H₁ = 1) (h₂ : ncomp H₂ = 1) :
    F.mul (w (ncomp H₁)) (F.inv Z) = F.mul (w (ncomp H₂)) (F.inv Z) := by
  rw [h₁, h₂]

end DetailedBalance

/-! ## Section 3: Row-sum potentials, relative height `D`, `SolidFor`, and `mu` -/

/-- Sum of `f (lo + k)` for `0 ≤ k < len`. -/
def sumIntRange (lo : Int) (len : Nat) (f : Int → Int) : Int :=
  match len with
  | 0 => 0
  | n + 1 => sumIntRange lo n f + f (lo + n)

theorem sumIntRange_add (lo : Int) (len : Nat) (f g : Int → Int) :
    sumIntRange lo len (fun k => f k + g k) =
    sumIntRange lo len f + sumIntRange lo len g := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [sumIntRange, ih]
    omega

theorem sumIntRange_zero (lo : Int) (len : Nat) (f : Int → Int)
    (hz : ∀ k, lo ≤ k → k < lo + len → f k = 0) :
    sumIntRange lo len f = 0 := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [sumIntRange]
    rw [ih (fun k h1 h2 => hz k h1 (by omega)), hz (lo + n) (by omega) (by omega)]
    omega

theorem sumIntRange_single (lo : Int) (len : Nat) (a : Int) (v : Int)
    (h1 : lo ≤ a) (h2 : a < lo + len) :
    sumIntRange lo len (fun k => if k = a then v else 0) = v := by
  induction len with
  | zero => omega
  | succ n ih =>
    simp only [sumIntRange]
    by_cases hlast : lo + n = a
    · have hzero := sumIntRange_zero lo n (fun k => if k = a then v else 0)
        (fun k hk1 hk2 => ite_eq_right (by omega))
      rw [hzero, ite_eq_left hlast]; omega
    · rw [ite_eq_right hlast, ih (by omega)]; omega

/-- Row-sum potential starting at column `L` for an edge weight `w`. -/
def potFrom (L : Int) (w : Edge → Int) (c : Pt) : Int :=
  if c.1 < L then 0
  else sumIntRange L (Int.toNat (c.1 - L + 1)) (fun k => w ⟨.v, (k, c.2)⟩)

def LeftBound (L : Int) (w : Edge → Int) : Prop :=
  ∀ e : Edge, e.p.1 < L → w e = 0

def defect (w : Edge → Int) (p : Pt) : Int :=
  w (eD p) + w (eR p) - w (eL p) - w (eU p)

def Balanced (w : Edge → Int) : Prop :=
  ∀ p : Pt, defect w p = 0

theorem potFrom_eq_zero_left (L : Int) (w : Edge → Int) {c : Pt} (hc : c.1 < L) :
    potFrom L w c = 0 := by
  unfold potFrom; exact ite_eq_left hc

theorem potFrom_add (L : Int) (w₁ w₂ : Edge → Int) (c : Pt) :
    potFrom L (fun e => w₁ e + w₂ e) c = potFrom L w₁ c + potFrom L w₂ c := by
  unfold potFrom
  split
  · rfl
  · exact sumIntRange_add L _ _ _

theorem potFrom_jump_v {L : Int} {w : Edge → Int} (hL : LeftBound L w) (c : Pt) :
    potFrom L w c - potFrom L w (c.1 - 1, c.2) = w ⟨.v, c⟩ := by
  obtain ⟨x, y⟩ := c
  unfold potFrom
  by_cases hx : x < L
  · have hx1 : x - 1 < L := by omega
    rw [ite_eq_left hx, ite_eq_left hx1, hL ⟨.v, (x, y)⟩ hx]
    omega
  · by_cases hxeq : x = L
    · subst hxeq
      have hx1 : x - 1 < x := by omega
      have hlen : Int.toNat (x - x + 1) = 1 := by omega
      rw [ite_eq_right hx, ite_eq_left hx1, hlen]
      simp [sumIntRange]
    · have hx1 : ¬ (x - 1 < L) := by omega
      have hlen : Int.toNat (x - L + 1) = Int.toNat (x - 1 - L + 1) + 1 := by omega
      have harg : L + (Int.toNat (x - 1 - L + 1) : Int) = x := by omega
      rw [ite_eq_right hx, ite_eq_right hx1, hlen]
      simp only [sumIntRange, harg]
      omega

theorem potFrom_jump_h {L : Int} {w : Edge → Int} (hL : LeftBound L w) (hbal : Balanced w) (c : Pt) :
    potFrom L w c - potFrom L w (c.1, c.2 - 1) = w ⟨.h, c⟩ := by
  obtain ⟨x, y⟩ := c
  let f : Int → Int := fun k => potFrom L w (k, y) - potFrom L w (k, y - 1) - w ⟨.h, (k, y)⟩
  have hbase : ∀ k, k < L → f k = 0 := by
    intro k hk
    show potFrom L w (k, y) - potFrom L w (k, y - 1) - w ⟨.h, (k, y)⟩ = 0
    rw [potFrom_eq_zero_left L w hk, potFrom_eq_zero_left L w hk, hL ⟨.h, (k, y)⟩ hk]
    omega
  have hstep : ∀ k, f k = f (k - 1) := by
    intro k
    have j1 := potFrom_jump_v hL (k, y)
    have j2 := potFrom_jump_v hL (k, y - 1)
    have hb := hbal (k, y)
    simp only [defect, eD, eR, eL, eU] at hb
    simp only at j1 j2
    show potFrom L w (k, y) - potFrom L w (k, y - 1) - w ⟨.h, (k, y)⟩ =
         potFrom L w (k - 1, y) - potFrom L w (k - 1, y - 1) - w ⟨.h, (k - 1, y)⟩
    omega
  have hzero : f x = 0 := by
    by_cases hx : x < L
    · exact hbase x hx
    · have hind : ∀ n : Nat, f (L - 1 + n) = 0 := by
        intro n
        induction n with
        | zero => exact hbase (L - 1 + 0) (by omega)
        | succ m ih =>
          have heq : (L - 1 + (m + 1 : Nat) : Int) - 1 = L - 1 + m := by omega
          rw [hstep, heq]
          exact ih
      have hx' : x = L - 1 + (Int.toNat (x - L + 1) : Nat) := by omega
      rw [hx']
      exact hind (Int.toNat (x - L + 1))
  change potFrom L w (x, y) - potFrom L w (x, y - 1) - w ⟨.h, (x, y)⟩ = 0 at hzero
  simp only
  omega

theorem potFrom_jump {L : Int} {w : Edge → Int} (hL : LeftBound L w) (hbal : Balanced w) (e : Edge) :
    potFrom L w e.hi - potFrom L w e.lo = w e := by
  obtain ⟨d, p⟩ := e
  cases d
  · exact potFrom_jump_h hL hbal p
  · exact potFrom_jump_v hL p

/-- Single-factor arc weight: `+1` along `up F`, `-1` against `up F`. -/
def wS (F : EdgeSet) (e : Edge) : Int := if up F e then 1 else -1

/-- Exact formula for vertex defect of `wS F` in terms of `par p` and `deg F p`. -/
theorem wS_defect_eq (F : EdgeSet) (p : Pt) :
    defect (wS F) p = if par p then (4 - 2 * (deg F p : Int)) else (2 * (deg F p : Int) - 4) := by
  obtain ⟨x, y⟩ := p
  have p1 := par_sub_sub (x, y)
  have p2 := par_sub_snd (x, y)
  have p3 := par_sub_fst (x, y)
  unfold defect wS deg ind up inE1 eD eR eL eU Edge.lo
  simp only [p1, p2, p3]
  cases hp : par (x, y) <;>
  cases a1 : F ⟨.v, (x, y - 1)⟩ <;>
  cases a2 : F ⟨.h, (x, y)⟩ <;>
  cases a3 : F ⟨.h, (x - 1, y)⟩ <;>
  cases a4 : F ⟨.v, (x, y)⟩ <;>
  simp

/-- Pair weight `wD F H e = wS F e - wS H e` (`±2` on `F ⊕ H`, `0` elsewhere). -/
def wD (F H : EdgeSet) (e : Edge) : Int := wS F e - wS H e

theorem wD_zero_of_eq (F H : EdgeSet) {e : Edge} (he : F e = H e) : wD F H e = 0 := by
  unfold wD wS up inE1; rw [he]; omega

theorem wD_eq_zero_iff (F H : EdgeSet) (e : Edge) : wD F H e = 0 ↔ F e = H e := by
  obtain ⟨d, p⟩ := e
  unfold wD wS up inE1
  cases d <;> cases par (Edge.lo ⟨_, p⟩) <;> cases F ⟨_, p⟩ <;> cases H ⟨_, p⟩ <;> simp

theorem wD_even (F H : EdgeSet) (e : Edge) : wD F H e % 2 = 0 := by
  unfold wD wS
  cases up F e <;> cases up H e <;> decide

theorem wD_add (F G H : EdgeSet) (e : Edge) : wD F G e + wD G H e = wD F H e := by
  unfold wD; omega

theorem wD_balanced_at (F H : EdgeSet) (p : Pt) (hd : deg F p = deg H p) :
    defect (wD F H) p = 0 := by
  have h1 := wS_defect_eq F p
  have h2 := wS_defect_eq H p
  have hlin : defect (wD F H) p = defect (wS F) p - defect (wS H) p := by
    unfold defect wD; omega
  rw [hlin, h1, h2, hd]
  omega

theorem deg_zero_of_not_mem {V : GridSet} {d : Pt → Nat} {F : EdgeSet}
    (hF : IsFactor V d F) {p : Pt} (hp : V.mem p = false) : deg F p = 0 := by
  have hne : ∀ e : Edge, (e.p = p ∨ e.q = p) → F e = false := by
    intro e he
    cases hFe : F e
    · rfl
    · have hedge := hF.1 e hFe
      rcases he with rfl | rfl
      · rw [hedge.1] at hp; cases hp
      · rw [hedge.2] at hp; cases hp
  have nR : F (eR p) = false := hne (eR p) (Or.inl rfl)
  have nL : F (eL p) = false := hne (eL p) (Or.inr (by obtain ⟨x, y⟩ := p; simp [eL, Edge.q]))
  have nU : F (eU p) = false := hne (eU p) (Or.inl rfl)
  have nD : F (eD p) = false := hne (eD p) (Or.inr (by obtain ⟨x, y⟩ := p; simp [eD, Edge.q]))
  simp [deg, ind, nR, nL, nU, nD]

theorem wD_balanced {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H) : Balanced (wD F H) := by
  intro p
  apply wD_balanced_at
  cases hp : V.mem p
  · rw [deg_zero_of_not_mem hF hp, deg_zero_of_not_mem hH hp]
  · rw [hF.2 p hp, hH.2 p hp]

theorem wD_leftBound {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H) :
    LeftBound (-(V.bound : Int) - 2) (wD F H) := by
  intro e he
  have hnf : F e = false := by
    cases h : F e
    · rfl
    · have := (V.bounded e.p (hF.1 e h).1).1; omega
  have hnh : H e = false := by
    cases h : H e
    · rfl
    · have := (V.bounded e.p (hH.1 e h).1).1; omega
  exact wD_zero_of_eq F H (by rw [hnf, hnh])

/-- Relative height `D V F H c` for two `d`-factors of `V`. -/
def D (V : GridSet) (F H : EdgeSet) (c : Pt) : Int :=
  potFrom (-(V.bound : Int) - 2) (wD F H) c

theorem D_jump {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H) (e : Edge) :
    D V F H e.hi - D V F H e.lo = wD F H e :=
  potFrom_jump (wD_leftBound hF hH) (wD_balanced hF hH) e

theorem D_even (V : GridSet) (F H : EdgeSet) (c : Pt) : D V F H c % 2 = 0 := by
  unfold D potFrom
  split
  · rfl
  · generalize Int.toNat (c.1 - (-(V.bound : Int) - 2) + 1) = n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumIntRange]
      have hw := wD_even F H ⟨.v, (-(V.bound : Int) - 2 + k, c.2)⟩
      omega

/-- Stepping along an outgoing arc of `F` never decreases `D V F H`. -/
theorem D_mono_outArc {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H)
    (c : Pt) (s : Side) (harc : outArc F c s = true) :
    D V F H c ≤ D V F H (nb c s) := by
  obtain ⟨x, y⟩ := c
  cases s
  · have j := D_jump hF hH (bot (x, y))
    simp only [bot, Edge.hi, Edge.lo, wD, wS] at j
    simp only [outArc, bot, Bool.not_eq_true'] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.h, (x, y)⟩ <;> simp at j <;> omega
  · have j := D_jump hF hH (top (x, y))
    have hlo : (top (x, y)).lo = (x, y) := by simp [top, Edge.lo]
    rw [hlo] at j
    simp only [top, Edge.hi, wD, wS] at j
    simp only [outArc, top] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.h, (x, y + 1)⟩ <;> simp at j <;> omega
  · have j := D_jump hF hH (lft (x, y))
    simp only [lft, Edge.hi, Edge.lo, wD, wS] at j
    simp only [outArc, lft, Bool.not_eq_true'] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.v, (x, y)⟩ <;> simp at j <;> omega
  · have j := D_jump hF hH (rgt (x, y))
    have hlo : (rgt (x, y)).lo = (x, y) := by simp [rgt, Edge.lo]
    rw [hlo] at j
    simp only [rgt, Edge.hi, wD, wS] at j
    simp only [outArc, rgt] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.v, (x + 1, y)⟩ <;> simp at j <;> omega

/-- Stepping against an arc of `F` (`outArc F c s = false`) never increases `D V F H`. -/
theorem D_mono_inArc {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H)
    (c : Pt) (s : Side) (harc : outArc F c s = false) :
    D V F H (nb c s) ≤ D V F H c := by
  obtain ⟨x, y⟩ := c
  cases s
  · have j := D_jump hF hH (bot (x, y))
    simp only [bot, Edge.hi, Edge.lo, wD, wS] at j
    simp only [outArc, bot, Bool.not_eq_false'] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.h, (x, y)⟩ <;> simp at j <;> omega
  · have j := D_jump hF hH (top (x, y))
    have hlo : (top (x, y)).lo = (x, y) := by simp [top, Edge.lo]
    rw [hlo] at j
    simp only [top, Edge.hi, wD, wS] at j
    simp only [outArc, top] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.h, (x, y + 1)⟩ <;> simp at j <;> omega
  · have j := D_jump hF hH (lft (x, y))
    simp only [lft, Edge.hi, Edge.lo, wD, wS] at j
    simp only [outArc, lft, Bool.not_eq_false'] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.v, (x, y)⟩ <;> simp at j <;> omega
  · have j := D_jump hF hH (rgt (x, y))
    have hlo : (rgt (x, y)).lo = (x, y) := by simp [rgt, Edge.lo]
    rw [hlo] at j
    simp only [rgt, Edge.hi, wD, wS] at j
    simp only [outArc, rgt] at harc
    simp only [nb]
    simp only [harc] at j
    cases up H ⟨.v, (x + 1, y)⟩ <;> simp at j <;> omega

def Around (a c : Pt) : Prop :=
  (c.1 = a.1 - 1 ∨ c.1 = a.1) ∧ (c.2 = a.2 - 1 ∨ c.2 = a.2)

theorem D_around {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H)
    {a c : Pt} (ha : V.mem a = false) (hc : Around a c) :
    D V F H c = D V F H a := by
  obtain ⟨x, y⟩ := a
  have wz : ∀ e : Edge, (e.p = (x, y) ∨ e.q = (x, y)) → wD F H e = 0 := by
    intro e he
    have nf : F e = false := by
      cases h : F e
      · rfl
      · have ⟨hp, hq⟩ := hF.1 e h
        rcases he with h1 | h2
        · rw [h1] at hp; rw [hp] at ha; cases ha
        · rw [h2] at hq; rw [hq] at ha; cases ha
    have nh : H e = false := by
      cases h : H e
      · rfl
      · have ⟨hp, hq⟩ := hH.1 e h
        rcases he with h1 | h2
        · rw [h1] at hp; rw [hp] at ha; cases ha
        · rw [h2] at hq; rw [hq] at ha; cases ha
    exact wD_zero_of_eq F H (by rw [nf, nh])
  have jR := D_jump hF hH (eR (x, y))
  have jU := D_jump hF hH (eU (x, y))
  have jL := D_jump hF hH (eL (x, y))
  rw [wz _ (Or.inl rfl)] at jR
  rw [wz _ (Or.inl rfl)] at jU
  rw [wz _ (Or.inr (by simp [eL, Edge.q]))] at jL
  simp only [eR, eU, eL, Edge.hi, Edge.lo] at jR jU jL
  obtain ⟨cx, cy⟩ := c
  rcases hc with ⟨h1 | h1, h2 | h2⟩ <;> simp only at h1 h2 <;> subst h1 <;> subst h2 <;> omega

theorem D_chain {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H)
    {a b : Pt} (h : RTC (MissAdj V) a b) :
    D V F H a = D V F H b := by
  induction h with
  | refl => rfl
  | @tail b' c' _ hbc ih =>
    rcases hbc with ⟨hb, hc, hx1, hx2, hy1, hy2⟩
    let mx : Int := if b'.1 ≤ c'.1 then c'.1 - 1 else b'.1 - 1
    let my : Int := if b'.2 ≤ c'.2 then c'.2 - 1 else b'.2 - 1
    have mb : Around b' (mx, my) := by
      constructor <;> simp only [mx, my] <;> split <;> omega
    have mc : Around c' (mx, my) := by
      constructor <;> simp only [mx, my] <;> split <;> omega
    rw [ih, ← D_around hF hH hb mb, D_around hF hH hc mc]

/-- **`SolidFor`:** on a solid grid graph `V`, `D V F H c = 0` for every square `c`
    that is not a cell of `V`. -/
theorem D_eq_zero_of_not_cell {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hs : Solid V) (hF : IsFactor V d F) (hH : IsFactor V d H)
    {c : Pt} (hc : ¬ IsCell V c) :
    D V F H c = 0 := by
  obtain ⟨x, y⟩ := c
  have hmiss : ∃ a : Pt, V.mem a = false ∧ Around a (x, y) := by
    unfold IsCell at hc
    cases h00 : V.mem (x, y)
    · exact ⟨(x, y), h00, Or.inr rfl, Or.inr rfl⟩
    · cases h10 : V.mem (x + 1, y)
      · exact ⟨(x + 1, y), h10, Or.inl (by omega), Or.inr rfl⟩
      · cases h01 : V.mem (x, y + 1)
        · exact ⟨(x, y + 1), h01, Or.inr rfl, Or.inl (by omega)⟩
        · cases h11 : V.mem (x + 1, y + 1)
          · exact ⟨(x + 1, y + 1), h11, Or.inl (by omega), Or.inl (by omega)⟩
          · exact False.elim (hc ⟨h00, h10, h01, h11⟩)
  obtain ⟨a, ha, har⟩ := hmiss
  obtain ⟨b, hreach, hbleft⟩ := hs a ha
  rw [D_around hF hH ha har, D_chain hF hH hreach]
  -- Now `b` lies strictly left of every `p ∈ V`, so no vertical edge at or left of `b` lies in `F ⊕ H`.
  unfold D potFrom
  split
  · rfl
  · apply sumIntRange_zero
    intro k hk1 hk2
    have hnf : F ⟨.v, (k, b.2)⟩ = false := by
      cases h : F ⟨.v, (k, b.2)⟩
      · rfl
      · have hlt := hbleft (k, b.2) (hF.1 _ h).1
        simp only at hlt; omega
    have hnh : H ⟨.v, (k, b.2)⟩ = false := by
      cases h : H ⟨.v, (k, b.2)⟩
      · rfl
      · have hlt := hbleft (k, b.2) (hH.1 _ h).1
        simp only at hlt; omega
    exact wD_zero_of_eq F H (by rw [hnf, hnh])

/-- If `D V F H` vanishes everywhere, then `F = H`. -/
theorem eq_of_D_zero {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hF : IsFactor V d F) (hH : IsFactor V d H)
    (hz : ∀ c : Pt, D V F H c = 0) : F = H := by
  funext e
  have j := D_jump hF hH e
  rw [hz e.hi, hz e.lo] at j
  have hw : wD F H e = 0 := by omega
  exact (wD_eq_zero_iff F H e).1 hw

/-- Flipping a cell `c ∈ Cells(V)` with uniform arc orientation (`o = false` all-in,
    `o = true` all-out) changes `D V F H` ONLY at `c`, by `-2` if `o = false` or `+2` if `o = true`. -/
theorem D_flip_eq {V : GridSet} {F H : EdgeSet} {c : Pt} {o : Bool}
    (hc : IsCell V c)
    (hall : ∀ s : Side, outArc F c s = o)
    (c' : Pt) :
    D V (flip F c) H c' =
    D V F H c' + (if c' = c then (if o = false then -2 else 2) else 0) := by
  have hadd : D V (flip F c) H c' = D V F H c' + D V (flip F c) F c' := by
    unfold D
    have hw : wD (flip F c) H = fun e => wD F H e + wD (flip F c) F e := by
      funext e; unfold wD; omega
    rw [hw]
    exact potFrom_add _ _ _ c'
  rw [hadd]
  congr 1
  have hcx : -(V.bound : Int) ≤ c.1 := (V.bounded c hc.1).1
  have hwl : wD (flip F c) F (lft c) = if o = false then -2 else 2 := by
    have dl : (lft c).d = .v := rfl
    have hl := hall .l
    cases o
    · simp only [outArc, Bool.not_eq_false'] at hl
      have hfl : up (flip F c) (lft c) = false := by
        unfold up inE1 at hl ⊢; rw [dl] at hl ⊢; rw [flip_lft]
        cases h1 : par (lft c).lo <;> cases h2 : F (lft c) <;> simp_all
      unfold wD wS; rw [hl, hfl]; decide
    · simp only [outArc, Bool.not_eq_true'] at hl
      have hfl : up (flip F c) (lft c) = true := by
        unfold up inE1 at hl ⊢; rw [dl] at hl ⊢; rw [flip_lft]
        cases h1 : par (lft c).lo <;> cases h2 : F (lft c) <;> simp_all
      unfold wD wS; rw [hl, hfl]; decide
  have hwr : wD (flip F c) F (rgt c) = - wD (flip F c) F (lft c) := by
    have dr : (rgt c).d = .v := rfl
    have hr := hall .r
    rw [hwl]
    cases o
    · simp only [outArc] at hr
      have hfr : up (flip F c) (rgt c) = true := by
        unfold up inE1 at hr ⊢; rw [dr] at hr ⊢; rw [flip_rgt]
        cases h1 : par (rgt c).lo <;> cases h2 : F (rgt c) <;> simp_all
      unfold wD wS; rw [hr, hfr]; decide
    · simp only [outArc] at hr
      have hfr : up (flip F c) (rgt c) = false := by
        unfold up inE1 at hr ⊢; rw [dr] at hr ⊢; rw [flip_rgt]
        cases h1 : par (rgt c).lo <;> cases h2 : F (rgt c) <;> simp_all
      unfold wD wS; rw [hr, hfr]; decide
  have hw_other : ∀ k : Int, ∀ y : Int,
      (y ≠ c.2 ∨ (k ≠ c.1 ∧ k ≠ c.1 + 1)) → wD (flip F c) F ⟨.v, (k, y)⟩ = 0 := by
    intro k y hne
    apply wD_zero_of_eq
    have hin : inCellE c ⟨.v, (k, y)⟩ = false := by
      apply Bool.eq_false_iff.2
      intro ht
      rw [inCellE_iff] at ht
      rcases ht with h | h | h | h <;> cases h
      · rcases hne with hy | ⟨hk1, _⟩ <;> omega
      · rcases hne with hy | ⟨_, hk2⟩ <;> omega
    simp [flip, hin]
  obtain ⟨x', y'⟩ := c'
  let L : Int := -(V.bound : Int) - 2
  unfold D potFrom
  by_cases hlt : x' < L
  · rw [ite_eq_left hlt]
    have hneq : (x', y') ≠ c := by intro h; cases h; omega
    rw [ite_eq_right hneq]
  · rw [ite_eq_right hlt]
    by_cases hy : y' = c.2
    · by_cases hx1 : x' < c.1
      · have hneq : (x', y') ≠ c := by intro h; cases h; omega
        rw [ite_eq_right hneq]
        apply sumIntRange_zero
        intro k hk1 hk2
        exact hw_other k y' (Or.inr ⟨by omega, by omega⟩)
      · by_cases hx2 : x' = c.1
        · have heq : (x', y') = c := by obtain ⟨cx, cy⟩ := c; simp only at hx2 hy; subst hx2; subst hy; rfl
          rw [ite_eq_left heq]
          have hfn : ∀ k, L ≤ k → k < L + (Int.toNat (x' - L + 1) : Nat) →
              wD (flip F c) F ⟨.v, (k, y')⟩ =
                if k = c.1 then wD (flip F c) F (lft c) else 0 := by
            intro k hk1 hk2
            by_cases hk : k = c.1
            · rw [ite_eq_left hk]; have hp : (k, y') = c := by obtain ⟨cx, cy⟩ := c; simp only at hk hy; rw [hk, hy]
              rw [hp]; rfl
            · rw [ite_eq_right hk]; exact hw_other k y' (Or.inr ⟨hk, by omega⟩)
          have hsum_eq : ∀ (n : Nat),
              (∀ k, L ≤ k → k < L + n →
                wD (flip F c) F ⟨.v, (k, y')⟩ =
                  if k = c.1 then wD (flip F c) F (lft c) else 0) →
              sumIntRange L n (fun k => wD (flip F c) F ⟨.v, (k, y')⟩) =
              sumIntRange L n (fun k => if k = c.1 then wD (flip F c) F (lft c) else 0) := by
            intro n hfn'
            induction n with
            | zero => rfl
            | succ m ih =>
              simp only [sumIntRange]
              rw [ih (fun k a b => hfn' k a (by omega)), hfn' (L + m) (by omega) (by omega)]
          rw [hsum_eq _ hfn, sumIntRange_single L _ c.1 _ (by omega) (by omega), hwl]
        · have hneq : (x', y') ≠ c := by intro h; cases h; omega
          rw [ite_eq_right hneq]
          have hfn : ∀ k, L ≤ k → k < L + (Int.toNat (x' - L + 1) : Nat) →
              wD (flip F c) F ⟨.v, (k, y')⟩ =
                (if k = c.1 then wD (flip F c) F (lft c) else 0) +
                (if k = c.1 + 1 then wD (flip F c) F (rgt c) else 0) := by
            intro k hk1 hk2
            by_cases hk1' : k = c.1
            · have hk2' : k ≠ c.1 + 1 := by omega
              rw [ite_eq_left hk1', ite_eq_right hk2']
              have hp : (k, y') = c := by obtain ⟨cx, cy⟩ := c; simp only at hk1' hy; rw [hk1', hy]
              rw [hp]; simp [lft]
            · by_cases hk2' : k = c.1 + 1
              · rw [ite_eq_right hk1', ite_eq_left hk2', hk2', hy]; simp [rgt]
              · rw [ite_eq_right hk1', ite_eq_right hk2', hw_other k y' (Or.inr ⟨hk1', hk2'⟩)]; omega
          have hsum_eq : ∀ (n : Nat),
              (∀ k, L ≤ k → k < L + n →
                wD (flip F c) F ⟨.v, (k, y')⟩ =
                  (if k = c.1 then wD (flip F c) F (lft c) else 0) +
                  (if k = c.1 + 1 then wD (flip F c) F (rgt c) else 0)) →
              sumIntRange L n (fun k => wD (flip F c) F ⟨.v, (k, y')⟩) =
              sumIntRange L n (fun k =>
                (if k = c.1 then wD (flip F c) F (lft c) else 0) +
                (if k = c.1 + 1 then wD (flip F c) F (rgt c) else 0)) := by
            intro n hfn'
            induction n with
            | zero => rfl
            | succ m ih =>
              simp only [sumIntRange]
              rw [ih (fun k a b => hfn' k a (by omega)), hfn' (L + m) (by omega) (by omega)]
          rw [hsum_eq _ hfn, sumIntRange_add,
              sumIntRange_single L _ c.1 _ (by omega) (by omega),
              sumIntRange_single L _ (c.1 + 1) _ (by omega) (by omega), hwr]
          omega
    · have hneq : (x', y') ≠ c := by intro h; cases h; exact hy rfl
      rw [ite_eq_right hneq]
      apply sumIntRange_zero
      intro k _ _
      exact hw_other k y' (Or.inl hy)

/-! ## Section 4: Strict arc potential `Φ` for 0, 1, and 2 inner degree-1 vertices -/

/-- Decidable check for `IsCell V c`. -/
def isCellB (V : GridSet) (c : Pt) : Bool :=
  V.mem c && V.mem (c.1 + 1, c.2) && V.mem (c.1, c.2 + 1) && V.mem (c.1 + 1, c.2 + 1)

theorem isCellB_iff (V : GridSet) (c : Pt) : isCellB V c = true ↔ IsCell V c := by
  unfold isCellB IsCell
  cases V.mem c <;> cases V.mem (c.1 + 1, c.2) <;>
    cases V.mem (c.1, c.2 + 1) <;> cases V.mem (c.1 + 1, c.2 + 1) <;> simp

/-- Decidable check for `Interior V e`. -/
def isInteriorB (V : GridSet) (e : Edge) : Bool :=
  isCellB V e.hi && isCellB V e.lo

theorem isInteriorB_iff (V : GridSet) (e : Edge) : isInteriorB V e = true ↔ Interior V e := by
  unfold isInteriorB Interior
  rw [Bool.and_eq_true, isCellB_iff, isCellB_iff]

/-- Decidable check for `Inner V p`. -/
def isInnerB (V : GridSet) (p : Pt) : Bool :=
  isCellB V (p.1 - 1, p.2 - 1) && isCellB V (p.1, p.2 - 1) &&
  isCellB V (p.1 - 1, p.2) && isCellB V p

theorem isInnerB_iff (V : GridSet) (p : Pt) : isInnerB V p = true ↔ Inner V p := by
  unfold isInnerB Inner
  simp only [Bool.and_eq_true, isCellB_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Interior-restricted arc weight `wC`. -/
def wC (V : GridSet) (F : EdgeSet) (e : Edge) : Int :=
  if isInteriorB V e then wS F e else 0

theorem inner_interior {V : GridSet} {p : Pt} (h : Inner V p) :
    Interior V (eD p) ∧ Interior V (eR p) ∧ Interior V (eL p) ∧ Interior V (eU p) := by
  obtain ⟨x, y⟩ := p
  rcases h with ⟨h1, h2, h3, h4⟩
  simp only [Interior, eD, eR, eL, eU, Edge.hi, Edge.lo]
  exact ⟨⟨h2, h1⟩, ⟨h4, h2⟩, ⟨h3, h1⟩, ⟨h4, h3⟩⟩

theorem wC_defect_inner {V : GridSet} {F : EdgeSet} {p : Pt} (hp : Inner V p) :
    defect (wC V F) p = defect (wS F) p := by
  obtain ⟨i1, i2, i3, i4⟩ := inner_interior hp
  unfold defect wC
  rw [(isInteriorB_iff V _).2 i1, (isInteriorB_iff V _).2 i2,
      (isInteriorB_iff V _).2 i3, (isInteriorB_iff V _).2 i4]
  simp

theorem wC_defect_deg2 {V : GridSet} {F : EdgeSet} {p : Pt}
    (hp : Inner V p) (hd : deg F p = 2) : defect (wC V F) p = 0 := by
  rw [wC_defect_inner hp, wS_defect_eq, hd]
  cases par p <;> decide

theorem wC_defect_deg1 {V : GridSet} {F : EdgeSet} {p : Pt}
    (hp : Inner V p) (hd : deg F p = 1) :
    defect (wC V F) p = 2 ∨ defect (wC V F) p = -2 := by
  rw [wC_defect_inner hp, wS_defect_eq, hd]
  cases par p <;> simp

/-- Unit flow along edge `e` from `e.p` to `e.q`. -/
def uf (e : Edge) (g : Edge) : Int :=
  if g = e then (if e.d = .h then 1 else -1) else 0

theorem defect_uf (e : Edge) (p : Pt) :
    defect (uf e) p = (if p = e.p then 1 else 0) - (if p = e.q then 1 else 0) := by
  obtain ⟨d, x, y⟩ := e
  obtain ⟨a, b⟩ := p
  cases d
  · unfold defect uf eD eR eL eU Edge.q
    have h1 : (⟨.v, (a, b - 1)⟩ : Edge) ≠ ⟨.h, (x, y)⟩ := by intro h; cases h
    have h2 : (⟨.v, (a, b)⟩ : Edge) ≠ ⟨.h, (x, y)⟩ := by intro h; cases h
    have h3 : (⟨.h, (a, b)⟩ : Edge) = ⟨.h, (x, y)⟩ ↔ a = x ∧ b = y := by
      constructor; · intro h; cases h; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have h4 : (⟨.h, (a - 1, b)⟩ : Edge) = ⟨.h, (x, y)⟩ ↔ a = x + 1 ∧ b = y := by
      constructor; · intro h; cases h; omega
      · rintro ⟨h1', h2'⟩; congr 1; ext <;> omega
    have h5 : (a, b) = (x, y) ↔ a = x ∧ b = y := by simp
    have h6 : (a, b) = (x + 1, y) ↔ a = x + 1 ∧ b = y := by simp
    simp only [h1, h2, h3, h4, h5, h6, ite_false, ite_true]
    by_cases c1 : a = x ∧ b = y
    · have c2 : ¬ (a = x + 1 ∧ b = y) := by omega
      simp [c1]
    · by_cases c2 : a = x + 1 ∧ b = y
      · simp [c2]
      · simp [c1, c2]
  · unfold defect uf eD eR eL eU Edge.q
    have h1 : (⟨.h, (a, b)⟩ : Edge) ≠ ⟨.v, (x, y)⟩ := by intro h; cases h
    have h2 : (⟨.h, (a - 1, b)⟩ : Edge) ≠ ⟨.v, (x, y)⟩ := by intro h; cases h
    have h3 : (⟨.v, (a, b)⟩ : Edge) = ⟨.v, (x, y)⟩ ↔ a = x ∧ b = y := by
      constructor; · intro h; cases h; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have h4 : (⟨.v, (a, b - 1)⟩ : Edge) = ⟨.v, (x, y)⟩ ↔ a = x ∧ b = y + 1 := by
      constructor; · intro h; cases h; omega
      · rintro ⟨h1', h2'⟩; congr 1; ext <;> omega
    have h5 : (a, b) = (x, y) ↔ a = x ∧ b = y := by simp
    have h6 : (a, b) = (x, y + 1) ↔ a = x ∧ b = y + 1 := by simp
    have hnd : ¬ (Dir.v = Dir.h) := by intro h; cases h
    simp only [h1, h2, h3, h4, h5, h6, hnd, ite_false]
    by_cases c1 : a = x ∧ b = y
    · have hn : ¬ (y = y + 1) := by omega
      simp [c1, hn]
    · by_cases c2 : a = x ∧ b = y + 1
      · have hn : ¬ (y + 1 = y) := by omega
        simp [c2, hn]
      · simp [c1, c2]

/-- Two points joined by a non-interior unit edge. -/
def NIAdj (V : GridSet) (a b : Pt) : Prop :=
  ∃ e : Edge, ¬ Interior V e ∧ ((e.p = a ∧ e.q = b) ∨ (e.p = b ∧ e.q = a))

theorem niadj_symm {V : GridSet} {a b : Pt} (h : NIAdj V a b) : NIAdj V b a := by
  obtain ⟨e, he, h'⟩ := h; exact ⟨e, he, h'.symm⟩

theorem ni_reach_symm {V : GridSet} {a b : Pt} (h : RTC (NIAdj V) a b) : RTC (NIAdj V) b a := by
  induction h with
  | refl => exact .refl _
  | @tail _ _ _ hbc ih => exact RTC.head (niadj_symm hbc) ih

theorem niadj_of_edge {V : GridSet} (e : Edge) (he : ¬ IsCell V e.hi ∨ ¬ IsCell V e.lo) :
    NIAdj V e.p e.q :=
  ⟨e, fun hi => by rcases he with h | h; exact h hi.1; exact h hi.2, Or.inl ⟨rfl, rfl⟩⟩

/-- Every non-interior path from `a` to `O` yields a left-bounded flow with
    defect `+1` at `a`, `-1` at `O`, and `0` on all interior edges. -/
theorem flow_of_ni_reach {V : GridSet} {O a : Pt} (h : RTC (NIAdj V) a O) :
    ∃ (L : Int) (f : Edge → Int), LeftBound L f ∧
      (∀ e, Interior V e → f e = 0) ∧
      (∀ p, defect f p = (if p = a then 1 else 0) - (if p = O then 1 else 0)) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => 0, fun _ _ => rfl, fun _ _ => rfl, fun p => by simp [defect]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L, f, hL, hI, hD⟩ := ih
    obtain ⟨e, he, hends⟩ := hbc
    let L' : Int := min L e.p.1
    have hufL : ∀ g : Edge, g.p.1 < L' → uf e g = 0 := by
      intro g hg
      have hne : g ≠ e := by intro h; rw [h] at hg; omega
      unfold uf; exact ite_eq_right hne
    have hufI : ∀ g : Edge, Interior V g → uf e g = 0 := by
      intro g hg
      have hne : g ≠ e := by intro h; exact he (h ▸ hg)
      unfold uf; exact ite_eq_right hne
    rcases hends with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · refine ⟨L', fun g => f g + uf e g, ?_, ?_, ?_⟩
      · intro g hg; dsimp only; rw [hL g (by omega), hufL g hg]; omega
      · intro g hg; dsimp only; rw [hI g hg, hufI g hg]; omega
      · intro p
        have hlin : defect (fun g => f g + uf e g) p = defect f p + defect (uf e) p := by
          unfold defect; dsimp only; omega
        rw [hlin, hD p, defect_uf e p, hp, hq]; omega
    · refine ⟨L', fun g => f g - uf e g, ?_, ?_, ?_⟩
      · intro g hg; dsimp only; rw [hL g (by omega), hufL g hg]; omega
      · intro g hg; dsimp only; rw [hI g hg, hufI g hg]; omega
      · intro p
        have hlin : defect (fun g => f g - uf e g) p = defect f p - defect (uf e) p := by
          unfold defect; dsimp only; omega
        rw [hlin, hD p, defect_uf e p, hp, hq]; omega

/-- Vertical walk along a column strictly left of `V` uses only non-interior edges. -/
theorem ni_reach_col {V : GridSet} {x : Int} (hx : ∀ q : Pt, V.mem q = true → x < q.1)
    (y : Int) (n : Nat) : RTC (NIAdj V) (x, y) (x, y + n) := by
  induction n with
  | zero => simp; exact .refl _
  | succ k ih =>
    have hm : V.mem (x, y + k) = false := by
      cases h : V.mem (x, y + k)
      · rfl
      · have := hx (x, y + k) h; simp only at this; omega
    have hstep : NIAdj V (x, y + k) (x, y + k + 1) := by
      have h := niadj_of_edge (V := V) ⟨.v, (x, y + k)⟩
        (Or.inl (fun hc => by have h0 := hc.1; simp only [Edge.hi] at h0; rw [h0] at hm; cases hm))
      simpa [Edge.q] using h
    have heq : (y + (k + 1 : Nat) : Int) = y + k + 1 := by omega
    rw [heq]
    exact .tail ih hstep

theorem ni_reach_left {V : GridSet} {x1 y1 x2 y2 : Int}
    (h1 : ∀ q : Pt, V.mem q = true → x1 < q.1)
    (h2 : ∀ q : Pt, V.mem q = true → x2 < q.1) :
    RTC (NIAdj V) (x1, y1) (x2, y2) := by
  have hrow : ∀ (x y : Int) (n : Nat),
      (∀ q : Pt, V.mem q = true → x + n ≤ q.1) →
      RTC (NIAdj V) (x, y) (x + n, y) := by
    intro x y n
    induction n with
    | zero => intro _; simp; exact .refl _
    | succ k ih =>
      intro hlt
      have hm : V.mem (x + k, y) = false := by
        cases h : V.mem (x + k, y)
        · rfl
        · have := hlt (x + k, y) h; simp only at this; omega
      have hstep : NIAdj V (x + k, y) (x + k + 1, y) := by
        have h := niadj_of_edge (V := V) ⟨.h, (x + k, y)⟩
          (Or.inl (fun hc => by have h0 := hc.1; simp only [Edge.hi] at h0; rw [h0] at hm; cases hm))
        simpa [Edge.q] using h
      have heq : (x + (k + 1 : Nat) : Int) = x + k + 1 := by omega
      rw [heq]
      exact .tail (ih (fun q hq => by have := hlt q hq; omega)) hstep
  have hv : RTC (NIAdj V) (x1, y1) (x1, y2) := by
    by_cases hy : y1 ≤ y2
    · have := ni_reach_col h1 y1 (Int.toNat (y2 - y1))
      have heq : y1 + (Int.toNat (y2 - y1) : Nat) = y2 := by omega
      rw [heq] at this; exact this
    · have := ni_reach_col h1 y2 (Int.toNat (y1 - y2))
      have heq : y2 + (Int.toNat (y1 - y2) : Nat) = y1 := by omega
      rw [heq] at this; exact ni_reach_symm this
  have hh : RTC (NIAdj V) (x1, y2) (x2, y2) := by
    by_cases hx : x1 ≤ x2
    · have := hrow x1 y2 (Int.toNat (x2 - x1)) (fun q hq => by have := h2 q hq; omega)
      have heq : x1 + (Int.toNat (x2 - x1) : Nat) = x2 := by omega
      rw [heq] at this; exact this
    · have := hrow x2 y2 (Int.toNat (x1 - x2)) (fun q hq => by have := h1 q hq; omega)
      have heq : x2 + (Int.toNat (x1 - x2) : Nat) = x1 := by omega
      rw [heq] at this; exact ni_reach_symm this
  exact RTC.trans hv hh

/-- Horizontal walk along a row strictly below `V` uses only non-interior edges. -/
theorem ni_reach_below_row {V : GridSet} {y : Int} (hy : ∀ q : Pt, V.mem q = true → y < q.2)
    (x : Int) (n : Nat) : RTC (NIAdj V) (x, y) (x + n, y) := by
  induction n with
  | zero => simp; exact .refl _
  | succ k ih =>
    have hm : V.mem (x + k, y) = false := by
      cases h : V.mem (x + k, y)
      · rfl
      · have := hy (x + k, y) h; simp only at this; omega
    have hstep : NIAdj V (x + k, y) (x + k + 1, y) := by
      have h := niadj_of_edge (V := V) ⟨.h, (x + k, y)⟩
        (Or.inl (fun hc => by have h0 := hc.1; simp only [Edge.hi] at h0; rw [h0] at hm; cases hm))
      simpa [Edge.q] using h
    have heq : (x + (k + 1 : Nat) : Int) = x + k + 1 := by omega
    rw [heq]
    exact .tail ih hstep

/-- Two king-adjacent missing points are joined by 1 or 2 non-interior edges. -/
theorem ni_of_missAdj {V : GridSet} {a b : Pt} (h : MissAdj V a b) :
    RTC (NIAdj V) a b := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  rcases h with ⟨ha, hb, hx1, hx2, hy1, hy2⟩
  have hh : RTC (NIAdj V) (ax, ay) (bx, ay) := by
    by_cases hxeq : bx = ax
    · subst hxeq; exact .refl _
    · by_cases hxp : bx = ax + 1
      · subst hxp
        apply RTC.single
        have := niadj_of_edge (V := V) ⟨.h, (ax, ay)⟩
          (Or.inl (fun hc => by have h0 := hc.1; simp only [Edge.hi] at h0; rw [h0] at ha; cases ha))
        simpa [Edge.q] using this
      · have hxm : ax = bx + 1 := by omega
        subst hxm
        apply ni_reach_symm
        apply RTC.single
        have := niadj_of_edge (V := V) ⟨.h, (bx, ay)⟩
          (Or.inl (fun hc => by have h0 := hc.2.1; simp only [Edge.hi] at h0; rw [h0] at ha; cases ha))
        simpa [Edge.q] using this
  have hv : RTC (NIAdj V) (bx, ay) (bx, by') := by
    by_cases hyeq : by' = ay
    · subst hyeq; exact .refl _
    · by_cases hyp : by' = ay + 1
      · subst hyp
        apply RTC.single
        have := niadj_of_edge (V := V) ⟨.v, (bx, ay)⟩
          (Or.inl (fun hc => by have h0 := hc.2.2.1; simp only [Edge.hi] at h0; rw [h0] at hb; cases hb))
        simpa [Edge.q] using this
      · have hym : ay = by' + 1 := by omega
        subst hym
        apply ni_reach_symm
        apply RTC.single
        have := niadj_of_edge (V := V) ⟨.v, (bx, by')⟩
          (Or.inl (fun hc => by have h0 := hc.1; simp only [Edge.hi] at h0; rw [h0] at hb; cases hb))
        simpa [Edge.q] using this
  exact RTC.trans hh hv

/-- A non-inner point reaches any point `O = (L, 0)` strictly left of `V` via non-interior edges. -/
theorem ni_reach_far {V : GridSet} (hs : Solid V) {L : Int}
    (hL : ∀ q : Pt, V.mem q = true → L < q.1)
    {q : Pt} (hq : ¬ Inner V q) :
    RTC (NIAdj V) q (L, 0) := by
  -- Since `¬ Inner V q`, one of the 4 cells around `q` is not a cell, hence has a missing corner `m`
  -- at king distance ≤ 1 from `q`, and all edges around that non-cell are non-interior!
  obtain ⟨qx, qy⟩ := q
  have hcell : ∃ c : Pt, ¬ IsCell V c ∧
      (c = (qx - 1, qy - 1) ∨ c = (qx, qy - 1) ∨ c = (qx - 1, qy) ∨ c = (qx, qy)) := by
    unfold Inner at hq
    by_cases h1 : IsCell V (qx - 1, qy - 1)
    · by_cases h2 : IsCell V (qx, qy - 1)
      · by_cases h3 : IsCell V (qx - 1, qy)
        · by_cases h4 : IsCell V (qx, qy)
          · exact False.elim (hq ⟨h1, h2, h3, h4⟩)
          · exact ⟨(qx, qy), h4, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨(qx - 1, qy), h3, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨(qx, qy - 1), h2, Or.inr (Or.inl rfl)⟩
    · exact ⟨(qx - 1, qy - 1), h1, Or.inl rfl⟩
  obtain ⟨c, hnc, hpos⟩ := hcell
  -- All 4 corners of non-cell `c` are NIAdj-connected along the boundary of `c`!
  have hb : NIAdj V c (c.1 + 1, c.2) := by
    have := niadj_of_edge (V := V) (bot c) (Or.inl hnc)
    simpa [bot, Edge.q] using this
  have ht : NIAdj V (c.1, c.2 + 1) (c.1 + 1, c.2 + 1) := by
    have := niadj_of_edge (V := V) (top c) (Or.inr (by simpa [top, Edge.lo] using hnc))
    simpa [top, Edge.q] using this
  have hl : NIAdj V c (c.1, c.2 + 1) := by
    have := niadj_of_edge (V := V) (lft c) (Or.inl hnc)
    simpa [lft, Edge.q] using this
  have hr : NIAdj V (c.1 + 1, c.2) (c.1 + 1, c.2 + 1) := by
    have := niadj_of_edge (V := V) (rgt c) (Or.inr (by simpa [rgt, Edge.lo] using hnc))
    simpa [rgt, Edge.q] using this
  have hcorner_reach : ∀ a b : Pt,
      (a = c ∨ a = (c.1 + 1, c.2) ∨ a = (c.1, c.2 + 1) ∨ a = (c.1 + 1, c.2 + 1)) →
      (b = c ∨ b = (c.1 + 1, c.2) ∨ b = (c.1, c.2 + 1) ∨ b = (c.1 + 1, c.2 + 1)) →
      RTC (NIAdj V) a b := by
    have toC : ∀ p : Pt,
        (p = c ∨ p = (c.1 + 1, c.2) ∨ p = (c.1, c.2 + 1) ∨ p = (c.1 + 1, c.2 + 1)) →
        RTC (NIAdj V) p c := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact .refl _
      · exact RTC.single (niadj_symm hb)
      · exact RTC.single (niadj_symm hl)
      · exact RTC.trans (RTC.single (niadj_symm hr)) (RTC.single (niadj_symm hb))
    intro a b ha hb'
    exact RTC.trans (toC a ha) (ni_reach_symm (toC b hb'))
  have hq_corner : (qx, qy) = c ∨ (qx, qy) = (c.1 + 1, c.2) ∨
      (qx, qy) = (c.1, c.2 + 1) ∨ (qx, qy) = (c.1 + 1, c.2 + 1) := by
    rcases hpos with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hmiss : ∃ m : Pt, V.mem m = false ∧
      (m = c ∨ m = (c.1 + 1, c.2) ∨ m = (c.1, c.2 + 1) ∨ m = (c.1 + 1, c.2 + 1)) := by
    unfold IsCell at hnc
    cases h00 : V.mem c
    · exact ⟨c, h00, Or.inl rfl⟩
    · cases h10 : V.mem (c.1 + 1, c.2)
      · exact ⟨(c.1 + 1, c.2), h10, Or.inr (Or.inl rfl)⟩
      · cases h01 : V.mem (c.1, c.2 + 1)
        · exact ⟨(c.1, c.2 + 1), h01, Or.inr (Or.inr (Or.inl rfl))⟩
        · cases h11 : V.mem (c.1 + 1, c.2 + 1)
          · exact ⟨(c.1 + 1, c.2 + 1), h11, Or.inr (Or.inr (Or.inr rfl))⟩
          · exact False.elim (hnc ⟨h00, h10, h01, h11⟩)
  obtain ⟨m, hm, hm_corner⟩ := hmiss
  obtain ⟨b, hmb, hbleft⟩ := hs m hm
  have hni_mb : RTC (NIAdj V) m b := by
    clear hbleft
    induction hmb with
    | refl => exact .refl _
    | @tail _ _ _ hstep ih => exact RTC.trans ih (ni_of_missAdj hstep)
  exact RTC.trans (hcorner_reach (qx, qy) m hq_corner hm_corner)
    (RTC.trans hni_mb (ni_reach_left hbleft hL))

/-- List sum helper over finite lists. -/
def sumList {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 0) :
    sumList l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    omega

theorem sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_sub {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x - g x) = sumList l f - sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (a : α) (f : α → Int) :
    sumList l (fun x => if x = a then f x else 0) = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [sumList]
    by_cases hxa : x = a
    · subst hxa
      have hzero : sumList xs (fun y => if y = x then f y else 0) = 0 := by
        apply sumList_zero
        intro y hy
        have hne : y ≠ x := fun h => hnodup.1 (h ▸ hy)
        exact ite_eq_right hne
      rw [ite_eq_left rfl, hzero, ite_eq_left (by simp)]
      omega
    · have hne : a ≠ x := fun h => hxa h.symm
      rw [ite_eq_right hxa, ih hnodup.2]
      by_cases hmem : a ∈ xs
      · rw [ite_eq_left hmem, ite_eq_left (by simp [hmem])]; omega
      · rw [ite_eq_right hmem, ite_eq_right (by simp [hne, hmem])]; omega

/-- Integer interval `[lo, lo + len)` as a duplicate-free list. -/
def intList (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: intList (lo + 1) n

theorem mem_intList (lo : Int) (n : Nat) (x : Int) :
    x ∈ intList lo n ↔ lo ≤ x ∧ x < lo + n := by
  induction n generalizing lo with
  | zero =>
    simp only [intList, List.not_mem_nil, Int.ofNat_zero, Int.add_zero]
    constructor
    · intro h; cases h
    · intro ⟨h1, h2⟩; omega
  | succ k ih =>
    simp only [intList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨h1, h2⟩) <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : x = lo
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

theorem nodup_intList (lo : Int) (n : Nat) : (intList lo n).Nodup := by
  induction n generalizing lo with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [intList, List.nodup_cons]
    refine ⟨?_, ih (lo + 1)⟩
    rw [mem_intList]; omega

/-- All lattice points in the square `[-B, B] × [-B, B]`. -/
def boxPts (B : Nat) : List Pt :=
  (intList (-(B : Int)) (2 * B + 1)).flatMap fun x =>
    (intList (-(B : Int)) (2 * B + 1)).map fun y => (x, y)

theorem mem_boxPts (B : Nat) (p : Pt) :
    p ∈ boxPts B ↔ -(B : Int) ≤ p.1 ∧ p.1 ≤ (B : Int) ∧ -(B : Int) ≤ p.2 ∧ p.2 ≤ (B : Int) := by
  obtain ⟨x, y⟩ := p
  unfold boxPts
  simp only [List.mem_flatMap, List.mem_map, mem_intList]
  constructor
  · rintro ⟨x', ⟨hx1, hx2⟩, y', ⟨hy1, hy2⟩, heq⟩
    cases heq; omega
  · intro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨x, ⟨by omega, by omega⟩, y, ⟨by omega, by omega⟩, rfl⟩

theorem nodup_prod_list (xs ys : List Int) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map fun y => (x, y)).Nodup := by
  have hmap : ∀ x : Int, (ys.map fun y => (x, y)).Nodup := by
    intro x
    clear xs hx
    induction ys with
    | nil => exact List.nodup_nil
    | cons y ys ih =>
      rw [List.nodup_cons] at hy
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hy.2⟩
      simp only [List.mem_map]
      rintro ⟨y', hy', heq⟩
      cases heq
      exact hy.1 hy'
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hmap x, ih hx.2, ?_⟩
    intro p hp1 q hp2 hpq
    subst hpq
    simp only [List.mem_map] at hp1
    simp only [List.mem_flatMap, List.mem_map] at hp2
    obtain ⟨y, _, rfl⟩ := hp1
    obtain ⟨x', hx', y', _, heq⟩ := hp2
    cases heq
    exact hx.1 hx'

theorem nodup_boxPts (B : Nat) : (boxPts B).Nodup :=
  nodup_prod_list _ _ (nodup_intList _ _) (nodup_intList _ _)

/-- Telescoping identity: if `w` vanishes outside `[-B, B]^2`, the sum of `defect w`
    over `boxPts (B + 1)` is `0`. -/
theorem sum_defect_box (B : Nat) (w : Edge → Int)
    (hsupp : ∀ e : Edge,
      (e.p.1 < -(B : Int) ∨ (B : Int) < e.p.1 ∨ e.p.2 < -(B : Int) ∨ (B : Int) < e.p.2) →
      w e = 0) :
    sumList (boxPts (B + 1)) (defect w) = 0 := by
  -- Express as nested sum over `x` and `y` in `[-(B+1), B+1]`, where `eR - eL` telescopes in `x`
  -- and `eD - eU` telescopes in `y`!
  let lo : Int := -((B + 1 : Nat) : Int)
  let N : Nat := 2 * (B + 1) + 1
  have hflat : ∀ (f : Pt → Int),
      sumList (boxPts (B + 1)) f =
      sumList (intList lo N) (fun x => sumList (intList lo N) (fun y => f (x, y))) := by
    intro f
    unfold boxPts
    have hmap : ∀ (x : Int) (ys : List Int),
        sumList (ys.map (fun y => (x, y))) f = sumList ys (fun y => f (x, y)) := by
      intro x ys
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, sumList, ih]
    have hfm : ∀ (xs ys : List Int),
        sumList (xs.flatMap (fun x => ys.map (fun y => (x, y)))) f =
        sumList xs (fun x => sumList ys (fun y => f (x, y))) := by
      intro xs ys
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, sumList_append, hmap, sumList, ih]
    exact hfm _ _
  have htele_x : ∀ (g : Int → Int) (a : Int) (n : Nat),
      sumList (intList a n) (fun x => g x - g (x - 1)) = g (a + n - 1) - g (a - 1) := by
    intro g a n
    induction n generalizing a with
    | zero =>
      simp only [intList, sumList, Int.ofNat_zero, Int.add_zero]
      omega
    | succ k ih =>
      simp only [intList, sumList]
      rw [ih (a + 1)]
      have h1 : a + 1 - 1 = a := by omega
      have h2 : a + 1 + (k : Int) - 1 = a + ((k + 1 : Nat) : Int) - 1 := by omega
      rw [h1, h2]
      omega
  have htele_y : ∀ (g : Int → Int) (a : Int) (n : Nat),
      sumList (intList a n) (fun y => g (y - 1) - g y) = g (a - 1) - g (a + n - 1) := by
    intro g a n
    induction n generalizing a with
    | zero =>
      simp only [intList, sumList, Int.ofNat_zero, Int.add_zero]
      omega
    | succ k ih =>
      simp only [intList, sumList]
      rw [ih (a + 1)]
      have h1 : a + 1 - 1 = a := by omega
      have h2 : a + 1 + (k : Int) - 1 = a + ((k + 1 : Nat) : Int) - 1 := by omega
      rw [h1, h2]
      omega
  have hswap : ∀ (xs ys : List Int) (g : Int → Int → Int),
      sumList xs (fun x => sumList ys (fun y => g x y)) =
      sumList ys (fun y => sumList xs (fun x => g x y)) := by
    intro xs ys g
    induction xs with
    | nil =>
      simp only [sumList]
      symm
      exact sumList_zero ys _ (fun _ _ => rfl)
    | cons x xs ih =>
      simp only [sumList, ih]
      rw [← sumList_add]
  rw [hflat]
  have hsplit : sumList (intList lo N) (fun x => sumList (intList lo N) (fun y => defect w (x, y))) =
      sumList (intList lo N) (fun x => sumList (intList lo N) (fun y => w (eD (x, y)) - w (eU (x, y)))) +
      sumList (intList lo N) (fun x => sumList (intList lo N) (fun y => w (eR (x, y)) - w (eL (x, y)))) := by
    rw [← sumList_add]
    apply sumList_congr
    intro x _
    rw [← sumList_add]
    apply sumList_congr
    intro y _
    unfold defect; omega
  rw [hsplit]
  have h1 : sumList (intList lo N) (fun x => sumList (intList lo N) (fun y => w (eD (x, y)) - w (eU (x, y)))) = 0 := by
    apply sumList_zero
    intro x _
    have h := htele_y (fun y => w ⟨.v, (x, y)⟩) lo N
    change sumList (intList lo N) (fun y => w ⟨.v, (x, y - 1)⟩ - w ⟨.v, (x, y)⟩) = 0
    rw [h]
    have z1 : w ⟨.v, (x, lo - 1)⟩ = 0 := hsupp _ (Or.inr (Or.inr (Or.inl (by simp [lo]; omega))))
    have z2 : w ⟨.v, (x, lo + N - 1)⟩ = 0 := hsupp _ (Or.inr (Or.inr (Or.inr (by simp [lo, N]; omega))))
    rw [z1, z2]; omega
  have h2 : sumList (intList lo N) (fun x => sumList (intList lo N) (fun y => w (eR (x, y)) - w (eL (x, y)))) = 0 := by
    rw [hswap]
    apply sumList_zero
    intro y _
    have h := htele_x (fun x => w ⟨.h, (x, y)⟩) lo N
    change sumList (intList lo N) (fun x => w ⟨.h, (x, y)⟩ - w ⟨.h, (x - 1, y)⟩) = 0
    rw [h]
    have z1 : w ⟨.h, (lo + N - 1, y)⟩ = 0 := hsupp _ (Or.inr (Or.inl (by simp [lo, N]; omega)))
    have z2 : w ⟨.h, (lo - 1, y)⟩ = 0 := hsupp _ (Or.inl (by simp [lo]; omega))
    rw [z1, z2]; omega
  rw [h1, h2]; rfl

/-- Left slit edge predicate for vortex `(a, b)`. -/
def SlitE (a b : Int) (e : Edge) : Prop := e.d = .h ∧ e.p.2 = b ∧ e.p.1 < a

instance (a b : Int) (e : Edge) : Decidable (SlitE a b e) := by
  unfold SlitE; infer_instance

/-- Downward slit edge predicate for vortex `(a, b)`. -/
def SlitD (a b : Int) (e : Edge) : Prop := e.d = .v ∧ e.p.1 = a ∧ e.p.2 < b

instance (a b : Int) (e : Edge) : Decidable (SlitD a b e) := by
  unfold SlitD; infer_instance

def slitFL (a b L : Int) (e : Edge) : Int :=
  if e.d = .h ∧ e.p.2 = b ∧ L ≤ e.p.1 ∧ e.p.1 < a then -1 else 0

def slitFD (a b M : Int) (e : Edge) : Int :=
  if e.d = .v ∧ e.p.1 = a ∧ M ≤ e.p.2 ∧ e.p.2 < b then 1 else 0

theorem slitFL_defect {a b L : Int} (hL : L < a) (p : Pt) :
    defect (slitFL a b L) p = (if p = (a, b) then 1 else 0) - (if p = (L, b) then 1 else 0) := by
  obtain ⟨x, y⟩ := p
  unfold defect slitFL eD eR eL eU
  have h1 : ¬ (Dir.v = Dir.h) := by intro h; cases h
  simp only [h1, false_and, ite_false, true_and]
  by_cases hy : y = b
  · subst hy
    simp only [true_and]
    split <;> split <;> split <;> split <;> simp_all <;> omega
  · have hne1 : (x, y) ≠ (a, b) := by intro h; cases h; exact hy rfl
    have hne2 : (x, y) ≠ (L, b) := by intro h; cases h; exact hy rfl
    simp [hy, hne1, hne2]

theorem slitFD_defect {a b M : Int} (hM : M < b) (p : Pt) :
    defect (slitFD a b M) p = (if p = (a, b) then 1 else 0) - (if p = (a, M) then 1 else 0) := by
  obtain ⟨x, y⟩ := p
  unfold defect slitFD eD eR eL eU
  have h1 : ¬ (Dir.h = Dir.v) := by intro h; cases h
  simp only [h1, false_and, ite_false, true_and]
  by_cases hx : x = a
  · subst hx
    simp only [true_and]
    split <;> split <;> split <;> split <;> simp_all <;> omega
  · have hne1 : (x, y) ≠ (a, b) := by intro h; cases h; exact hx rfl
    have hne2 : (x, y) ≠ (a, M) := by intro h; cases h; exact hx rfl
    simp [hx, hne1, hne2]

theorem flowL_exists {V : GridSet} {L : Int} (hL : ∀ q : Pt, V.mem q = true → L < q.1)
    {a b : Int} (hv : V.mem (a, b) = true) :
    ∃ (Lb : Int) (F : Edge → Int), LeftBound Lb F ∧
      (∀ p, defect F p = (if p = (a, b) then 1 else 0) - (if p = (L, 0) then 1 else 0)) ∧
      (∀ e, Interior V e → F e = if SlitE a b e then -1 else 0) := by
  have hLa : L < a := hL (a, b) hv
  obtain ⟨L2, f2, hL2, hI2, hD2⟩ := flow_of_ni_reach (V := V) (O := (L, 0)) (a := (L, b))
    (ni_reach_left hL hL)
  refine ⟨min L L2, fun e => slitFL a b L e + f2 e, ?_, ?_, ?_⟩
  · intro e he
    dsimp only
    have h1 : slitFL a b L e = 0 := by unfold slitFL; exact ite_eq_right (by omega)
    rw [h1, hL2 e (by omega)]; omega
  · intro p
    have hlin : defect (fun e => slitFL a b L e + f2 e) p = defect (slitFL a b L) p + defect f2 p := by
      unfold defect; dsimp only; omega
    rw [hlin, slitFL_defect hLa p, hD2 p]; omega
  · intro e he
    dsimp only
    rw [hI2 e he]
    unfold slitFL SlitE
    by_cases h : e.d = .h ∧ e.p.2 = b ∧ e.p.1 < a
    · have hLe : L ≤ e.p.1 := by
        have := hL e.p he.1.1; omega
      rw [ite_eq_left ⟨h.1, h.2.1, hLe, h.2.2⟩, ite_eq_left h]; omega
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2⟩), ite_eq_right h]; omega

theorem flowD_exists {V : GridSet} {L : Int} (hL : ∀ q : Pt, V.mem q = true → L < q.1)
    {a b : Int} (hv : V.mem (a, b) = true) :
    ∃ (Lb : Int) (F : Edge → Int), LeftBound Lb F ∧
      (∀ p, defect F p = (if p = (a, b) then 1 else 0) - (if p = (L, 0) then 1 else 0)) ∧
      (∀ e, Interior V e → F e = if SlitD a b e then 1 else 0) := by
  let M : Int := -(V.bound : Int) - 1
  have hM : ∀ q : Pt, V.mem q = true → M < q.2 := fun q hq => by
    have := (V.bounded q hq).2.2.1; omega
  have hMb : M < b := hM (a, b) hv
  have hLa : L < a := hL (a, b) hv
  have hrow : RTC (NIAdj V) (a, M) (L, M) := by
    have h := ni_reach_below_row hM L (Int.toNat (a - L))
    have heq : L + (Int.toNat (a - L) : Nat) = a := by omega
    rw [heq] at h
    exact ni_reach_symm h
  obtain ⟨L2, f2, hL2, hI2, hD2⟩ := flow_of_ni_reach (V := V) (O := (L, 0)) (a := (a, M))
    (RTC.trans hrow (ni_reach_left hL hL))
  refine ⟨min a L2, fun e => slitFD a b M e + f2 e, ?_, ?_, ?_⟩
  · intro e he
    dsimp only
    have h1 : slitFD a b M e = 0 := by unfold slitFD; exact ite_eq_right (by omega)
    rw [h1, hL2 e (by omega)]; omega
  · intro p
    have hlin : defect (fun e => slitFD a b M e + f2 e) p = defect (slitFD a b M) p + defect f2 p := by
      unfold defect; dsimp only; omega
    rw [hlin, slitFD_defect hMb p, hD2 p]; omega
  · intro e he
    dsimp only
    rw [hI2 e he]
    unfold slitFD SlitD
    by_cases h : e.d = .v ∧ e.p.1 = a ∧ e.p.2 < b
    · have hMe : M ≤ e.p.2 := by
        have := hM e.p he.1.1; omega
      rw [ite_eq_left ⟨h.1, h.2.1, hMe, h.2.2⟩, ite_eq_left h]; omega
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2⟩), ite_eq_right h]; omega

def minList (f : Pt → Int) (acc : Int) : List Pt → Int
  | [] => acc
  | x :: xs => min (f x) (minList f acc xs)

theorem minList_le (f : Pt → Int) (acc : Int) (xs : List Pt) :
    minList f acc xs ≤ acc ∧ ∀ q ∈ xs, minList f acc xs ≤ f q := by
  induction xs with
  | nil => exact ⟨Int.le_refl _, fun _ h => by cases h⟩
  | cons x xs ih =>
    simp only [minList]
    refine ⟨by omega, ?_⟩
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq
    · omega
    · have := ih.2 q hq; omega

/-- Unified two-slit height theorem (handles 0, 1, or 2 inner degree-1 vertices at once,
    with `δ₁, δ₂ ∈ {-2, 0, 2}`). -/
theorem height2_general {V : GridSet} {F : EdgeSet} (hs : Solid V)
    {v1 v2 : Pt} (h12 : v1 ≠ v2)
    (hd12 : ∀ p, Inner V p → deg F p = 1 ∨ deg F p = 2)
    (hdeg : ∀ p, Inner V p → p ≠ v1 → p ≠ v2 → deg F p = 2)
    {L : Int} (hL : ∀ q : Pt, V.mem q = true → L < q.1)
    {L1 L2 : Int} {F1 F2 : Edge → Int}
    (hL1 : LeftBound L1 F1) (hL2 : LeftBound L2 F2)
    (hD1 : ∀ p, Inner V v1 → defect F1 p = (if p = v1 then 1 else 0) - (if p = (L, 0) then 1 else 0))
    (hD2 : ∀ p, Inner V v2 → defect F2 p = (if p = v2 then 1 else 0) - (if p = (L, 0) then 1 else 0)) :
    ∃ (τ : Pt → Int) (δ1 δ2 : Int),
      (δ1 = 2 ∨ δ1 = 0 ∨ δ1 = -2) ∧ (δ2 = 2 ∨ δ2 = 0 ∨ δ2 = -2) ∧
      (¬ Inner V v1 → δ1 = 0) ∧ (¬ Inner V v2 → δ2 = 0) ∧
      ∀ e, Interior V e → τ e.hi - τ e.lo = wS F e - δ1 * F1 e - δ2 * F2 e := by
  let w := wC V F
  let B := V.bound + 1
  let T := boxPts (B + 1)
  let O : Pt := (L, 0)
  have hT_nodup : T.Nodup := nodup_boxPts (B + 1)
  have hmemT : ∀ p : Pt, V.mem p = true → p ∈ T := by
    intro p hp
    rw [mem_boxPts]
    have hb := V.bounded p hp
    omega
  have hw_supp : ∀ e : Edge,
      (e.p.1 < -(B : Int) ∨ (B : Int) < e.p.1 ∨ e.p.2 < -(B : Int) ∨ (B : Int) < e.p.2) →
      w e = 0 := by
    intro e hout
    unfold w wC
    cases hi : isInteriorB V e
    · rfl
    · have hInt := (isInteriorB_iff V e).1 hi
      have hb := V.bounded e.p hInt.1.1
      omega
  have hw_def_zero : ∀ p : Pt, p ∉ T → defect w p = 0 := by
    intro p hp
    have hout : ∀ e : Edge, (e = eD p ∨ e = eR p ∨ e = eL p ∨ e = eU p) → w e = 0 := by
      intro e he
      apply hw_supp
      have hnot : ¬ (-(B + 1 : Nat) ≤ p.1 ∧ p.1 ≤ (B + 1 : Nat) ∧
                     -(B + 1 : Nat) ≤ p.2 ∧ p.2 ≤ (B + 1 : Nat)) := by
        intro h; exact hp ((mem_boxPts (B + 1) p).2 h)
      rcases he with rfl | rfl | rfl | rfl <;> simp [eD, eR, eL, eU] <;> omega
    unfold defect
    rw [hout _ (Or.inl rfl), hout _ (Or.inr (Or.inl rfl)),
        hout _ (Or.inr (Or.inr (Or.inl rfl))), hout _ (Or.inr (Or.inr (Or.inr rfl)))]
    omega
  have hsum : sumList T (defect w) = 0 := sum_defect_box B w hw_supp
  let δ1 : Int := if isInnerB V v1 then defect w v1 else 0
  let δ2 : Int := if isInnerB V v2 then defect w v2 else 0
  have hδ1 : δ1 = 2 ∨ δ1 = 0 ∨ δ1 = -2 := by
    unfold δ1
    cases h : isInnerB V v1
    · exact Or.inr (Or.inl rfl)
    · have hin := (isInnerB_iff V v1).1 h
      rcases hd12 v1 hin with hd1 | hd2
      · rcases wC_defect_deg1 hin hd1 with h' | h'
        · exact Or.inl (by simpa [w] using h')
        · exact Or.inr (Or.inr (by simpa [w] using h'))
      · exact Or.inr (Or.inl (by simpa [w] using wC_defect_deg2 hin hd2))
  have hδ2 : δ2 = 2 ∨ δ2 = 0 ∨ δ2 = -2 := by
    unfold δ2
    cases h : isInnerB V v2
    · exact Or.inr (Or.inl rfl)
    · have hin := (isInnerB_iff V v2).1 h
      rcases hd12 v2 hin with hd1 | hd2
      · rcases wC_defect_deg1 hin hd1 with h' | h'
        · exact Or.inl (by simpa [w] using h')
        · exact Or.inr (Or.inr (by simpa [w] using h'))
      · exact Or.inr (Or.inl (by simpa [w] using wC_defect_deg2 hin hd2))
  have hδ1_ni : ¬ Inner V v1 → δ1 = 0 := by
    intro h; unfold δ1; have hf : isInnerB V v1 = false := by
      cases hb : isInnerB V v1; rfl; exact False.elim (h ((isInnerB_iff V v1).1 hb))
    simp [hf]
  have hδ2_ni : ¬ Inner V v2 → δ2 = 0 := by
    intro h; unfold δ2; have hf : isInnerB V v2 = false := by
      cases hb : isInnerB V v2; rfl; exact False.elim (h ((isInnerB_iff V v2).1 hb))
    simp [hf]
  -- Choose a non-interior flow from every non-inner point `q` to `O = (L, 0)`.
  have hflow_ex : ∀ q : Pt, ∃ (Lq : Int) (fq : Edge → Int), LeftBound Lq fq ∧
      (∀ e, Interior V e → fq e = 0) ∧
      (∀ p, defect fq p = if isInnerB V q then 0 else
        (if p = q then 1 else 0) - (if p = O then 1 else 0)) := by
    intro q
    cases hq : isInnerB V q
    · have hni : ¬ Inner V q := fun hin => by rw [(isInnerB_iff V q).2 hin] at hq; cases hq
      obtain ⟨Lq, fq, hLq, hIq, hDq⟩ := flow_of_ni_reach (ni_reach_far hs hL hni)
      exact ⟨Lq, fq, hLq, hIq, fun p => by simp [hDq p, O]⟩
    · exact ⟨0, fun _ => 0, fun _ _ => rfl, fun _ _ => rfl, fun p => by simp [defect]⟩
  -- Extract functions using Classical.choose.
  let Lq : Pt → Int := fun q => Classical.choose (hflow_ex q)
  let FF : Pt → Edge → Int := fun q => Classical.choose (Classical.choose_spec (hflow_ex q))
  have hFF_spec : ∀ q, LeftBound (Lq q) (FF q) ∧
      (∀ e, Interior V e → FF q e = 0) ∧
      (∀ p, defect (FF q) p = if isInnerB V q then 0 else
        (if p = q then 1 else 0) - (if p = O then 1 else 0)) :=
    fun q => Classical.choose_spec (Classical.choose_spec (hflow_ex q))
  let Lall : Int := minList Lq (min (-(B : Int)) (min L1 L2)) T
  have hLall_spec := minList_le Lq (min (-(B : Int)) (min L1 L2)) T
  let β : Edge → Int := fun e => sumList T (fun q => defect w q * FF q e)
  let g : Edge → Int := fun e => w e - β e - δ1 * F1 e - δ2 * F2 e
  have hLg : LeftBound Lall g := by
    intro e he
    have hw0 : w e = 0 := hw_supp e (Or.inl (by omega))
    have hβ0 : β e = 0 := by
      apply sumList_zero
      intro q hq
      have hle := hLall_spec.2 q hq
      rw [(hFF_spec q).1 e (by omega)]; simp
    have hF10 : F1 e = 0 := hL1 e (by omega)
    have hF20 : F2 e = 0 := hL2 e (by omega)
    simp only [g, hw0, hβ0, hF10, hF20]; omega
  have hβI : ∀ e, Interior V e → β e = 0 := by
    intro e he
    apply sumList_zero
    intro q _
    rw [(hFF_spec q).2.1 e he]; simp
  have hdefβ : ∀ p, defect β p = sumList T (fun q => defect w q * defect (FF q) p) := by
    intro p
    unfold defect β
    rw [← sumList_add, ← sumList_sub, ← sumList_sub]
    apply sumList_congr
    intro q _
    simp only [defect, Int.mul_sub, Int.mul_add]
  have hbal : Balanced g := by
    intro p
    have hg : defect g p = defect w p - defect β p - δ1 * defect F1 p - δ2 * defect F2 p := by
      unfold defect g
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add]
      omega
    rw [hg, hdefβ]
    let X : Pt → Int := fun q => (if p = q then 1 else 0) - (if p = O then 1 else 0)
    have hD1' : δ1 * defect F1 p = δ1 * X v1 := by
      by_cases hv1 : Inner V v1
      · rw [hD1 p hv1]
      · rw [hδ1_ni hv1]; simp
    have hD2' : δ2 * defect F2 p = δ2 * X v2 := by
      by_cases hv2 : Inner V v2
      · rw [hD2 p hv2]
      · rw [hδ2_ni hv2]; simp
    rw [hD1', hD2']
    have hterm : ∀ q ∈ T,
        defect w q * defect (FF q) p =
        defect w q * X q -
        (if q = v1 then δ1 * X q else 0) -
        (if q = v2 then δ2 * X q else 0) := by
      intro q _
      rw [(hFF_spec q).2.2 p]
      cases hq : isInnerB V q
      · have hni : ¬ Inner V q := fun hin => by rw [(isInnerB_iff V q).2 hin] at hq; cases hq
        have hq1 : (if q = v1 then δ1 * X q else 0) = 0 := by
          by_cases h : q = v1; subst h; rw [ite_eq_left rfl, hδ1_ni hni]; simp; exact ite_eq_right h
        have hq2 : (if q = v2 then δ2 * X q else 0) = 0 := by
          by_cases h : q = v2; subst h; rw [ite_eq_left rfl, hδ2_ni hni]; simp; exact ite_eq_right h
        rw [hq1, hq2]; simp [X]
      · have hin := (isInnerB_iff V q).1 hq
        by_cases hq1 : q = v1
        · subst hq1
          have hne2 : q ≠ v2 := h12
          rw [ite_eq_left rfl, ite_eq_right hne2]
          simp only [δ1, hq, ite_true]; omega
        · by_cases hq2 : q = v2
          · subst hq2
            rw [ite_eq_right hq1, ite_eq_left rfl]
            simp only [δ2, hq, ite_true]; omega
          · rw [ite_eq_right hq1, ite_eq_right hq2]
            have hd0 : defect w q = 0 := wC_defect_deg2 hin (hdeg q hin hq1 hq2)
            simp [hd0]
    rw [sumList_congr T _ _ hterm, sumList_sub, sumList_sub]
    rw [sumList_ite_eq T hT_nodup v1 (fun q => δ1 * X q)]
    rw [sumList_ite_eq T hT_nodup v2 (fun q => δ2 * X q)]
    have hv1_term : (if v1 ∈ T then δ1 * X v1 else 0) = δ1 * X v1 := by
      by_cases h : v1 ∈ T
      · exact ite_eq_left h
      · rw [ite_eq_right h]
        have hni : ¬ Inner V v1 := fun hin => h (hmemT v1 hin.2.2.2.1)
        rw [hδ1_ni hni]; simp
    have hv2_term : (if v2 ∈ T then δ2 * X v2 else 0) = δ2 * X v2 := by
      by_cases h : v2 ∈ T
      · exact ite_eq_left h
      · rw [ite_eq_right h]
        have hni : ¬ Inner V v2 := fun hin => h (hmemT v2 hin.2.2.2.1)
        rw [hδ2_ni hni]; simp
    rw [hv1_term, hv2_term]
    have hXsum : sumList T (fun q => defect w q * X q) =
        (if p ∈ T then defect w p else 0) - sumList T (defect w) * (if p = O then 1 else 0) := by
      have hcongr : ∀ q ∈ T,
          defect w q * X q =
          (if q = p then defect w q else 0) - defect w q * (if p = O then 1 else 0) := by
        intro q _
        simp only [X]
        rw [Int.mul_sub]
        by_cases hqp : q = p
        · subst hqp; simp
        · have hne : p ≠ q := fun h => hqp h.symm
          simp [hqp, hne]
      rw [sumList_congr T _ _ hcongr, sumList_sub, sumList_ite_eq T hT_nodup p (defect w),
          sumList_mul_right]
    rw [hXsum, hsum]
    by_cases hpT : p ∈ T
    · rw [ite_eq_left hpT]; omega
    · rw [ite_eq_right hpT, hw_def_zero p hpT]; omega
  refine ⟨potFrom Lall g, δ1, δ2, hδ1, hδ2, hδ1_ni, hδ2_ni, ?_⟩
  intro e he
  rw [potFrom_jump hLg hbal e]
  simp only [g, w, wC, (isInteriorB_iff V e).2 he, ite_true, hβI e he]
  omega

/-- Side sign: `+1` for top/right, `-1` for bottom/left. -/
def sgnS : Side → Int
  | .t => 1
  | .r => 1
  | .b => -1
  | .l => -1

theorem tau_step {V : GridSet} {F : EdgeSet} {τ : Pt → Int} {K : Edge → Int}
    (hj : ∀ e, Interior V e → τ e.hi - τ e.lo = wS F e + K e)
    (c : Pt) (s : Side) (hc : IsCell V c) (hc' : IsCell V (nb c s)) :
    τ (nb c s) - τ c = (if outArc F c s then 1 else -1) + sgnS s * K (sideEdge c s) := by
  obtain ⟨x, y⟩ := c
  cases s
  · have he : Interior V (bot (x, y)) := ⟨hc, by simpa [bot, Edge.lo, nb] using hc'⟩
    have h := hj _ he
    simp only [bot, Edge.hi, Edge.lo, wS] at h
    simp only [nb, outArc, bot, sgnS, sideEdge]
    by_cases hu : up F ⟨.h, (x, y)⟩ = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at h ⊢; omega
    · have hf : up F ⟨.h, (x, y)⟩ = false := Bool.eq_false_iff.2 hu
      simp only [hf, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at h ⊢; omega
  · have he : Interior V (top (x, y)) :=
      ⟨by simpa [top, Edge.hi, nb] using hc', by simpa [top, Edge.lo] using hc⟩
    have h := hj _ he
    have hlo : (top (x, y)).lo = (x, y) := by simp [top, Edge.lo]
    rw [hlo] at h
    simp only [top, Edge.hi, wS] at h
    simp only [nb, outArc, top, sgnS, sideEdge]
    by_cases hu : up F ⟨.h, (x, y + 1)⟩ = true
    · simp only [hu, ite_true] at h ⊢; omega
    · simp only [hu] at h ⊢; omega
  · have he : Interior V (lft (x, y)) := ⟨hc, by simpa [lft, Edge.lo, nb] using hc'⟩
    have h := hj _ he
    simp only [lft, Edge.hi, Edge.lo, wS] at h
    simp only [nb, outArc, lft, sgnS, sideEdge]
    by_cases hu : up F ⟨.v, (x, y)⟩ = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at h ⊢; omega
    · have hf : up F ⟨.v, (x, y)⟩ = false := Bool.eq_false_iff.2 hu
      simp only [hf, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at h ⊢; omega
  · have he : Interior V (rgt (x, y)) :=
      ⟨by simpa [rgt, Edge.hi, nb] using hc', by simpa [rgt, Edge.lo] using hc⟩
    have h := hj _ he
    have hlo : (rgt (x, y)).lo = (x, y) := by simp [rgt, Edge.lo]
    rw [hlo] at h
    simp only [rgt, Edge.hi, wS] at h
    simp only [nb, outArc, rgt, sgnS, sideEdge]
    by_cases hu : up F ⟨.v, (x + 1, y)⟩ = true
    · simp only [hu, ite_true] at h ⊢; omega
    · simp only [hu] at h ⊢; omega

def kL (a b : Int) (c : Pt) : Side → Int
  | .t => if c.1 < a ∧ c.2 + 1 = b then 1 else 0
  | .b => if c.1 < a ∧ c.2 = b then -1 else 0
  | _ => 0

def kD (a b : Int) (c : Pt) : Side → Int
  | .l => if c.1 = a ∧ c.2 < b then 1 else 0
  | .r => if c.1 + 1 = a ∧ c.2 < b then -1 else 0
  | _ => 0

theorem kL_eq (a b : Int) (c : Pt) (s : Side) :
    sgnS s * (if SlitE a b (sideEdge c s) then 1 else 0) = kL a b c s := by
  obtain ⟨x, y⟩ := c
  cases s <;> simp only [sgnS, kL, sideEdge, SlitE, bot, top, lft, rgt] <;>
    (repeat split) <;> simp_all <;> omega

theorem kD_eq (a b : Int) (c : Pt) (s : Side) :
    sgnS s * (if SlitD a b (sideEdge c s) then -1 else 0) = kD a b c s := by
  obtain ⟨x, y⟩ := c
  cases s <;> simp only [sgnS, kD, sideEdge, SlitD, bot, top, lft, rgt] <;>
    (repeat split) <;> simp_all <;> omega

/-- Three-sector labels for two vortices (different rows or common row). -/
def labD (a b : Int) (c : Pt) : Int := if b ≤ c.2 then 3 else if c.1 ≤ a - 1 then 1 else 2
def labU (a b : Int) (c : Pt) : Int := if c.2 ≤ b - 1 then 1 else if a ≤ c.1 then 2 else 3
def labL (a b : Int) (c : Pt) : Int := if a ≤ c.1 then 1 else if b ≤ c.2 then 2 else 0
def labR (a b : Int) (c : Pt) : Int := if c.1 ≤ a - 1 then 2 else if c.2 ≤ b - 1 then 0 else 1

theorem geo_rows_gen (a1 b1 a2 b2 x y μ1 μ2 : Int) (hb : b1 < b2)
    (hμ1 : μ1 = 1 ∨ μ1 = 0 ∨ μ1 = -1) (hμ2 : μ2 = 1 ∨ μ2 = 0 ∨ μ2 = -1) (s : Side) :
    1 ≤ 3 * (1 - 2 * μ1 * kL a1 b1 (x, y) s - 2 * μ2 * kL a2 b2 (x, y) s) +
      2 * μ1 * (labD a1 b1 (nb (x, y) s) - labD a1 b1 (x, y)) +
      2 * μ2 * (labU a2 b2 (nb (x, y) s) - labU a2 b2 (x, y)) := by
  rcases hμ1 with rfl | rfl | rfl <;> rcases hμ2 with rfl | rfl | rfl <;> cases s <;>
    simp only [kL, labD, labU, nb] <;>
    (repeat split) <;> omega

theorem geo_same_gen (a1 a2 b x y μ1 μ2 : Int) (ha : a1 < a2)
    (hμ1 : μ1 = 1 ∨ μ1 = 0 ∨ μ1 = -1) (hμ2 : μ2 = 1 ∨ μ2 = 0 ∨ μ2 = -1) (s : Side) :
    1 ≤ 3 * (1 - 2 * μ1 * kL a1 b (x, y) s - 2 * μ2 * kD a2 b (x, y) s) +
      2 * μ1 * (labL a1 b (nb (x, y) s) - labL a1 b (x, y)) +
      2 * μ2 * (labR a2 b (nb (x, y) s) - labR a2 b (x, y)) := by
  rcases hμ1 with rfl | rfl | rfl <;> rcases hμ2 with rfl | rfl | rfl <;> cases s <;>
    simp only [kL, kD, labL, labR, nb] <;>
    (repeat split) <;> omega

theorem pot_of_step {V : GridSet} {F : EdgeSet} {τ : Pt → Int} {δ1 δ2 : Int}
    (hδ1 : δ1 = 2 ∨ δ1 = 0 ∨ δ1 = -2) (hδ2 : δ2 = 2 ∨ δ2 = 0 ∨ δ2 = -2)
    (k1 k2 : Pt → Side → Int) (l1 l2 : Pt → Int)
    (hstep : ∀ c s, IsCell V c → IsCell V (nb c s) →
      τ (nb c s) - τ c = (if outArc F c s then 1 else -1) + δ1 * k1 c s + δ2 * k2 c s)
    (hgeo : ∀ c s μ1 μ2, (μ1 = 1 ∨ μ1 = 0 ∨ μ1 = -1) → (μ2 = 1 ∨ μ2 = 0 ∨ μ2 = -1) →
      1 ≤ 3 * (1 - 2 * μ1 * k1 c s - 2 * μ2 * k2 c s) +
        2 * μ1 * (l1 (nb c s) - l1 c) + 2 * μ2 * (l2 (nb c s) - l2 c)) :
    ∃ Φ : Pt → Int, ∀ c s, IsCell V c → IsCell V (nb c s) →
      outArc F c s = true → Φ c < Φ (nb c s) := by
  let μ1 : Int := if δ1 = 2 then -1 else if δ1 = -2 then 1 else 0
  let μ2 : Int := if δ2 = 2 then -1 else if δ2 = -2 then 1 else 0
  have m1 : μ1 = 1 ∨ μ1 = 0 ∨ μ1 = -1 := by
    rcases hδ1 with rfl | rfl | rfl <;> simp [μ1]
  have m2 : μ2 = 1 ∨ μ2 = 0 ∨ μ2 = -1 := by
    rcases hδ2 with rfl | rfl | rfl <;> simp [μ2]
  have e1 : δ1 = -2 * μ1 := by rcases hδ1 with rfl | rfl | rfl <;> simp [μ1]
  have e2 : δ2 = -2 * μ2 := by rcases hδ2 with rfl | rfl | rfl <;> simp [μ2]
  refine ⟨fun c => 3 * τ c + 2 * μ1 * l1 c + 2 * μ2 * l2 c, ?_⟩
  intro c s hc hc' harc
  have hst := hstep c s hc hc'
  rw [harc, ite_eq_left rfl, e1, e2] at hst
  have hg := hgeo c s μ1 μ2 m1 m2
  have hlin : (3 * τ (nb c s) + 2 * μ1 * l1 (nb c s) + 2 * μ2 * l2 (nb c s)) -
      (3 * τ c + 2 * μ1 * l1 c + 2 * μ2 * l2 c) =
      3 * (τ (nb c s) - τ c) + 2 * μ1 * (l1 (nb c s) - l1 c) + 2 * μ2 * (l2 (nb c s) - l2 c) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
  have hmul : 3 * (τ (nb c s) - τ c) = 3 * (1 - 2 * μ1 * k1 c s - 2 * μ2 * k2 c s) := by
    rw [hst]
    congr 1
    rcases m1 with hm1 | hm1 | hm1 <;> rcases m2 with hm2 | hm2 | hm2 <;>
      rw [hm1, hm2] <;> omega
  dsimp only
  omega

/-- **Strict Arc Potential Theorem (0, 1, or 2 inner degree-1 vertices):**
    On any solid grid graph `V`, if `F` has degree `1` or `2` at every inner point
    and at most two inner points have degree `1`, then there is an integer potential `Φ`
    strictly increasing along every interior arc of `F`. -/
theorem exists_arc_potential {V : GridSet} {F : EdgeSet} (hs : Solid V)
    (hd12 : ∀ p, Inner V p → deg F p = 1 ∨ deg F p = 2)
    (hv : ∃ v1 v2 : Pt, ∀ p, Inner V p → p ≠ v1 → p ≠ v2 → deg F p = 2) :
    ∃ Φ : Pt → Int, ∀ c s, IsCell V c → IsCell V (nb c s) →
      outArc F c s = true → Φ c < Φ (nb c s) := by
  -- Ensure distinct `v1 ≠ v2`.
  have hv_ne : ∃ v1 v2 : Pt, v1 ≠ v2 ∧ ∀ p, Inner V p → p ≠ v1 → p ≠ v2 → deg F p = 2 := by
    obtain ⟨v1, v2, h⟩ := hv
    by_cases h12 : v1 = v2
    · refine ⟨v1, (v1.1 + 1, v1.2), ?_, ?_⟩
      · intro heq; have := congrArg Prod.fst heq; simp only at this; omega
      · intro p hp hne1 _; exact h p hp hne1 (h12 ▸ hne1)
    · exact ⟨v1, v2, h12, h⟩
  obtain ⟨v1, v2, h12, hdeg⟩ := hv_ne
  let L : Int := -(V.bound : Int) - 1
  have hL : ∀ q : Pt, V.mem q = true → L < q.1 := fun q hq => by
    have := (V.bounded q hq).1; omega
  -- Helper for different rows `b1 < b2`.
  have case_rows : ∀ (a1 b1 a2 b2 : Int), b1 < b2 →
      (∀ p, Inner V p → p ≠ (a1, b1) → p ≠ (a2, b2) → deg F p = 2) →
      ∃ Φ : Pt → Int, ∀ c s, IsCell V c → IsCell V (nb c s) →
        outArc F c s = true → Φ c < Φ (nb c s) := by
    intro a1 b1 a2 b2 hb hdeg'
    have hne : (a1, b1) ≠ (a2, b2) := by intro h; cases h; omega
    have hf1 : ∃ (L1 : Int) (F1 : Edge → Int), LeftBound L1 F1 ∧
        (∀ p, Inner V (a1, b1) → defect F1 p = (if p = (a1, b1) then 1 else 0) - (if p = (L, 0) then 1 else 0)) ∧
        (∀ e, Inner V (a1, b1) → Interior V e → F1 e = if SlitE a1 b1 e then -1 else 0) := by
      by_cases hin : Inner V (a1, b1)
      · obtain ⟨L1, F1, h1, h2, h3⟩ := flowL_exists hL hin.2.2.2.1
        exact ⟨L1, F1, h1, fun p _ => h2 p, fun e _ he => h3 e he⟩
      · exact ⟨0, fun _ => 0, fun _ _ => rfl, fun _ h => False.elim (hin h), fun _ h _ => False.elim (hin h)⟩
    have hf2 : ∃ (L2 : Int) (F2 : Edge → Int), LeftBound L2 F2 ∧
        (∀ p, Inner V (a2, b2) → defect F2 p = (if p = (a2, b2) then 1 else 0) - (if p = (L, 0) then 1 else 0)) ∧
        (∀ e, Inner V (a2, b2) → Interior V e → F2 e = if SlitE a2 b2 e then -1 else 0) := by
      by_cases hin : Inner V (a2, b2)
      · obtain ⟨L2, F2, h1, h2, h3⟩ := flowL_exists hL hin.2.2.2.1
        exact ⟨L2, F2, h1, fun p _ => h2 p, fun e _ he => h3 e he⟩
      · exact ⟨0, fun _ => 0, fun _ _ => rfl, fun _ h => False.elim (hin h), fun _ h _ => False.elim (hin h)⟩
    obtain ⟨L1, F1, hL1, hD1, hI1⟩ := hf1
    obtain ⟨L2, F2, hL2, hD2, hI2⟩ := hf2
    obtain ⟨τ, δ1, δ2, hδ1, hδ2, hni1, hni2, hj⟩ :=
      height2_general hs hne hd12 hdeg' hL hL1 hL2 hD1 hD2
    have hj' : ∀ e, Interior V e → τ e.hi - τ e.lo = wS F e +
        (δ1 * (if SlitE a1 b1 e then 1 else 0) + δ2 * (if SlitE a2 b2 e then 1 else 0)) := by
      intro e he
      rw [hj e he]
      have t1 : -(δ1 * F1 e) = δ1 * (if SlitE a1 b1 e then 1 else 0) := by
        by_cases hin : Inner V (a1, b1)
        · rw [hI1 e hin he]; split <;> omega
        · rw [hni1 hin]; simp
      have t2 : -(δ2 * F2 e) = δ2 * (if SlitE a2 b2 e then 1 else 0) := by
        by_cases hin : Inner V (a2, b2)
        · rw [hI2 e hin he]; split <;> omega
        · rw [hni2 hin]; simp
      omega
    refine pot_of_step (τ := τ) hδ1 hδ2 (kL a1 b1) (kL a2 b2) (labD a1 b1) (labU a2 b2) ?_
      (fun c s μ1 μ2 m1 m2 => geo_rows_gen a1 b1 a2 b2 c.1 c.2 μ1 μ2 hb m1 m2 s)
    intro c s hc hc'
    rw [tau_step hj' c s hc hc', Int.mul_add,
        ← Int.mul_assoc, Int.mul_comm (sgnS s) δ1, Int.mul_assoc, kL_eq a1 b1 c s,
        ← Int.mul_assoc, Int.mul_comm (sgnS s) δ2, Int.mul_assoc, kL_eq a2 b2 c s]
    omega
  -- Helper for common row `a1 < a2`.
  have case_same : ∀ (a1 a2 b : Int), a1 < a2 →
      (∀ p, Inner V p → p ≠ (a1, b) → p ≠ (a2, b) → deg F p = 2) →
      ∃ Φ : Pt → Int, ∀ c s, IsCell V c → IsCell V (nb c s) →
        outArc F c s = true → Φ c < Φ (nb c s) := by
    intro a1 a2 b ha hdeg'
    have hne : (a1, b) ≠ (a2, b) := by intro h; cases h; omega
    have hf1 : ∃ (L1 : Int) (F1 : Edge → Int), LeftBound L1 F1 ∧
        (∀ p, Inner V (a1, b) → defect F1 p = (if p = (a1, b) then 1 else 0) - (if p = (L, 0) then 1 else 0)) ∧
        (∀ e, Inner V (a1, b) → Interior V e → F1 e = if SlitE a1 b e then -1 else 0) := by
      by_cases hin : Inner V (a1, b)
      · obtain ⟨L1, F1, h1, h2, h3⟩ := flowL_exists hL hin.2.2.2.1
        exact ⟨L1, F1, h1, fun p _ => h2 p, fun e _ he => h3 e he⟩
      · exact ⟨0, fun _ => 0, fun _ _ => rfl, fun _ h => False.elim (hin h), fun _ h _ => False.elim (hin h)⟩
    have hf2 : ∃ (L2 : Int) (F2 : Edge → Int), LeftBound L2 F2 ∧
        (∀ p, Inner V (a2, b) → defect F2 p = (if p = (a2, b) then 1 else 0) - (if p = (L, 0) then 1 else 0)) ∧
        (∀ e, Inner V (a2, b) → Interior V e → F2 e = if SlitD a2 b e then 1 else 0) := by
      by_cases hin : Inner V (a2, b)
      · obtain ⟨L2, F2, h1, h2, h3⟩ := flowD_exists hL hin.2.2.2.1
        exact ⟨L2, F2, h1, fun p _ => h2 p, fun e _ he => h3 e he⟩
      · exact ⟨0, fun _ => 0, fun _ _ => rfl, fun _ h => False.elim (hin h), fun _ h _ => False.elim (hin h)⟩
    obtain ⟨L1, F1, hL1, hD1, hI1⟩ := hf1
    obtain ⟨L2, F2, hL2, hD2, hI2⟩ := hf2
    obtain ⟨τ, δ1, δ2, hδ1, hδ2, hni1, hni2, hj⟩ :=
      height2_general hs hne hd12 hdeg' hL hL1 hL2 hD1 hD2
    have hj' : ∀ e, Interior V e → τ e.hi - τ e.lo = wS F e +
        (δ1 * (if SlitE a1 b e then 1 else 0) + δ2 * (if SlitD a2 b e then -1 else 0)) := by
      intro e he
      rw [hj e he]
      have t1 : -(δ1 * F1 e) = δ1 * (if SlitE a1 b e then 1 else 0) := by
        by_cases hin : Inner V (a1, b)
        · rw [hI1 e hin he]; split <;> omega
        · rw [hni1 hin]; simp
      have t2 : -(δ2 * F2 e) = δ2 * (if SlitD a2 b e then -1 else 0) := by
        by_cases hin : Inner V (a2, b)
        · rw [hI2 e hin he]; split <;> omega
        · rw [hni2 hin]; simp
      omega
    refine pot_of_step (τ := τ) hδ1 hδ2 (kL a1 b) (kD a2 b) (labL a1 b) (labR a2 b) ?_
      (fun c s μ1 μ2 m1 m2 => geo_same_gen a1 a2 b c.1 c.2 μ1 μ2 ha m1 m2 s)
    intro c s hc hc'
    rw [tau_step hj' c s hc hc', Int.mul_add,
        ← Int.mul_assoc, Int.mul_comm (sgnS s) δ1, Int.mul_assoc, kL_eq a1 b c s,
        ← Int.mul_assoc, Int.mul_comm (sgnS s) δ2, Int.mul_assoc, kD_eq a2 b c s]
    omega
  obtain ⟨a1, b1⟩ := v1
  obtain ⟨a2, b2⟩ := v2
  by_cases hlt : b1 < b2
  · exact case_rows a1 b1 a2 b2 hlt hdeg
  · by_cases hgt : b2 < b1
    · exact case_rows a2 b2 a1 b1 hgt (fun p hp h2 h1 => hdeg p hp h1 h2)
    · have hbeq : b1 = b2 := by omega
      subst hbeq
      have hane : a1 ≠ a2 := fun h => h12 (by rw [h])
      by_cases halt : a1 < a2
      · exact case_same a1 a2 b1 halt hdeg
      · exact case_same a2 a1 b1 (by omega) (fun p hp h2 h1 => hdeg p hp h1 h2)

/-! ## Section 5: Main Ergodicity Theorems (Irreducibility of `F(V, d)` under single cell flips) -/

/-- One single-cell flip transition inside `V`. -/
def FlipStep (V : GridSet) (F F' : EdgeSet) : Prop :=
  ∃ c : Pt, IsCell V c ∧ Alt F c ∧ F' = flip F c

/-- Reachability by a finite sequence of single alternating-cell flips in `V`. -/
def FlipReach (V : GridSet) (F H : EdgeSet) : Prop :=
  RTC (FlipStep V) F H

/-- Arc antisymmetry across a shared cell side. -/
theorem outArc_nb_opp (F : EdgeSet) (c : Pt) (s : Side) :
    outArc F (nb c s) s.opp = !outArc F c s := by
  obtain ⟨x, y⟩ := c
  cases s
  · have h : top (x, y - 1) = bot (x, y) := by simp [top, bot]
    simp [nb, Side.opp, outArc, h]
  · have h : bot (x, y + 1) = top (x, y) := rfl
    simp [nb, Side.opp, outArc, h]
  · have h : rgt (x - 1, y) = lft (x, y) := by simp [rgt, lft]
    simp [nb, Side.opp, outArc, h]
  · have h : lft (x + 1, y) = rgt (x, y) := rfl
    simp [nb, Side.opp, outArc, h]

/-- Non-negative potential `mu`: sum of `|D(c)| / 2` over all points in the bounding box. -/
def sumNatList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumNatList xs f

def mu (V : GridSet) (F H : EdgeSet) : Nat :=
  sumNatList (boxPts (V.bound + 1)) (fun c => (D V F H c).natAbs / 2)

theorem sumNatList_strict_dec {α : Type} (l : List α) (hnodup : l.Nodup)
    (f g : α → Nat) (c : α) (hc : c ∈ l)
    (hdec : g c < f c) (hrest : ∀ x, x ≠ c → g x = f x) :
    sumNatList l g < sumNatList l f := by
  induction l with
  | nil => cases hc
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [sumNatList]
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · have htail : sumNatList xs g = sumNatList xs f := by
        clear ih hdec
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          simp only [sumNatList]
          have hne : y ≠ c := fun h => hnodup.1 (h ▸ by simp)
          rw [hrest y hne, ihy ⟨fun h => hnodup.1 (by simp [h]), (List.nodup_cons.1 hnodup.2).2⟩]
      omega
    · have hne : x ≠ c := fun h => hnodup.1 (h ▸ hmem)
      rw [hrest x hne]
      have hsub := ih hnodup.2 hmem
      omega

theorem exists_max_on (l : List Pt) (hne : l ≠ []) (f : Pt → Int) :
    ∃ m ∈ l, ∀ x ∈ l, f x ≤ f m := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, by simp, fun y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; exact Int.le_refl _
    | cons y ys =>
      obtain ⟨m, hm, hmax⟩ := ih (by intro h; cases h)
      by_cases hxm : f x ≤ f m
      · refine ⟨m, by simp [hm], fun z hz => ?_⟩
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hxm
        · exact hmax z hz
      · refine ⟨x, by simp, fun z hz => ?_⟩
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Int.le_refl _
        · have := hmax z hz; omega

theorem exists_min_on (l : List Pt) (hne : l ≠ []) (f : Pt → Int) :
    ∃ m ∈ l, ∀ x ∈ l, f m ≤ f x := by
  obtain ⟨m, hm, hmax⟩ := exists_max_on l hne (fun p => -f p)
  exact ⟨m, hm, fun x hx => by have := hmax x hx; omega⟩

/-- Key descent lemma: whenever `F ≠ H`, there exists an alternating cell `c ∈ Cells(V)`
    whose flip strictly lowers `mu V F H`. -/
theorem exists_improving_flip {V : GridSet} {d : Pt → Nat} {F H : EdgeSet}
    (hs : Solid V) (hF : IsFactor V d F) (hH : IsFactor V d H)
    {Φ : Pt → Int}
    (hΦ : ∀ c s, IsCell V c → IsCell V (nb c s) → outArc F c s = true → Φ c < Φ (nb c s))
    (hne : F ≠ H) :
    ∃ c : Pt, IsCell V c ∧ Alt F c ∧ mu V (flip F c) H < mu V F H := by
  have hcell_in_box : ∀ c : Pt, IsCell V c → c ∈ boxPts (V.bound + 1) := by
    intro c hc
    rw [mem_boxPts]
    have hb := V.bounded c hc.1
    omega
  -- Find some cell where `D V F H ≠ 0`.
  have hnz_ex : ∃ c0 : Pt, D V F H c0 ≠ 0 :=
    Classical.byContradiction fun hall =>
      hne (eq_of_D_zero hF hH fun c =>
        Classical.byContradiction fun h => hall ⟨c, h⟩)
  obtain ⟨c0, hc0_nz⟩ := hnz_ex
  have hc0_cell : IsCell V c0 :=
    Classical.byContradiction fun hnc => hc0_nz (D_eq_zero_of_not_cell hs hF hH hnc)
  let nzCells : List Pt := (boxPts (V.bound + 1)).filter (fun c => decide (D V F H c ≠ 0))
  have hc0_in : c0 ∈ nzCells := by
    simp only [nzCells, List.mem_filter, decide_eq_true_eq]
    exact ⟨hcell_in_box c0 hc0_cell, hc0_nz⟩
  have hnz_ne : nzCells ≠ [] := by intro h; rw [h] at hc0_in; cases hc0_in
  -- Check whether max of `D` is positive or all nonzero values are negative.
  obtain ⟨cM, hcM_in, hcM_max⟩ := exists_max_on nzCells hnz_ne (D V F H)
  by_cases hpos : 0 < D V F H cM
  · -- Case 1: `M = D V F H cM > 0`. Take `c*` maximizing `Φ` on `{c : D(c) = M}`.
    let M : Int := D V F H cM
    have hM_all : ∀ c : Pt, D V F H c ≤ M := by
      intro c
      by_cases hcz : D V F H c = 0
      · omega
      · have hcc : IsCell V c :=
          Classical.byContradiction fun hnc => hcz (D_eq_zero_of_not_cell hs hF hH hnc)
        have hin : c ∈ nzCells := by
          simp only [nzCells, List.mem_filter, decide_eq_true_eq]
          exact ⟨hcell_in_box c hcc, hcz⟩
        exact hcM_max c hin
    let R : List Pt := nzCells.filter (fun c => decide (D V F H c = M))
    have hcM_R : cM ∈ R := by
      simp only [R, List.mem_filter, decide_eq_true_eq]
      exact ⟨hcM_in, rfl⟩
    have hR_ne : R ≠ [] := by intro h; rw [h] at hcM_R; cases hcM_R
    obtain ⟨cStar, hcStar_R, hcStar_max⟩ := exists_max_on R hR_ne Φ
    have hcStar_D : D V F H cStar = M := by
      simp only [R, List.mem_filter, decide_eq_true_eq] at hcStar_R
      exact hcStar_R.2
    have hcStar_cell : IsCell V cStar :=
      Classical.byContradiction fun hnc => by
        have := D_eq_zero_of_not_cell hs hF hH hnc
        omega
    have hall_in : ∀ s : Side, outArc F cStar s = false := by
      intro s
      cases ha : outArc F cStar s
      · rfl
      · have hle := D_mono_outArc hF hH cStar s ha
        have hnb_pos : 0 < D V F H (nb cStar s) := by omega
        have hnb_cell : IsCell V (nb cStar s) :=
          Classical.byContradiction fun hnc => by
            have := D_eq_zero_of_not_cell hs hF hH hnc
            omega
        have hnb_eq : D V F H (nb cStar s) = M := by
          have := hM_all (nb cStar s); omega
        have hnb_R : nb cStar s ∈ R := by
          simp only [R, nzCells, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hcell_in_box _ hnb_cell, by omega⟩, hnb_eq⟩
        have hΦle := hcStar_max (nb cStar s) hnb_R
        have hΦlt := hΦ cStar s hcStar_cell hnb_cell ha
        omega
    have hAlt : Alt F cStar := (alt_iff_uniform F cStar).2 (Or.inr hall_in)
    refine ⟨cStar, hcStar_cell, hAlt, ?_⟩
    unfold mu
    apply sumNatList_strict_dec (boxPts (V.bound + 1)) (nodup_boxPts (V.bound + 1)) _ _ cStar
      (hcell_in_box cStar hcStar_cell)
    · rw [D_flip_eq hcStar_cell hall_in cStar, ite_eq_left rfl, hcStar_D]
      have hev := D_even V F H cStar
      rw [hcStar_D] at hev
      have hM2 : 2 ≤ M := by omega
      simp only [ite_true]
      omega
    · intro x hx
      rw [D_flip_eq hcStar_cell hall_in x, ite_eq_right hx]
      simp
  · -- Case 2: Every nonzero value of `D` is negative. Minimize `D`, then minimize `Φ`.
    obtain ⟨cm, hcm_in, hcm_min⟩ := exists_min_on nzCells hnz_ne (D V F H)
    have hcm_nz : D V F H cm ≠ 0 := by
      simp only [nzCells, List.mem_filter, decide_eq_true_eq] at hcm_in
      exact hcm_in.2
    have hcm_le_cM : D V F H cm ≤ D V F H cM := hcM_max cm hcm_in
    have hneg : D V F H cm < 0 := by omega
    let m : Int := D V F H cm
    have hm_all : ∀ c : Pt, m ≤ D V F H c := by
      intro c
      by_cases hcz : D V F H c = 0
      · omega
      · have hcc : IsCell V c :=
          Classical.byContradiction fun hnc => hcz (D_eq_zero_of_not_cell hs hF hH hnc)
        have hin : c ∈ nzCells := by
          simp only [nzCells, List.mem_filter, decide_eq_true_eq]
          exact ⟨hcell_in_box c hcc, hcz⟩
        exact hcm_min c hin
    let R : List Pt := nzCells.filter (fun c => decide (D V F H c = m))
    have hcm_R : cm ∈ R := by
      simp only [R, List.mem_filter, decide_eq_true_eq]
      exact ⟨hcm_in, rfl⟩
    have hR_ne : R ≠ [] := by intro h; rw [h] at hcm_R; cases hcm_R
    obtain ⟨cStar, hcStar_R, hcStar_min⟩ := exists_min_on R hR_ne Φ
    have hcStar_D : D V F H cStar = m := by
      simp only [R, List.mem_filter, decide_eq_true_eq] at hcStar_R
      exact hcStar_R.2
    have hcStar_cell : IsCell V cStar :=
      Classical.byContradiction fun hnc => by
        have := D_eq_zero_of_not_cell hs hF hH hnc
        omega
    have hall_out : ∀ s : Side, outArc F cStar s = true := by
      intro s
      cases ha : outArc F cStar s
      · have hle := D_mono_inArc hF hH cStar s ha
        have hnb_neg : D V F H (nb cStar s) < 0 := by omega
        have hnb_cell : IsCell V (nb cStar s) :=
          Classical.byContradiction fun hnc => by
            have := D_eq_zero_of_not_cell hs hF hH hnc
            omega
        have hnb_eq : D V F H (nb cStar s) = m := by
          have := hm_all (nb cStar s); omega
        have hnb_R : nb cStar s ∈ R := by
          simp only [R, nzCells, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hcell_in_box _ hnb_cell, by omega⟩, hnb_eq⟩
        have hΦle := hcStar_min (nb cStar s) hnb_R
        have harc_opp : outArc F (nb cStar s) s.opp = true := by
          rw [outArc_nb_opp, ha]; rfl
        have hΦlt := hΦ (nb cStar s) s.opp hnb_cell (by rw [nb_opp]; exact hcStar_cell) harc_opp
        rw [nb_opp] at hΦlt
        omega
      · rfl
    have hAlt : Alt F cStar := (alt_iff_uniform F cStar).2 (Or.inl hall_out)
    refine ⟨cStar, hcStar_cell, hAlt, ?_⟩
    unfold mu
    apply sumNatList_strict_dec (boxPts (V.bound + 1)) (nodup_boxPts (V.bound + 1)) _ _ cStar
      (hcell_in_box cStar hcStar_cell)
    · rw [D_flip_eq hcStar_cell hall_out cStar, ite_eq_left rfl, hcStar_D]
      have hev := D_even V F H cStar
      rw [hcStar_D] at hev
      have hm2 : m ≤ -2 := by omega
      simp only [Bool.true_eq_false, ite_false]
      omega
    · intro x hx
      rw [D_flip_eq hcStar_cell hall_out x, ite_eq_right hx]
      simp

/-- **Main Ergodicity (Irreducibility) Theorem:**
    On any finite solid grid graph `V`, for any degree function `d` taking values in `{1, 2}`
    with at most two inner vertices of degree `1`, any two `d`-factors `F` and `H` are connected
    by a finite sequence of single alternating-cell flips in `V`. -/
theorem factor_flip_connected {V : GridSet} {d : Pt → Nat} (hs : Solid V)
    (hd : ∀ p, V.mem p = true → d p = 1 ∨ d p = 2)
    (hv : ∃ v1 v2 : Pt, ∀ p, Inner V p → p ≠ v1 → p ≠ v2 → d p = 2)
    {F H : EdgeSet} (hF : IsFactor V d F) (hH : IsFactor V d H) :
    FlipReach V F H := by
  have hind : ∀ n : Nat, ∀ F : EdgeSet, IsFactor V d F → mu V F H ≤ n → FlipReach V F H := by
    intro n
    induction n with
    | zero =>
      intro F hF hmu
      by_cases hEq : F = H
      · subst hEq; exact .refl _
      · have hd12 : ∀ p, Inner V p → deg F p = 1 ∨ deg F p = 2 := fun p hp => by
          rw [hF.2 p hp.2.2.2.1]; exact hd p hp.2.2.2.1
        have hvF : ∃ v1 v2 : Pt, ∀ p, Inner V p → p ≠ v1 → p ≠ v2 → deg F p = 2 := by
          obtain ⟨v1, v2, hv'⟩ := hv
          exact ⟨v1, v2, fun p hp h1 h2 => by rw [hF.2 p hp.2.2.2.1]; exact hv' p hp h1 h2⟩
        obtain ⟨Φ, hΦ⟩ := exists_arc_potential hs hd12 hvF
        obtain ⟨c, _, _, hdec⟩ := exists_improving_flip hs hF hH hΦ hEq
        omega
    | succ k ih =>
      intro F hF hmu
      by_cases hEq : F = H
      · subst hEq; exact .refl _
      · have hd12 : ∀ p, Inner V p → deg F p = 1 ∨ deg F p = 2 := fun p hp => by
          rw [hF.2 p hp.2.2.2.1]; exact hd p hp.2.2.2.1
        have hvF : ∃ v1 v2 : Pt, ∀ p, Inner V p → p ≠ v1 → p ≠ v2 → deg F p = 2 := by
          obtain ⟨v1, v2, hv'⟩ := hv
          exact ⟨v1, v2, fun p hp h1 h2 => by rw [hF.2 p hp.2.2.2.1]; exact hv' p hp h1 h2⟩
        obtain ⟨Φ, hΦ⟩ := exists_arc_potential hs hd12 hvF
        obtain ⟨c, hc, hAlt, hdec⟩ := exists_improving_flip hs hF hH hΦ hEq
        have hF' : IsFactor V d (flip F c) := isFactor_flip hF hc hAlt
        have hstep : FlipStep V F (flip F c) := ⟨c, hc, hAlt, rfl⟩
        exact RTC.head hstep (ih (flip F c) hF' (by omega))
  exact hind (mu V F H) F hF (Nat.le_refl _)

/-- **Corollary 1 (Hamiltonian Cycles / 2-Factors):**
    On any finite solid grid graph `V`, the space of all 2-factors (containing all
    Hamiltonian cycles) is irreducible under single alternating-cell flips. -/
theorem cycle_factors_ergodic {V : GridSet} (hs : Solid V)
    {F H : EdgeSet} (hF : IsFactor V dCycle F) (hH : IsFactor V dCycle H) :
    FlipReach V F H :=
  factor_flip_connected hs
    (fun _ _ => Or.inr rfl)
    ⟨(0, 0), (1, 0), fun _ _ _ _ => rfl⟩
    hF hH

/-- **Corollary 2 (Fixed-Endpoint Hamiltonian `s`–`t` Paths):**
    On any finite solid grid graph `V` and ANY endpoints `s, t` (whether on the boundary
    or strictly in the interior of `V`), the space of all `s`–`t` path-factors (containing
    all fixed-endpoint Hamiltonian `s`–`t` paths) is irreducible under single alternating-cell flips. -/
theorem path_factors_ergodic {V : GridSet} (hs : Solid V) (s t : Pt)
    {F H : EdgeSet} (hF : IsFactor V (dST s t) F) (hH : IsFactor V (dST s t) H) :
    FlipReach V F H :=
  factor_flip_connected hs
    (fun p _ => by unfold dST; split <;> simp)
    ⟨s, t, fun p _ hs' ht' => by unfold dST; simp [hs', ht']⟩
    hF hH

end SolidGridMCMC
