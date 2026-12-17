import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-- A finite ordered forest in first-child, next-sibling form. Each node represents
its incoming edge. The plane tree's root is implicit. -/
inductive Ibarra42Forest (α : Type) where
  | nil
  | cons (label : α) (children siblings : Ibarra42Forest α)

def Ibarra42Forest.edgeCount : Ibarra42Forest α → ℕ
  | .nil => 0
  | .cons _ children siblings => children.edgeCount + siblings.edgeCount + 1

def Ibarra42Forest.isEmpty : Ibarra42Forest α → Bool
  | .nil => true
  | .cons _ _ _ => false

def Ibarra42Forest.leafCount : Ibarra42Forest α → ℕ
  | .nil => 0
  | .cons _ children siblings =>
      children.leafCount + (if children.isEmpty then 1 else 0) + siblings.leafCount

/-- Store leaf labels in their left-to-right order. Internal labels have value zero. -/
def Ibarra42Forest.attachDelays :
    (forest : Ibarra42Forest Unit) → (Fin forest.leafCount → ℕ) → Ibarra42Forest ℕ
  | .nil, _ => .nil
  | .cons _ children siblings, delay =>
      let headCount := children.leafCount + (if children.isEmpty then 1 else 0)
      let storedDelay := if h : children.isEmpty then
        delay ⟨0, by change 0 < headCount + siblings.leafCount; simp [headCount, h]⟩
        else 0
      .cons storedDelay
        (children.attachDelays fun i => delay (Fin.castLE (by
          change children.leafCount ≤ headCount + siblings.leafCount
          dsimp [headCount]
          omega) i))
        (siblings.attachDelays fun i => delay (Fin.natAdd headCount i))
termination_by structural forest => forest

/-- A stored label `d` denotes delay `d + 1`. Taking its predecessor decreases
an actual delay by one with a minimum of one. -/
def Ibarra42Forest.tick : Ibarra42Forest ℕ → Ibarra42Forest ℕ
  | .nil => .nil
  | .cons delay children siblings => .cons delay.pred children.tick siblings.tick

/-- List one move per eligible leaf, with its right-edge count. Right sibling
forests along the path supply all edges strictly to the right of the path. -/
def Ibarra42Forest.plucks : Ibarra42Forest ℕ → List (ℕ × Ibarra42Forest ℕ)
  | .nil => []
  | .cons delay children siblings =>
      (match children with
        | .nil => if delay = 0 then [(siblings.edgeCount, siblings.tick)] else []
        | .cons _ _ _ =>
            children.plucks.map fun (power, remaining) =>
              (power + siblings.edgeCount, .cons 0 remaining siblings.tick)) ++
        (siblings.plucks.map fun (power, remaining) =>
          (power, .cons delay.pred children.tick remaining))
termination_by structural forest => forest

/-- Each completed order contributes one exponent. Each move deletes one edge,
so the initial edge count bounds the depth. The root-only tree contributes
exponent zero. A nonempty forest with no move contributes an empty list. -/
def Ibarra42Forest.weightsAux : ℕ → Ibarra42Forest ℕ → List ℕ
  | _, .nil => [0]
  | 0, .cons _ _ _ => []
  | remainingEdges + 1, forest@(.cons _ _ _) =>
      forest.plucks.flatMap fun (power, remaining) =>
        (Ibarra42Forest.weightsAux remainingEdges remaining).map (power + ·)

noncomputable def Ibarra42WeightPolynomial : List ℕ → Polynomial ℕ
  | [] => 0
  | power :: rest => Polynomial.monomial power 1 + Ibarra42WeightPolynomial rest

/-- The ordered branches below the root encode an arbitrary finite plane rooted tree. -/
structure Ibarra42PlaneTree where
  branches : Ibarra42Forest Unit

abbrev Ibarra42Positive := { d : ℕ // 0 < d }

abbrev Ibarra42Delay (tree : Ibarra42PlaneTree) := Fin tree.branches.leafCount → Ibarra42Positive

noncomputable def Ibarra42Plucking (tree : Ibarra42PlaneTree) (delay : Ibarra42Delay tree) :
    Polynomial ℕ :=
  let forest := tree.branches.attachDelays fun i => (delay i).val - 1
  Ibarra42WeightPolynomial (forest.weightsAux forest.edgeCount)

/-- Weak decrease to a valley and weak increase thereafter. Either endpoint is
allowed. The root-only tree has an empty leaf sequence. -/
def Ibarra42AntiUnimodal {n : ℕ} (delay : Fin n → Ibarra42Positive) : Prop :=
  n = 0 ∨ ∃ valley : Fin n,
    (∀ i j : Fin n, i ≤ j → j ≤ valley → (delay j).val ≤ (delay i).val) ∧
    (∀ i j : Fin n, valley ≤ i → i ≤ j → (delay i).val ≤ (delay j).val)

/-- Weak increase to a peak and weak decrease thereafter, from degree zero
through the natural degree. This treats the zero polynomial as unimodal. -/
def Ibarra42Unimodal (p : Polynomial ℕ) : Prop :=
  ∃ peak ≤ p.natDegree,
    (∀ i j, i ≤ j → j ≤ peak → p.coeff i ≤ p.coeff j) ∧
    (∀ i j, peak ≤ i → i ≤ j → j ≤ p.natDegree → p.coeff j ≤ p.coeff i)

/-- Ibarra, Landry, Montoya-Vega and Przytycki, Open Problem 4.2, p. 12. -/
def wishpool_target_prop : Prop :=
  ∀ (tree : Ibarra42PlaneTree) (delay : Ibarra42Delay tree),
    Ibarra42AntiUnimodal delay → Ibarra42Unimodal (Ibarra42Plucking tree delay)
