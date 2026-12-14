{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFaithfulTreeQuotation where

-- Faithful output encoding at ONE fixed native Church Tree type. The parser
-- only proves injectivity; the obstruction decision compares native normal
-- term-tree directly and needs no output parsing or normalization oracle.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj)
import CatalogueStages as St
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchTree as Tree
import NativeChurchTreeBound as Bound
import NativeConfluence as Confluence
import BoundedReduction as R
private variable n : Nat

map : {A B : Set} → (A → B) → Maybe A → Maybe B
map f (just x) = just (f x)
map f nothing = nothing

number : D.Tree → Nat
number D.leaf = zero
number (D.node l r) = suc (number r)
number-self : (k : Nat) → number (D.number k) ≡ k
number-self zero = refl
number-self (suc k) = cong suc (number-self k)

index : (n : Nat) → Nat → Maybe (Fin n)
index zero k = nothing
index (suc n) zero = just fzero
index (suc n) (suc k) = map fsuc (index n k)
index-self : (i : Fin n) → index n (St.index i) ≡ just i
index-self fzero = refl
index-self (fsuc i) = cong (map fsuc) (index-self i)

term-tree : N.Term n → D.Tree
term-tree (R.U i) = D.tag 0 (D.field1 (D.number i))
term-tree (R.var i) = D.tag 1 (D.field1 (D.number (St.index i)))
term-tree (R.pi A B) = D.tag 2 (D.field2 (term-tree A) (term-tree B))
term-tree (R.lam A b) = D.tag 3 (D.field2 (term-tree A) (term-tree b))
term-tree (R.app f x) = D.tag 4 (D.field2 (term-tree f) (term-tree x))

private
  pair : {A B C : Set} → (A → B → C) → Maybe A → Maybe B → Maybe C
  pair f (just x) (just y) = just (f x y)
  pair f nothing y = nothing
  pair f (just x) nothing = nothing

parse : (n : Nat) → D.Tree → Maybe (N.Term n)
parse n (D.node tag (D.node a D.leaf)) with number tag
... | zero = just (R.U (number a))
... | suc zero = map R.var (index n (number a))
... | suc (suc k) = nothing
parse n (D.node tag (D.node a (D.node b D.leaf))) with number tag
... | zero = nothing
... | suc zero = nothing
... | suc (suc zero) = pair R.pi (parse n a) (parse (suc n) b)
... | suc (suc (suc zero)) = pair R.lam (parse n a) (parse (suc n) b)
... | suc (suc (suc (suc zero))) = pair R.app (parse n a) (parse n b)
... | suc (suc (suc (suc (suc k)))) = nothing
parse n D.leaf = nothing
parse n (D.node tag D.leaf) = nothing
parse n (D.node tag (D.node a (D.node b (D.node c d)))) = nothing

parse-self : (t : N.Term n) → parse n (term-tree t) ≡ just t
parse-self (R.U i) = cong (λ k → just (R.U k)) (number-self i)
parse-self {n} (R.var i) = cong (λ k → map R.var (index n k)) (number-self (St.index i))
  ∙ cong (map R.var) (index-self i)
parse-self (R.pi A B) = cong₂ (pair R.pi) (parse-self A) (parse-self B)
parse-self (R.lam A b) = cong₂ (pair R.lam) (parse-self A) (parse-self b)
parse-self (R.app f x) = cong₂ (pair R.app) (parse-self f) (parse-self x)

term-tree-injective : (t u : N.Term n) → term-tree t ≡ term-tree u → t ≡ u
term-tree-injective {n} t u e = just-inj t u (sym (parse-self t) ∙ cong (parse n) e ∙ parse-self u)

-- Decode only the canonical three-lambda Tree body. Malformed data receive a
-- harmless default; the proved retraction is on every actual Tree quotation.
read-body : N.Term n → D.Tree
read-body (R.app (R.app f l) r) = D.node (read-body l) (read-body r)
read-body (R.U i) = D.leaf
read-body (R.var i) = D.leaf
read-body (R.pi A B) = D.leaf
read-body (R.lam A b) = D.leaf
read-body (R.app (R.U i) r) = D.leaf
read-body (R.app (R.var i) r) = D.leaf
read-body (R.app (R.pi A B) r) = D.leaf
read-body (R.app (R.lam A b) r) = D.leaf

body-self : (t : D.Tree) → read-body (Tree.body {suc (suc n)} t (R.var (fsuc fzero)) (R.var fzero)) ≡ t
body-self D.leaf = refl
body-self (D.node l r) = cong₂ D.node (body-self l) (body-self r)

body : N.Term n → N.Term (suc n)
body (R.lam A b) = b
body t = R.U zero
read-tree : N.Term n → D.Tree
read-tree t = read-body (body (body (body t)))
read-tree-self : (r : Nat) (t : D.Tree) → read-tree (Tree.encode {n} r t) ≡ t
read-tree-self r t = body-self t

encode : Nat → N.Term n → N.Term zero
encode r t = Tree.encode r (term-tree t)
encode-typed : (r : Nat) (t : N.Term n) → N.Typ N.empty (encode r t) (Tree.code-type r)
encode-typed r t = Tree.encode-typed N.empty r (term-tree t)
encode-injective : (r : Nat) (t u : N.Term n) → encode r t ≡ encode r u → t ≡ u
encode-injective r t u e = term-tree-injective t u
  (sym (read-tree-self r (term-tree t)) ∙ cong read-tree e ∙ read-tree-self r (term-tree u))
encode-beta-reflect : (r : Nat) (t u : N.Term n) → N.Beta (encode r t) (encode r u) → t ≡ u
encode-beta-reflect r t u e = encode-injective r t u
  (Confluence.normal-beta-unique (Bound.encode-normal r (term-tree t)) (Bound.encode-normal r (term-tree u)) e)
