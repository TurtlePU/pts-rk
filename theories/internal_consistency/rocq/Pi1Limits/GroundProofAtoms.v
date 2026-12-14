(** Evaluation of arbitrary ground terms uses only R1 and R2. Rewriting
    across the resulting equalities preserves the fixed rank bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Pi1Limits Require GroundEmitRules.
From Pi1Limits Require Import GroundProofRanks GroundProofSubstitution GroundProofOrder.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Definition signed {n} bit (p:formula n) := if bit : bool then p else neg p.
Definition insert {n} (p:term(S n)) (x:term n) := tsubst(fin_match x variable)p.
Lemma refl {n G} (t:term n) k (room:6<=k) : ticket k G (equal t t).
Proof. exists(GroundEmitRules.equality_refl n G t);exact room. Defined.
Lemma transport {n G} (p:formula(S n)) (F:term n->formula n)
 (template:forall t,instantiate p t=F t) s t k (e:ticket k G(equal s t)) (v:ticket k G(F s)) : ticket k G(F t).
Proof. rewrite <-template. apply(change_equal _ _ _ k e);now rewrite template. Defined.
Lemma sym {n G} (s t:term n) k (room:6<=k) (e:ticket k G(equal s t)) : ticket k G(equal t s).
Proof.
 eapply(transport (equal(variable fzero)(trename fsucc s)) (fun x=>equal x s) _ s t k e),refl,room.
 Unshelve. intro x;unfold instantiate;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term.
Defined.
Lemma trans {n G} (s t u:term n) k (a:ticket k G(equal s t)) (b:ticket k G(equal t u)) : ticket k G(equal s u).
Proof. eapply(transport (equal(trename fsucc s)(variable fzero)) (equal s) _ t u k b),a.
 Unshelve. intro x;unfold instantiate;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term. Defined.
Lemma congr {n G} (f:term(S n)) (s t:term n) k (room:6<=k) (e:ticket k G(equal s t)) :
 ticket k G(equal(insert f s)(insert f t)).
Proof.
 eapply(transport (equal(trename fsucc (insert f s)) f) (fun x=>equal(insert f s)(insert f x)) _ s t k e),refl,room.
 Unshelve. intro x;unfold instantiate;cbn [fsubst];now rewrite instance_shift_term. Defined.
Inductive op := plus | times.
Definition operation {n} (f:op) : term n->term n->term n := match f with plus=>addition|times=>multiplication end.
Definition compute f := match f with plus=>Nat.add|times=>Nat.mul end.
Lemma binary {n G} f (x y:term n) a b k (room:6<=k)
 (left:ticket k G(equal x(numeral a))) (right:ticket k G(equal y(numeral b))) :
 ticket k G(equal(operation f x y)(numeral(compute f a b))).
Proof.
 pose proof(congr (operation f (variable fzero)(trename fsucc y)) x (numeral a) k room left) as l.
 pose proof(congr (operation f (numeral a)(variable fzero)) y (numeral b) k room right) as r.
 destruct f;unfold insert,operation,compute in *;cbn [tsubst fin_match] in l,r;
 rewrite !instance_shift_term in l;rewrite !subst_numeral in r;
 (eapply trans;[exact l|eapply trans;[exact r|apply scheme;[constructor|exact room]]]).
Defined.
Fixpoint value {n} (v:Fin n->nat)(t:term n) := match t with
 | variable i=>v i | zero=>0 | successor s=>S(value v s)
 | addition x y=>value v x+value v y | multiplication x y=>value v x*value v y end.
Theorem evaluate {a n} v (t:term a) (G:list(formula n)) k (room:6<=k) :
 ticket k G(equal(tsubst(digits n v)t)(numeral(value v t))).
Proof.
 induction t; cbn [tsubst value]; [apply refl,room|apply refl,room| |apply(binary plus);assumption|apply(binary times);assumption].
 exact(congr (successor (variable fzero)) _ _ k room IHt).
Defined.
Definition atom {n} order (t u:term n) := if order:bool then less_equal t u else equal t u.
Definition verdict order a b := if order:bool then a<=?b else a=?b.
Lemma at_numerals n G order a b : @ticket n 13 G (signed(verdict order a b)(atom order(numeral a)(numeral b))).
Proof.
 destruct order;unfold verdict;[destruct(a<=?b)eqn:dec|destruct(a=?b)eqn:dec];unfold signed,atom.
 - apply below_numeral,Nat.leb_le,dec.
 - apply above,Nat.leb_gt,dec.
 - apply Nat.eqb_eq in dec;subst;apply refl;lia.
 - apply(lift (k:=7));[lia|apply unequal,Nat.eqb_neq,dec].
Defined.
Theorem decide {a n} G order v (t u:term a) :
 ticket 13 G(signed(verdict order (value v t)(value v u)) (atom order (tsubst(digits n v)t)(tsubst(digits n v)u))).
Proof.
 set (x:=tsubst(digits n v)t);set(y:=tsubst(digits n v)u).
 set (i:=value v t);set(j:=value v u);set(bit:=verdict order i j).
 pose proof(sym y (numeral j) 13 ltac:(lia) (evaluate v u G 13 ltac:(lia)))as right.
 pose proof(sym x (numeral i) 13 ltac:(lia) (evaluate v t G 13 ltac:(lia)))as left.
 eapply (transport (signed bit (atom order (trename fsucc x) (variable fzero)))
   (fun s=>signed bit (atom order x s)) _ _ _ _ right).
 eapply (transport (signed bit (atom order (variable fzero) (numeral j)))
   (fun s=>signed bit(atom order s (numeral j))) _ _ _ _ left).
 - apply at_numerals.
 Unshelve. all:intro s;destruct bit,order;unfold instantiate,signed,atom,neg;cbn [fsubst tsubst fin_match];
   rewrite ?instance_shift_term,?subst_numeral;reflexivity.
Defined.
Print Assumptions evaluate.
Print Assumptions decide.
